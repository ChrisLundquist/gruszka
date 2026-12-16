"""Read Samply profiles saved with --unstable-presymbolicate."""

import bisect
import gzip
import json


def image_id(value):
    return (value or "").replace("-", "").lower()


def _symbol_table(lib, sidecar):
    # Several versions of the same executable can have the same debug name.
    candidates = [s for s in sidecar["data"] if s["debug_name"] == lib["debugName"]]
    for field, source in (("codeId", "code_id"), ("breakpadId", "debug_id")):
        wanted = image_id(lib.get(field))
        if field == "breakpadId" and len(wanted) == 33 and wanted.endswith("0"):
            wanted = wanted[:-1]  # UUID with zero age
        if wanted and any(s.get(source) for s in candidates):
            candidates = [s for s in candidates if image_id(s.get(source)) == wanted]
            break
    if len(candidates) != 1:
        return ()
    # The sidecar lists only sampled symbols. A gap between entries can
    # contain any number of unknown functions.
    return sorted(
        (s["rva"], sidecar["string_table"][s["symbol"]], s.get("size"))
        for s in candidates[0]["symbol_table"]
    )


def load(path, *, address_filter=None):
    with gzip.open(path) as f:
        profile = json.load(f)
    with open(str(path).removesuffix(".json.gz") + ".json.syms.json") as f:
        sidecar = json.load(f)
    symbols = [_symbol_table(lib, sidecar) for lib in profile["libs"]]
    return weighted_stacks(profile, symbols, address_filter=address_filter)


def weighted_stacks(profile, symbols, *, address_filter=None):
    """Return the unit and (weight, leaf address, leaf-to-root names) for all threads."""
    # A waiting worker can have more samples than the worker doing the work.
    # Use a single unit across the profile. Older captures may lack CPU deltas.
    samples = [t["samples"] for t in profile["threads"] if t["samples"]["stack"]]
    cpu = all(s.get("threadCPUDelta") for s in samples) and any(
        (d or 0) > 0 for s in samples for d in s["threadCPUDelta"]
    )
    unit = "samples"
    if cpu:
        unit = "CPU " + profile.get("meta", {}).get("sampleUnits", {}).get("threadCPUDelta", "ticks")
    images = None
    if address_filter is not None:
        images = {i for i, lib in enumerate(profile["libs"]) if address_filter(lib)}
        if not images:
            raise ValueError("the binary does not match any image in the profile")
    return unit, _stacks(profile, symbols, cpu, images)


def _stacks(profile, symbols, cpu, images):
    for th in profile["threads"]:
        ft, fr = th["funcTable"], th["frameTable"]
        res, stk, samples = th["resourceTable"], th["stackTable"], th["samples"]
        weights = samples.get("threadCPUDelta" if cpu else "weight")
        names, addresses = [], []
        for f, addr in enumerate(fr["address"]):
            fn = fr["func"][f]
            r = ft["resource"][fn]
            name = th["stringArray"][ft["name"][fn]]
            lib = res["lib"][r] if r is not None and r >= 0 else None
            if lib is not None and lib >= 0 and addr is not None and addr >= 0:
                entries = symbols[lib]
                i = bisect.bisect_left(entries, (addr + 1,)) - 1
                if i >= 0:
                    start, symbol, size = entries[i]
                    if size is None or addr == start or addr < start + size:
                        name = symbol
            names.append(name)
            # Keep other libraries' CPU time in the denominator. Their
            # relative addresses cannot be symbolized against this binary.
            addresses.append(addr if images is None or lib in images else None)
        for i, s in enumerate(samples["stack"]):
            if s is None:
                continue
            weight = weights[i] if weights else 1
            if not weight or weight <= 0:
                continue
            addr = addresses[stk["frame"][s]]
            chain = []
            while s is not None:
                chain.append(names[stk["frame"][s]])
                s = stk["prefix"][s]
            yield weight, addr, chain
