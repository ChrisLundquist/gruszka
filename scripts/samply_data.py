"""Read Samply profiles saved with --unstable-presymbolicate."""

import bisect
import gzip
import json


def load(path):
    with gzip.open(path) as f:
        profile = json.load(f)
    with open(path.removesuffix(".json.gz") + ".json.syms.json") as f:
        sidecar = json.load(f)
    symbols = {}
    for lib in sidecar["data"]:
        symbols[lib["debug_name"]] = sorted(
            (s["rva"], sidecar["string_table"][s["symbol"]]) for s in lib["symbol_table"]
        )
    return weighted_stacks(profile, symbols)


def weighted_stacks(profile, symbols):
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
    return unit, _stacks(profile, symbols, cpu)


def _stacks(profile, symbols, cpu):
    for th in profile["threads"]:
        ft, fr = th["funcTable"], th["frameTable"]
        res, stk, samples = th["resourceTable"], th["stackTable"], th["samples"]
        weights = samples.get("threadCPUDelta" if cpu else "weight")
        names = []
        for f, addr in enumerate(fr["address"]):
            fn = fr["func"][f]
            r = ft["resource"][fn]
            name = th["stringArray"][ft["name"][fn]]
            if r is not None and r >= 0 and addr is not None and addr >= 0:
                lib = profile["libs"][res["lib"][r]]
                entries = symbols.get(lib["debugName"], ())
                i = bisect.bisect_left(entries, (addr + 1,)) - 1
                if i >= 0:
                    name = entries[i][1]
            names.append(name)
        for i, s in enumerate(samples["stack"]):
            if s is None:
                continue
            weight = weights[i] if weights else 1
            if not weight or weight <= 0:
                continue
            addr = fr["address"][stk["frame"][s]]
            chain = []
            while s is not None:
                chain.append(names[stk["frame"][s]])
                s = stk["prefix"][s]
            yield weight, addr, chain
