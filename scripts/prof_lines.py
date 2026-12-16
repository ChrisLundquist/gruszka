# Source lines of the samples inside one function (self time), from a
# samply profile saved with --unstable-presymbolicate. Needs a dSYM next to
# the binary (dsymutil BIN). Usage: prof_lines.py PROFILE.json.gz BIN FUNC [N]
import collections
from pathlib import Path
import shutil
import subprocess
import sys

from samply_data import image_id, load

binp, func = sys.argv[2], sys.argv[3]
# An RVA belongs to exactly one binary. Prefer its Mach-O UUID even
# when the executable has been renamed since the capture was made.
uuids = set()
if shutil.which("dwarfdump"):
    result = subprocess.run(["dwarfdump", "--uuid", binp], capture_output=True, text=True, check=True)
    uuids = {image_id(line.split()[1]) for line in result.stdout.splitlines() if line.startswith("UUID:")}


def matches(lib):
    if uuids:
        if lib.get("codeId"):
            return image_id(lib["codeId"]) in uuids
        if lib.get("breakpadId"):
            return image_id(lib["breakpadId"]) in {uuid + "0" for uuid in uuids}
    return lib["debugName"] == Path(binp).name


try:
    unit, stacks = load(sys.argv[1], address_filter=matches)
except ValueError as error:
    sys.exit(str(error))
N = int(sys.argv[4]) if len(sys.argv) > 4 else 40
cnt = collections.Counter()
tot = 0
for weight, addr, chain in stacks:
    tot += weight
    if addr is not None and addr >= 0 and func in chain[0]:
        cnt[addr] += weight
print(unit, tot, "in", func, sum(cnt.values()))
if not cnt:
    sys.exit(0)
top = cnt.most_common(N)
addrs = ["0x%x" % (0x100000000 + a) for a, _ in top]
out = subprocess.run(["atos", "-o", binp, "-l", "0x100000000"] + addrs, capture_output=True, text=True, check=True).stdout.split("\n")
bylines = collections.Counter()
for (a, c), line in zip(top, out):
    print("%5.2f%%  %s  %s" % (100 * c / tot, hex(a), line[-90:]))
# all addresses grouped by source line
alla = list(cnt.items())
# with -i atos prints the inlined frames innermost first, a blank line after each address
out = subprocess.run(["atos", "-i", "-o", binp, "-l", "0x100000000"] + ["0x%x" % (0x100000000 + a) for a, _ in alla], capture_output=True, text=True, check=True).stdout.split("\n\n")
for (a, c), block in zip(alla, out):
    fs = [l for l in block.split("\n") if l.strip()]
    def short(l):
        name = l.split(" (in ")[0]
        name = name.split("::")[-1][:40]
        loc = l.rsplit("(", 1)[-1].rstrip(")")
        return name + "@" + loc
    k = " < ".join(short(l) for l in fs[:3])
    bylines[k] += c
print("== by line")
for k, c in bylines.most_common(N):
    print("%5.2f%%  %s" % (100 * c / tot, k[-80:]))
