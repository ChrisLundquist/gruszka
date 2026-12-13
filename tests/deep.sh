#!/bin/bash
# Milestone 42: deep vectors (scripts/deep_vectors.py) at the default stack
# (the expected verdict) and at small stacks (GRUSZKA_STACK_MB): a verdict
# every time, never a crash; at a small stack a good vector is accepted or
# declined, a bad one rejected or declined. Usage: tests/deep.sh BIN
D=$(cd "$(dirname "$0")/.." && pwd)
CAP=${CAP:-$D/scripts/capped}
BIN=${1:-$D/target/release/gruszka}
T=$(mktemp -d) || exit 1
trap 'rm -rf "$T"' EXIT
python3 "$D/scripts/deep_vectors.py" "$T" || exit 1
bad=0
for f in "$T"/*.ndjson; do
  if [ ! -s "$f" ]; then echo "Missing or empty deep vector: $f" >&2; exit 1; fi
  b=$(basename "$f" .ndjson)
  for st in default 4 16 64; do
    if [ "$st" = default ]; then
      r=$("$CAP" 6000 120 "$BIN" "$f" 1 2>/dev/null)
    else
      r=$(GRUSZKA_STACK_MB=$st "$CAP" 6000 120 "$BIN" "$f" 1 2>/dev/null)
    fi
    rc=$?
    r=${r##*$'\n'}
    echo "deep $b stack=$st: ${r:-crash (exit $rc)}"
    case "${b##*_}:$rc:$r" in
      bad:1:rejected:*|good:0:accepted) continue;;
      bad:2:declined:*|good:2:declined:*) [ "$st" != default ] && continue;;
    esac
    echo "DEEP WRONG: $b stack=$st (exit $rc)"
    bad=1
  done
done
echo "deep: wrong=$bad"
exit $bad
