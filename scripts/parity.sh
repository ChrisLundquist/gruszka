#!/bin/bash
CAP=${CAP:-$(cd "$(dirname "$0")" && pwd)/capped}
# Verdict parity with Pestka (the oracle): Gruszka's verdict on each corpus
# must equal Pestka's (data/m4/pestka-verdicts.txt). 4 workers, 6 GB cap.
# Usage: [SK_ORDER=file|ns] parity.sh [BIN] [CORPORA...]; exit 1 on any
# difference. The order (default ns) is printed on every line.
D=${GRUSZKA_DIR:-$(cd "$(dirname "$0")/.." && pwd)}
S=${GRUSZKA_WORK:-${TMPDIR:-/tmp}/gruszka-work}
BIN=${1:-$D/target/release/gruszka}
if [ "$#" -gt 0 ]; then shift; fi
if [ "$#" -eq 0 ]; then set -- init std con-leche reachability cedar etale; fi
bad=0
for c in "$@"; do
  if ! want=$(awk -v c="$c" '$1 == c { n++; v=$2 } END { if (n != 1) exit 1; print v }' "$D/data/m4/pestka-verdicts.txt"); then
    echo "PARITY FAIL $c: expected one Pestka verdict" >&2
    bad=1
    continue
  fi
  if [ ! -s "$S/sz/$c.susz" ]; then
    echo "PARITY FAIL $c: missing or empty corpus" >&2
    bad=1
    continue
  fi
  got=$("$CAP" 6000 900 "$BIN" "$S/sz/$c.susz" 4 2>/dev/null)
  rc=$?
  got=${got##*$'\n'}
  case "${want%:}:$rc:$got" in
    accepted:0:accepted|rejected:1:rejected:*|declined:2:declined:*)
      echo "parity ok   ${SK_ORDER:-ns} $c: $got";;
    *) echo "PARITY FAIL ${SK_ORDER:-ns} $c: pestka $want, gruszka (exit $rc) $got"; bad=1;;
  esac
done
exit $bad
