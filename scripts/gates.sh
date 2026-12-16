#!/bin/bash
CAP=${CAP:-$(cd "$(dirname "$0")" && pwd)/capped}
# Soundness gates: all small tests, adversarial vectors (bad_* must be
# rejected, good_* accepted). Prints a summary; exit 1 on a wrong verdict,
# a good test or vector not accepted, or a crash.
D=${GRUSZKA_DIR:-$(cd "$(dirname "$0")/.." && pwd)}
BIN=${1:-$D/target/release/gruszka}
case "$BIN" in /*) ;; *) BIN=$PWD/$BIN;; esac
"$D/scripts/run_tests.sh" "$BIN" || exit 1
bad=0
count=0
for f in "$D"/tests/adv/*.ndjson; do
  if [ ! -f "$f" ]; then echo "No adversarial tests in $D/tests/adv" >&2; exit 1; fi
  count=$((count + 1))
  # s*: sessions cut every 2 declarations (a reset inside every chain);
  # f*: level tables flushed after every declaration (milestone 19)
  for w in 1 4 ns1 ns4 s1 s4 f1; do
    o="file"; sd=0; lf=4194304; case $w in ns*) o=ns; w=${w#ns};; s*) sd=2; w=${w#s};; f*) lf=0; w=${w#f};; esac
    # milestone 38: a cap kill is reported as such, not as a wrong verdict
    # with an empty reason (ADV_SECS: the region gates' checked runs are slow)
    r=$(SK_LVL_FLUSH=$lf SK_SESSION_DECLS=$sd SK_ORDER=$o "$CAP" 2000 "${ADV_SECS:-20}" "$BIN" "$f" "$w" 2>/dev/null)
    rc=$?
    r=${r##*$'\n'}
    case "$rc" in
      142) echo "ADV TIMEOUT (${ADV_SECS:-20} s cap) w$w: ${f##*/}"; bad=1; continue;;
      137) echo "ADV CAPPED (2000 MB) w$w: ${f##*/}"; bad=1; continue;;
    esac
    case "${f##*/}:$rc:$r" in
      bad_*.ndjson:1:rejected:*|good_*.ndjson:0:accepted) ;;
      *) echo "ADV WRONG w$w: ${f##*/} (exit $rc): $r"; bad=1;;
    esac
  done
done
echo "adv: $count vectors checked, wrong or not accepted=$bad"
# milestone 26: subset checks (--only): Pestka's fixtures, INDEX lies, the
# sweep over the bad vectors (tests/only.sh)
if only=$("$D/tests/only.sh" "$BIN" 2>&1); then
  printf '%s\n' "$only" | grep -E '^(sweep|ONLYDONE)'
else
  printf '%s\n' "$only" >&2
  bad=1
fi
# verdict parity with Pestka on the corpora (GATES_CORPORA="" skips)
if [ "${GATES_CORPORA-x}" != "" ]; then
  read -r -a corpora <<< "${GATES_CORPORA//$'\n'/ }"
  "$D/scripts/parity.sh" "$BIN" "${corpora[@]}" || bad=1
fi
exit $bad
