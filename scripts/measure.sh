#!/bin/bash
# Measures a checker on a .susz file under the shared measurement lock.
#   measure.sh FILE "WORKERS..." RUNS [MB] [SECONDS]
# ARGS is a list of words before FILE, e.g. ARGS="--only Int.neg_ediv".
# BIN may be another kernel taking FILE WORKERS (Pestka's main).
# A consistent rejection or decline is a measured verdict. A cap kill,
# a missing measurement or an inconsistent exit status fails the batch.
dir=$(cd "$(dirname "$0")" && pwd) || exit 1
CAP=${CAP:-$dir/capped}
BIN=${BIN:-$dir/../target/release/gruszka}
F=$1; RUNS=${3:-3}; MB=${4:-8000}; SECS=${5:-900}
WS=${2:-1}; VW=${VW:-60}
read -r -a workers <<< "${WS//$'\n'/ }"
read -r -a args <<< "${ARGS//$'\n'/ }"
if [ ! -f "$F" ] || [ ! -r "$F" ] || [ "${#workers[@]}" -eq 0 ]; then
    echo 'usage: measure.sh FILE "WORKERS..." RUNS [MB] [SECONDS]' >&2
    exit 1
fi
for n in "$VW" "$RUNS" "${workers[@]}"; do
    # Reject overflow too, so a large count cannot wrap to zero runs.
    if ! [[ $n =~ ^0*([1-9][0-9]*)$ ]] || [[ ${BASH_REMATCH[1]} != "$((10#$n))" ]]; then
        echo "Expected positive width, worker and run counts, got '$n'" >&2
        exit 1
    fi
done
source "$dir/withlock.sh" || exit 1
acquire_measure_lock || exit 1
stats=$(mktemp "$LOCK/time.XXXXXXXX") || exit 1
trap 'rm -f -- "$stats"; rmdir -- "$LOCK"' EXIT
timer=(/usr/bin/time -o "$stats")
case "$OSTYPE" in
    darwin*) timer+=(-l); mac=1 ;;
    *) timer+=(-f '%e real\n%M maximum resident'); mac=0 ;;
esac
power=
if [ "$mac" = 1 ]; then power=$(pmset -g batt | head -1 | sed 's/Now drawing from //'); fi
rev=$(git -C "${GRUSZKA_DIR:-$dir/..}" rev-parse --short HEAD)
echo "# $(date '+%F %T') $power $rev ${F##*/} ${BIN##*/}"
cat < "$F" > /dev/null || exit 1
for w in "${workers[@]}"; do
  for ((r=0; r < 10#$RUNS; r++)); do
    : > "$stats" || exit 1
    out=$("$CAP" "$MB" "$SECS" "${timer[@]}" "$BIN" "${args[@]}" "$F" "$w" </dev/null)
    rc=$?
    v=${out##*$'\n'}
    case "$rc:$v" in
      0:accepted|0:"accepted ("*" checked, "*" carried from "*")"|0:checked:*|1:rejected:*|2:declined:*|2:"index invalid:"*) ;;
      *) echo "No valid verdict for $w workers (exit $rc): $v" >&2; exit 1 ;;
    esac
    VERDICT="${v:0:10#$VW}" awk -v w="$w" -v mac="$mac" '
      $2 == "real" {wall=$1}
      $2 == "maximum" && $3 == "resident" {rss=$1}
      $2 == "instructions" && $3 == "retired" {ins=$1}
      $2 == "cycles" && $3 == "elapsed" {cyc=$1}
      $2 == "peak" && $3 == "memory" && $4 == "footprint" {fp=$1}
      END {
        if (wall !~ /^[0-9]+([.][0-9]+)?$/ || rss !~ /^[0-9]+$/) exit 1
        if (mac && (ins !~ /^[0-9]+$/ || cyc !~ /^[0-9]+$/ || fp !~ /^[0-9]+$/)) exit 1
        printf "workers %d  wall %6.2f s  ", w, wall
        if (mac)
          printf "instr %8.2f G  cycles %7.2f G  maxRSS %6.0f MiB  footprint %6.0f MiB", ins/1e9, cyc/1e9, rss/1048576, fp/1048576
        else
          printf "maxRSS %6.0f MiB", rss/1024
        printf "  %s\n", ENVIRON["VERDICT"]
      }' "$stats" || { echo "Missing timing data for $w workers" >&2; exit 1; }
  done
done
