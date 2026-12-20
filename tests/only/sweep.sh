#!/bin/bash
# Adversarial part of tests/only.sh. Run with the checker and Susz binaries.
D=$(cd "$(dirname "$0")/../.." && pwd) || exit 1
BIN=${1:?checker required}
SUSZ=${2:?Susz required}
CAP=$D/scripts/capped
IB=$D/tests/only/indexbad.py
tmp=$(mktemp -d) || exit 1
trap 'rm -rf "$tmp"' EXIT
fail=0
n_sweep=0 n_skip=0 n_trust=0 n_other=0 n_built=0
for f in "$D"/tests/adv/bad_*.ndjson; do
  [ -f "$f" ] || { echo "FAIL no bad vectors in $D/tests/adv"; exit 1; }
  b=$(basename "$f" .ndjson)
  s="$tmp/$b.susz"
  "$SUSZ" pack "$f" "$s" --threads 1 >/dev/null 2>&1
  rc=$?
  case "$rc" in
    0) ;;
    1) n_skip=$((n_skip + 1)); continue;;
    *) echo "FAIL sweep $b: pack failed (exit $rc)"; fail=1; continue;;
  esac
  # A bad export may have no name to target, but a full check of
  # a packed vector must still reject it. Save the status before
  # selecting the verdict from any progress lines.
  full=$("$CAP" 2000 20 "$BIN" "$s" 1 2>/dev/null)
  rc=$?
  full=${full##*$'\n'}
  case "$rc:$full" in
    "1:rejected: "?*) ;;
    *) echo "FAIL sweep $b: full check (exit $rc): $full"; fail=1; continue;;
  esac
  x=$(printf '%s\n' "$full" | sed -nE 's/^rejected: ([^: ]+): .*/\1/p')
  keys=$(python3 -I "$IB" keys "$s") || { echo "FAIL sweep $b: cannot read INDEX keys"; fail=1; continue; }
  if [ -z "$x" ] || ! printf '%s\n' "$keys" | grep -qxF -- "$x"; then
    n_skip=$((n_skip + 1)); continue
  fi
  n_sweep=$((n_sweep + 1))
  # the rejected declaration asked for: rejected at it (declined when it
  # is unsafe or partial, which a subset check does not check)
  r=$("$CAP" 2000 20 "$BIN" --only "$x" "$s" 1 2>/dev/null)
  rc=$?
  r=${r##*$'\n'}
  case "$rc:$r" in
    "1:rejected: $x: "?*) skipped=0;;
    "2:declined: $x is unsafe or partial, which Gruszka does not check") skipped=1;;
    "2:declined: not found: $x: "*) n_sweep=$((n_sweep - 1)); n_skip=$((n_skip + 1)); continue;;
    *) echo "FAIL sweep $b: --only $x (exit $rc): $r (full: $full)"; fail=1; continue;;
  esac
  last=$(printf '%s\n' "$keys" | tail -1)
  [ -n "$last" ] && [ "$last" != "$x" ] || continue
  # X's INDEX kind: 0 axiom, 1 definition, 2 theorem, 3 opaque, 4
  # quotient, 5 inductive, 6 theorem with a proof block
  kind=$(python3 -I "$IB" kindof "$s" "$x") || { echo "FAIL sweep $b: cannot read INDEX kind"; fail=1; continue; }
  for w in 1 4; do
    # (5 s: an admitted ill-typed definition may make a reduction run
    # forever, as in Pestka: bad_omega_first)
    r=$("$CAP" 2000 5 "$BIN" --only "$last" "$s" "$w" 2>/dev/null)
    rc=$?
    r=${r##*$'\n'}
    case "$rc:$r" in
      "1:rejected: $x: "?*)
        case "$w:$kind" in 1:4|1:5) n_built=$((n_built + 1));; esac
        continue;;
      "0:checked: $last ("*")")
        # only through a declaration admitted unchecked or skipped
        case "$skipped$kind:$full" in
          *": universe parameters named twice") echo "FAIL sweep $b w$w: --only $last checked past $x: $r"; fail=1;;
          1*|0[01236]:*) [ $w = 1 ] && n_trust=$((n_trust + 1));;
          *) echo "FAIL sweep $b w$w: --only $last checked, but $x (kind $kind) is checked before the last target: $r"; fail=1;;
        esac
        continue;;
      "1:rejected: "?*|"2:declined: "?*) ;;
      *)
        if [ "$b:$rc" != bad_omega_first:142 ]; then
          echo "FAIL sweep $b w$w: --only $last (exit $rc): $r"
          fail=1
          continue
        fi;;
    esac
    if [ "$w" = 1 ]; then
      n_other=$((n_other + 1))
      echo "note sweep $b: full $full; --only $last (exit $rc): $r"
    fi
  done
done
if [ "$n_sweep" = 0 ]; then echo "FAIL sweep: no named rejections checked"; fail=1; fi
echo "sweep: $n_sweep vectors (skipped $n_skip: invalid export, no named rejection, or a name INDEX keys differently); --only LAST: $n_built rejected at an earlier inductive block or quotient, $n_trust checked through a declaration admitted unchecked or skipped, $n_other another verdict"
exit "$fail"
