#!/bin/bash
# Compares Gruszka with Lean's own kernel on random declarations. Lean 4.38
# (lean, leanexport) must be on PATH.
#
#   scripts/leanfuzz/run.sh [SEED [SECS]]      (default 1 20; one core)
#
# Three generators, each asking Lean's kernel (`addDecl`) what is true:
#   Terms.lean  statements `a = b` by `Eq.refl`, true and false, over
#               FzBase.lean (rule K, eta, projections, Nat, casts, binders)
#   Ind.lean    inductive types, valid and invalid (mutual, nested, indexed,
#               the flags of lean4export 3.2)
#   Use.lean    eta, K, projections and recursors over the valid ones
# A generated file holds many declarations, false ones among them, so it is
# read by a build of Gruszka with audit.patch: with AUDIT set it prints a
# verdict per declaration and goes on past a rejected one. The patch is
# applied to a copy; the sources here are not touched.
#
# Prints a line per part and a line per difference, and keeps the files with
# differences; exit 1 if there is any. A difference is a lead, not a bug yet:
# export the declaration alone and compare with
# `leanchecker --from-export FILE`.
set -u
D=$(cd "$(dirname "$0")/../.." && pwd)
SEED=${1:-1} SECS=${2:-20}
W=${GRUSZKA_FUZZ:-${TMPDIR:-/tmp}/gruszka-leanfuzz}
mkdir -p "$W/run-$SEED" || exit 1
for x in lean leanexport cargo; do command -v $x >/dev/null || { echo "$x is not on PATH" >&2; exit 1; }; done
BIN=${AUDIT_BIN:-$W/gruszka-audit}
if [ -z "${AUDIT_BIN:-}" ]; then
  rm -rf "$W/src" && mkdir "$W/src" || exit 1
  (cd "$D" && tar cf - Cargo.toml Cargo.lock src $(ls -d build.rs benches 2>/dev/null)) | tar xf - -C "$W/src" || exit 1
  (cd "$W/src" && patch -s -p1 < "$D/scripts/leanfuzz/audit.patch" && CARGO_TARGET_DIR="$W/target" cargo build --release -q 2>"$W/build.log") \
    || { tail -20 "$W/build.log" >&2; echo "cannot build the audit binary" >&2; exit 1; }
  cp "$W/target/release/gruszka" "$BIN" || exit 1
fi
ulimit -s 1000000 2>/dev/null || ulimit -s "$(ulimit -H -s)"
cp "$D"/scripts/leanfuzz/*.lean "$W/run-$SEED/" && cd "$W/run-$SEED" || exit 1
export LEAN_PATH=.:$(lean --print-prefix)/lib/lean
lean -o FzBase.olean FzBase.lean || exit 1
leanexport FzBase -- $(grep -oE '^(inductive|structure|axiom|theorem|def) [^ :]+' FzBase.lean | awk '{print "FZ."$2}') \
  Nat.mul Nat.sub Nat.beq Nat.ble Nat.succ Nat.add Eq.refl Eq.rec HEq And Prod Sum Option List Array PUnit > base.ndjson || exit 1
diffs=0
# a generator that made nothing is a failure, not a pass
made() { [ -s "$1" ] || { echo "DIFF $1 was not made: the generator failed"; diffs=1; return 1; }; }
# last line of a generator's output; `seed ...` is the one of a finished run
say() { local l; l=$(tail -1); echo "$1: $l"; case "$l" in seed*) ;; *) echo "DIFF $1: the generator stopped early"; return 1;; esac; }
rm -f s"${SEED}"_b*.ndjson bad.* [IS]"${SEED}"u.ndjson
# verdicts FILE: t.* must be ok, f.* rejected, anything else (the types) ok
verdicts() {
  for o in ns file; do
    r=$(SK_ORDER=$o AUDIT=1 "$BIN" "$1" 1 2>/dev/null | awk -F'\t' -v f="$1" -v o=$o -v want="$(grep -c '"thm"' "$1")" '
      $1 == "AUD" { split($2, a, "."); s = a[1] == "t" || a[1] == "f"; n += s
        if (($3 == "ok") == (a[1] == "f")) print "DIFF", f, o, $2, "gruszka:", $3, substr($4, 1, 160) }
      END { if (n < want) print "DIFF", f, o, "stopped after", n, "of", want }')
    if [ -n "$r" ]; then printf '%s\n' "$r" | head -20; diffs=1; keep=1; fi
  done
}
lean --run Terms.lean "$SEED" "$SECS" . 2>&1 | say terms || diffs=1
made "s${SEED}_b0.ndjson"
for f in s"${SEED}"_b*.ndjson; do
  [ -f "$f" ] || continue
  keep=0; verdicts "$f"; [ $keep = 1 ] || rm -f "$f"
done
# types Lean calls invalid must be the ones Gruszka does; the file has no
# recursors, so a valid type is one that gets as far as them
lean --run Ind.lean "$SEED" $((SECS * 60)) bad 2>&1 | say types || diffs=1
made bad.ndjson && made bad.errs && cut -f1 bad.errs | sort > lean.txt
for o in ns file; do
  SK_ORDER=$o AUDIT=1 AUDIT_FACTS=1 "$BIN" bad.ndjson 1 2>/dev/null | awk -F'\t' '$1 == "AUD" && $2 ~ /^X[0-9]/' > got.txt
  made got.txt
  grep -v 'expected one recursor' got.txt | cut -f2 | cut -d. -f1 | sort > gruszka.txt
  comm -23 lean.txt gruszka.txt | sed "s/^/DIFF bad.ndjson $o only Lean rejects /" > d.txt
  comm -13 lean.txt gruszka.txt | sed "s/^/DIFF bad.ndjson $o only Gruszka rejects /" >> d.txt
  if [ -s d.txt ]; then head -20 d.txt; diffs=1; fi
done
for m in I S; do
  m=$m$SEED
  lean --run Ind.lean "$SEED" $((SECS * 12)) "$m" >/dev/null 2>&1
  leanexport "$m" -- $(cat "$m.names") Nat.add Eq.refl > "$m.ndjson"
  lean --run Use.lean "$SEED" "$m" 2>&1 | say uses || diffs=1
  made "${m}u.ndjson" && verdicts "${m}u.ndjson"
done
echo "LEANFUZZDONE seed $SEED differences=$diffs"
exit $diffs
