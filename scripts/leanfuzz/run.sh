#!/bin/bash
# Compares Gruszka with Lean's own kernel on random declarations.
#
#   scripts/leanfuzz/run.sh [SEED [SECS]]      (default 1 20)
#
# Needs Lean 4.38 (`lean`, `leanexport`) and cargo on PATH; raises the stack
# limit to 1 GB, or as far as it may (`ulimit -Hs`). One core. With SECS 20 a
# run takes about a minute, and the first one two more, to build Gruszka;
# 300 MB in GRUSZKA_FUZZ (default $TMPDIR/gruszka-leanfuzz).
#
# Three generators, each asking Lean's kernel (`addDecl`) what is true:
#   Terms.lean  statements `a = b` by `Eq.refl`, true and false: rule K, eta,
#               projections, Nat, casts, binders; for SECS seconds
#   Ind.lean    inductive types, valid and not: mutual, indexed, nested in
#               the containers of FzBase.lean, the flags of lean4export 3.2
#   Use.lean    eta, K, projections and recursors over valid ones
# A file holds many declarations, false ones among them, so it is read by a
# build of a copy of the sources with audit.patch, which prints a verdict for
# each and goes on past a rejected one. The sources here are not touched.
#
# Prints what each part made; then, a line for each kind,
#   DIFF n      Gruszka accepts what Lean rejects or rejects what Lean accepts
#   DECLINED n  Gruszka cannot check it: not a wrong verdict
# with how many and an example, the smallest if it is a type. Exit 1 if there
# is a DIFF, or a part that did not come to its end; else 0. In the directory
# run-SEED, found.txt has every one and bad.txt the types X* in Lean's syntax;
# scripts/pp.py FILE NAME prints a statement. A DIFF is a lead, not a bug yet:
#   scripts/leanfuzz/alone.py FILE NAME > ONE.ndjson
#   leanchecker --from-export ONE.ndjson
# is Lean's word on the file itself. (Gruszka takes the statements so too; the
# types X* are without recursors, which it does not take.)
#
# LEANFUZZ_ILL=1 adds the containers Ill* of FzBase.lean: Lean rejects types
# made with them only for the auxiliary types it puts in the place of nested
# occurrences, which leave a constructor ill typed. Off by default, because
# Gruszka 0.4.3 accepts them: a known gap, to be tested with this.
# AUDIT_BIN=FILE uses a binary built with audit.patch before.
set -u
D=$(cd "$(dirname "$0")/../.." && pwd)
SEED=${1:-1} SECS=${2:-20}
W=${GRUSZKA_FUZZ:-${TMPDIR:-/tmp}/gruszka-leanfuzz}
R=$W/run-$SEED
for x in lean leanexport cargo; do command -v $x >/dev/null || { echo "$x is not on PATH" >&2; exit 1; }; done
lean --version | grep -q 'version 4\.38\.' || { echo "needs Lean 4.38: $(lean --version)" >&2; exit 1; }
mkdir -p "$W" && rm -rf "$R" && mkdir "$R" && W=$(cd "$W" && pwd) && R=$W/run-$SEED || exit 1

BIN=${AUDIT_BIN:-$W/gruszka-audit}
if [ -z "${AUDIT_BIN:-}" ]; then
  src() { (cd "$D" && tar cf - Cargo.toml Cargo.lock src scripts/leanfuzz/audit.patch); }
  sum=$(src | cksum)
  if [ ! -x "$BIN" ] || [ "$sum" != "$(cat "$W/built" 2>/dev/null)" ]; then
    rm -rf "$W/src" "$W/built" && mkdir "$W/src" && src | tar xf - -C "$W/src" || exit 1
    (cd "$W/src" && patch -p1 < scripts/leanfuzz/audit.patch && CARGO_TARGET_DIR=$W/target cargo build --release --locked) > "$W/build.log" 2>&1 \
      && cp "$W/target/release/gruszka" "$BIN" || { tail -20 "$W/build.log" >&2; echo "cannot build the audit binary" >&2; exit 1; }
    echo "$sum" > "$W/built"
  fi
fi

ulimit -s 1000000 2>/dev/null || ulimit -s "$(ulimit -H -s)"
cp "$D"/scripts/leanfuzz/*.lean "$R/" && cd "$R" || exit 1
export LEAN_PATH=.:$(lean --print-prefix)/lib/lean
lean -o FzCommon.olean FzCommon.lean && lean -o FzBase.olean FzBase.lean || exit 1
# a constant that is not there is a panic of leanexport, which goes on
export_() { leanexport "$@" 2> export.err && [ ! -s export.err ] || { head -5 export.err >&2; echo "leanexport $1 failed" >&2; exit 1; }; }
export_ FzBase -- $(sed -nE 's/^(inductive|structure|axiom|def|box) ([^ .]+).*/FZ.\2/p' FzBase.lean) \
  Nat.mul Nat.sub Nat.beq Nat.ble Nat.succ Nat.add Eq.refl Eq.rec HEq And Or Prod Sum Option List Array PUnit > base.ndjson

# found.txt: DIFF or DECLINED, what, size, file, name, order
: > found.txt
# gen WHAT OUT ARGS: a generator, which must come to its end and make OUT
gen() {
  local what=$1 out=$2 log; shift 2
  log=$(lean --run "$@" 2>&1)
  echo "$what: ${log##*$'\n'}"
  [[ ${log##*$'\n'} == "made "* && $log != *PANIC* && -s $out ]] || { printf 'DIFF\tthe generator failed\t0\t%s\tnothing\t-\n' "$out" >> found.txt; return 1; }
}
# judge FILE: Gruszka's verdicts against Lean's, false if they differ
# anywhere. Statements: t.* true, f.* false. X*: Lean's verdict is in bad.txt;
# they have no recursors, so a valid one is one that gets as far as them.
# Anything else is there because Lean took it.
judge() {
  local o n; n=$(grep -cE '^\{"(thm|inductive|axiom|def)"' "$1")
  for o in ns file; do
    SK_ORDER=$o "$BIN" "$1" 1 2>/dev/null | awk -F'\t' -v OFS='\t' -v f="$1" -v o=$o -v n="$n" '
      function kind(m) { sub(/^\(kernel\) /, "", m); gsub(/\047[^\047]*\047/, "_", m); gsub(/[A-Z][0-9_]*[0-9]\.T[0-9.a-z_]*/, "_", m); gsub(/[0-9]+/, "n", m); return substr(m, 1, 120) }
      function found(what, why) { print what, why, isX ? size[x] : 1e6, f, $2, o }
      BEGIN { while ((getline l < "bad.txt") > 0) { split(l, a, "\t"); size[a[1]] = a[2]; lean[a[1]] = a[3] } }
      $1 != "AUD" { next }
      { seen++; x = $2; sub(/\.T[0-9]$/, "", x); isX = x in lean
        want = isX ? lean[x] : $2 ~ /^f\./ ? "a false statement" : "ok"
        got = isX && $4 ~ /^expected one recursor/ ? "ok" : $3 }
      got == "declined" { found("DECLINED", kind($4) (want == "ok" ? " [Lean accepts]" : " [Lean rejects]")); next }
      got == "ok" && want != "ok" { found("DIFF", "accepted, but Lean rejects: " kind(want)) }
      got == "rejected" && want == "ok" { found("DIFF", "rejected, but Lean accepts: " kind($4)) }
      got != "ok" && got != "rejected" { found("DIFF", got) }
      END { if (seen < n) print "DIFF", "Gruszka stopped before the end", 0, f, seen + 0 " of " n " declarations", o }'
  done > judged.txt
  cat judged.txt >> found.txt
  [ ! -s judged.txt ]
}

gen statements s0.ndjson Terms.lean "$SEED" "$SECS"
for f in s[0-9]*.ndjson; do [ -f "$f" ] && judge "$f" && rm "$f"; done
gen types bad.ndjson Ind.lean "$SEED" $((SECS * 300)) bad && judge bad.ndjson
for m in I$SEED S$SEED; do
  gen "valid types" $m.names Ind.lean "$SEED" $((SECS * 12)) $m || continue
  export_ $m -- $(cat $m.names) Nat.add Eq.refl > $m.ndjson
  gen "their use" ${m}u.ndjson Use.lean "$SEED" $m && judge ${m}u.ndjson
done

LC_ALL=C sort -s -t$'\t' -k1,2 -k3,3n found.txt | awk -F'\t' '
  BEGIN { while ((getline l < "bad.txt") > 0) { split(l, a, "\t"); gsub(/\._@[^ ]*/, "", a[4]); block[a[1]] = a[4] } }
  { k = $1 FS $2 }
  !(k in n) { ks[++nk] = k; eg[k] = $5 " in " $4; x = $5; sub(/\.T[0-9]$/, "", x); if (x in block) eg[k] = eg[k] "\n    " substr(block[x], 1, 400) }
  !((k, $4, $5) in seen) { seen[k, $4, $5]; n[k]++; all[$1]++ }
  END { for (i = 1; i <= nk; i++) { split(ks[i], a, FS); print a[1], n[ks[i]] ": " a[2] ": " eg[ks[i]] }
    print "LEANFUZZDONE seed '"$SEED"' differences=" all["DIFF"] + 0 " declined=" all["DECLINED"] + 0
    exit all["DIFF"] > 0 }'
