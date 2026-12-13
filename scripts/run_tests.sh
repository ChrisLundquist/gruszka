#!/bin/bash
CAP=${CAP:-$(cd "$(dirname "$0")" && pwd)/capped}
# Run Arena's small tests. Fail a missing suite, a bad acceptance, a good
# case that is not accepted, or a crash (including an inconsistent exit
# status). An either/ case has no expected verdict.
# Usage: run_tests.sh [BIN] [OUT]
X=${ARENA_TESTS:?set ARENA_TESTS to the Arena tests directory}
BIN=${1:-$(cd "$(dirname "$0")/.." && pwd)/target/release/gruszka}
case "$BIN" in /*) ;; */*) BIN=$PWD/$BIN;; esac
if [ -n "${2:-}" ]; then exec >"$2" || exit 1; fi
cd "$X" || exit 1
tmp=$(mktemp -d) || exit 1
trap 'rm -f "$tmp/files" "$tmp/results"; rmdir "$tmp"' EXIT
# Arena archives without any "either" tests omit the directory.
dirs=(good bad)
if [ -d either ]; then dirs+=(either); fi
set -o pipefail
find "${dirs[@]}" -type f -name '*.ndjson' ! -path '*/perf/*' | sort > "$tmp/files" || exit 1
for group in good bad; do
  if ! grep -q "^$group/" "$tmp/files"; then
    echo "No Arena small tests in $X/$group" >&2
    exit 1
  fi
done
bad=0
while IFS= read -r f; do
  if [ ! -r "$f" ]; then echo "Cannot read $X/$f" >&2; exit 1; fi
  exp=${f%%/*}
  r=$("$CAP" 4000 60 "$BIN" "$f" 1 </dev/null 2>/dev/null)
  code=$?
  r=${r##*$'\n'}
  case "$code:$r" in
    0:accepted) v=accepted;;
    1:rejected:*) v=rejected;;
    2:declined:*) v=declined;;
    *) v="crash($code)"; bad=1;;
  esac
  case "$exp:$v" in bad:accepted|good:rejected|good:declined) bad=1;; esac
  printf '%s %s %s :: %s\n' "$exp" "$v" "$f" "$r"
done < "$tmp/files" > "$tmp/results" || exit 1
echo "== summary"; awk '{print $1, $2}' "$tmp/results" | sort | uniq -c
echo "== WRONG (bad accepted)"; grep '^bad accepted' "$tmp/results"
echo "== good not accepted"; grep '^good' "$tmp/results" | grep -v '^good accepted '
echo "== bad declined/crash"; grep '^bad' "$tmp/results" | grep -v '^bad rejected '
echo "== either declined/crash"; grep '^either' "$tmp/results" | grep -v -e '^either accepted ' -e '^either rejected '
exit "$bad"
