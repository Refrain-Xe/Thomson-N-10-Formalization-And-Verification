#!/usr/bin/env bash
# One-command check of the Thomson N=10 package against plain Mathlib (Comparator and a second kernel
# are future work, to be added as in the N=7 repository once a solution exists).
# Foundation stage: the four challenge theorems are `sorry` by design, so this script
#   - rejects tracked build caches (__pycache__/, *.pyc, .DS_Store; they are gitignored),
#   - verifies the pinned hashes (skipped while SHA256SUMS.txt is not pinned yet),
#   - scans the solution placeholder for forbidden tokens,
#   - fetches the pinned Mathlib and builds both libraries,
#     expecting exactly 4 `declaration uses sorry` warnings, all in the challenge,
#   - prints the axioms of the proved (ported) challenge lemmas and rejects `sorryAx`,
#     and requires that log to be non-empty,
#   - runs the statement comparison only once the solution actually declares something
#     (until then it reports DEFERRED).
# Every step that can fail does so with exit 1 (set -euo pipefail throughout); the only
# deliberate non-fatal step is `lake exe cache get` (a cache miss falls back to compiling
# Mathlib from source, as in the N=7 repository).
# Needs: elan (Lean toolchain manager), git, python3, network for the first run (Mathlib + its
# cache), about 14 GB RAM and 10 GB disk. Never run `lake update`.
# Usage: bash scripts/check.sh                (run from anywhere)
#        SKIP_BUILD=1 bash scripts/check.sh   (only the checks that need no build)
# Adapted from references/thomson-n7-lean/formal/lean/scripts/check.sh.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
LOGS="$ROOT/logs"; mkdir -p "$LOGS"
CHAL=ComparatorChallenges/ThomsonN10.lean
SOL=ThomsonN10/Solution.lean
SUMS=SHA256SUMS.txt
step() { printf '\n== %s\n' "$*"; }
sha() { python3 -c 'import hashlib,sys;print(hashlib.sha256(open(sys.argv[1],"rb").read()).hexdigest())' "$1"; }

step "0. repo hygiene: no tracked build caches (they are covered by .gitignore)"
if command -v git >/dev/null 2>&1 && git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  TOP="$(git rev-parse --show-toplevel)"   # list repo-wide, not just formal/lean
  CACHED="$(git -C "$TOP" ls-files | grep -E '(__pycache__/|\.pyc$|\.DS_Store$|\.lake/|(^|/)logs/)' || true)"
  [ -z "$CACHED" ] || { echo "TRACKED CACHE FILES (git rm -r --cached them; .gitignore already covers them): $CACHED"; exit 1; }
  echo "none tracked"
else
  echo "not a git work tree: skipped"
fi

step "1. file identity (enforced once SHA256SUMS.txt is pinned)"
if [ -f "$SUMS" ]; then
  while read -r h f; do
    [ -e "$f" ] || { echo "MISSING pinned file: $f"; exit 1; }
    [ "$(sha "$f")" = "$h" ] || { echo "HASH MISMATCH: $f"; exit 1; }
  done < "$SUMS"
  echo "all $(wc -l < "$SUMS" | tr -d ' ') pinned hashes ok"
  if command -v git >/dev/null 2>&1 && git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    UNPINNED="$(git ls-files . | grep -v -x -F -f <(sed 's/^[0-9a-f]*  //' "$SUMS") || true)"
    [ -z "$UNPINNED" ] || { echo "TRACKED BUT UNPINNED FILES (run scripts/pin_hashes.sh): $UNPINNED"; exit 1; }
  fi
else
  echo "$SUMS not present yet: skipping the hash check."
  echo "pin it with scripts/pin_hashes.sh once the statements are frozen."
fi

step "2. token scan of $SOL (any hit between the markers fails the check)"
echo "-- begin"
TOKEN_HITS="$(grep -nE 'sorry|native_decide|ofReduceBool|ofReduceNat|trustCompiler|^\s*(private |protected |noncomputable )*(axiom|opaque|unsafe|partial) |set_option|implemented_by|@\[extern|csimp|^\s*(macro|syntax|elab|notation|infix|prefix|postfix|open Lean|initialize|run_cmd)|#eval|#exit' $SOL || true)"
if [ -n "$TOKEN_HITS" ]; then
  printf '%s\n' "$TOKEN_HITS"
  echo "-- end"
  echo "FORBIDDEN TOKEN in $SOL: the token scan must be empty"
  exit 1
fi
echo "-- end"
echo "token scan clean: no forbidden tokens in $SOL"

if [ "${SKIP_BUILD:-0}" = "1" ]; then echo; echo "SKIP_BUILD=1: stopping before the build."; exit 0; fi

step "3. toolchain and Mathlib (pinned by lean-toolchain, lakefile.toml, lake-manifest.json)"
cat lean-toolchain
lake exe cache get || echo "cache get failed: continuing, Mathlib will compile from source (hours)"

step "4. lake build (the challenge has 4 expected 'declaration uses sorry' warnings; the solution must have none)"
/usr/bin/time -p lake build ThomsonN10 ComparatorChallenges 2>&1 | tee "$LOGS/build.log" | tail -25
CS="$(grep -c "$CHAL.*sorry" "$LOGS/build.log" || true)"
SS="$(grep -c "$SOL.*sorry" "$LOGS/build.log" || true)"
CS="${CS:-0}"; SS="${SS:-0}"
echo "sorry warnings in $CHAL: $CS (expect 4)"
echo "sorry warnings in $SOL:  $SS (expect 0)"
[ "$CS" -eq 4 ] || { echo "SORRY COUNT MISMATCH: $CHAL has $CS 'declaration uses sorry' warnings, expected exactly 4"; exit 1; }
[ "$SS" -eq 0 ] || { echo "FORBIDDEN: $SOL produced $SS 'declaration uses sorry' warnings"; exit 1; }

step "5. axioms of the proved challenge lemmas (expect propext, Classical.choice, Quot.sound only)"
# Foundation stage: the ported admissibility lemmas are the only proved declarations, so they are
# what gets checked. Once this package proves the four theorems, switch scripts/CheckAxioms.lean to
# import ThomsonN10.Solution and print thomson_ten_M0/M1/thomson_ten/thomson_ten_unique instead
# (exactly as the N=7 repository does for its two theorems).
lake env lean scripts/CheckAxioms.lean | tee "$LOGS/axioms.log"
[ -s "$LOGS/axioms.log" ] || { echo "EMPTY AXIOMS LOG: the axiom step printed nothing"; exit 1; }
if grep -E 'sorryAx|ofReduceBool|ofReduceNat|trustCompiler' "$LOGS/axioms.log"; then echo "FORBIDDEN AXIOM"; exit 1; fi

step "6. statement fidelity: every challenge constant redeclared by the solution must match it exactly"
dump() {  # $1 = module, $2 = tag
  { printf 'import %s\n' "$1"; sed -e "s/DUMPMOD/$1/g" -e "s#OUTFILE#$LOGS/$2.tsv#" scripts/DumpBody.lean; } > "$LOGS/Dump$2.lean"
  lake env lean "$LOGS/Dump$2.lean"
}
dump ComparatorChallenges.ThomsonN10 Challenge
cut -f1 "$LOGS/Challenge.tsv" > "$LOGS/Challenge.names"
DUMP_ONLY="$LOGS/Challenge.names" dump ThomsonN10.Solution Solution
if grep -q 'ThomsonN10\.' "$LOGS/Solution.tsv"; then
  python3 scripts/compare_statements.py "$LOGS/Challenge.tsv" "$LOGS/Solution.tsv" | tee "$LOGS/statement.log"
else
  echo "DEFERRED (foundation stage): ThomsonN10/Solution.lean declares no constants yet, so there is"
  echo "nothing to compare. The comparison becomes mandatory as soon as the solution redeclares the"
  echo "challenge constants; scripts/negative-control.sh already exercises it on the challenge itself."
fi

step "DONE: all checks above passed (a failing step stops the script)"
