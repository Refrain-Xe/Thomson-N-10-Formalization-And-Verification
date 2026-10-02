#!/usr/bin/env bash
# Negative control for step 6 of check.sh: does the statement comparison have teeth?
# Flips the inequality of thomson_ten in a scratch copy of the challenge file and expects
# compare_statements.py to FAIL, naming exactly that theorem. Run after check.sh
# (needs the built workspace and logs/Challenge.tsv).
# Foundation stage: there is no solution yet, so the untampered challenge dump plays the role the
# solution's dump plays in the N=7 repository; once Solution.lean redeclares the challenge
# constants, compare "$LOGS/Solution.tsv" against the tampered dump instead.
# Adapted from references/thomson-n7-lean/formal/lean/scripts/negative-control.sh.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
LOGS="$ROOT/logs"; mkdir -p "$LOGS"
T="$(mktemp -d)"
sed 's/coulombEnergy (gyroSqDip z) ≤ coulombEnergy x := by/coulombEnergy x ≤ coulombEnergy (gyroSqDip z) := by/' ComparatorChallenges/ThomsonN10.lean > "$T/ChallengeT.lean"
diff ComparatorChallenges/ThomsonN10.lean "$T/ChallengeT.lean" >/dev/null && { echo "mutation did not apply"; exit 1; }
lake env lean --root="$T" -o "$T/ChallengeT.olean" "$T/ChallengeT.lean" >/dev/null 2>&1 || true
{ echo 'import ChallengeT'; sed -e "s/DUMPMOD/ChallengeT/g" -e "s#OUTFILE#$T/ChallengeT.tsv#" scripts/DumpBody.lean; } > "$T/DumpT.lean"
LP="$(lake env printenv LEAN_PATH)"
lake env env LEAN_PATH="$T:$LP" lean "$T/DumpT.lean"
OUT="$(python3 scripts/compare_statements.py "$LOGS/Challenge.tsv" "$T/ChallengeT.tsv" || true)"
printf '%s\n' "$OUT" | tee "$LOGS/negative-control.log"
if printf '%s\n' "$OUT" | grep -q "mismatches: \['ThomsonN10.thomson_ten'\]" && printf '%s\n' "$OUT" | grep -q "STATEMENT COMPARISON: FAILED"; then
  echo "NEGATIVE CONTROL OK: the tampered statement was detected (and only that one)"
else
  echo "NEGATIVE CONTROL FAILED: the comparison did not flag the tampered theorem"; exit 1
fi
