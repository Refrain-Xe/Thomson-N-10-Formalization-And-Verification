#!/usr/bin/env bash
# Negative controls for the Thomson N=10 Lean verification suite (run after scripts/check.sh):
#   (a)  Statement-comparison negative control: flips the inequality of thomson_ten in a scratch
#        copy of the challenge file and verifies compare_statements.py rejects Solution.tsv against
#        ChallengeT.tsv, naming ONLY ThomsonN10.thomson_ten (with zero other mismatches).
#   (a2) Kernel ConstantInfo negative control: changes `def SphereConfig` to `abbrev SphereConfig`
#        (leaving pp.all text identical!) and verifies compare_statements.py catches the
#        ReducibilityHints mismatch on ThomsonN10.SphereConfig.
#   (b)  Kernel-reduction negative control: asserts a false certificate boolean via `decide +kernel`
#        and verifies the Lean 4 kernel rejects it.
#   (c)  Static soundness-scanner negative controls: verifies Gate 2's comment stripper and token
#        scanner reject 21 bypass probes (string/raw-string/French-quote comment blinding, interpolated-string
#        sorry/native_decide, multiline open Lean, import all Lean, direct Lean.Meta.*, spaced and
#        nested-bracket extern attributes, builtin_initialize, option prefix/quote/linter bypasses).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
LOGS="$ROOT/logs"; mkdir -p "$LOGS"
[ -s "$LOGS/Solution.tsv" ] || { echo "MISSING $LOGS/Solution.tsv: run bash scripts/check.sh first"; exit 1; }
T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT

# (a) Statement tamper check against Solution.tsv
sed 's/coulombEnergy (gyroSqDip z) ≤ coulombEnergy x := by/coulombEnergy x ≤ coulombEnergy (gyroSqDip z) := by/' ComparatorChallenges/ThomsonN10.lean > "$T/ChallengeT.lean"
diff ComparatorChallenges/ThomsonN10.lean "$T/ChallengeT.lean" >/dev/null && { echo "mutation did not apply"; exit 1; }
lake env lean --root="$T" -o "$T/ChallengeT.olean" "$T/ChallengeT.lean" >/dev/null 2>&1
[ -s "$T/ChallengeT.olean" ] || { echo "ChallengeT.olean was not generated"; exit 1; }
{ echo 'import ChallengeT'; sed -e "s/DUMPMOD/ChallengeT/g" -e "s#OUTFILE#$T/ChallengeT.tsv#" scripts/DumpBody.lean; } > "$T/DumpT.lean"
LP="$(lake env printenv LEAN_PATH)"
lake env env LEAN_PATH="$T:$LP" lean "$T/DumpT.lean"
OUT="$(python3 scripts/compare_statements.py "$T/ChallengeT.tsv" "$LOGS/Solution.tsv" || true)"
printf '%s\n' "$OUT" | tee "$LOGS/negative-control.log"
if printf '%s\n' "$OUT" | grep -q "kind/universe/type mismatches: \['ThomsonN10.thomson_ten'\]" \
   && printf '%s\n' "$OUT" | grep -q "missing in Solution: \[\]" \
   && printf '%s\n' "$OUT" | grep -q "definition value/hints/safety mismatches: \[\]" \
   && printf '%s\n' "$OUT" | grep -q "axiom/opaque/quot/unsafe/partial declared in Solution cone: \[\]" \
   && printf '%s\n' "$OUT" | grep -q "STATEMENT COMPARISON: FAILED"; then
  echo "NEGATIVE CONTROL (a) OK: statement flip against Solution.tsv detected (and only that theorem)"
else
  echo "NEGATIVE CONTROL (a) FAILED: the comparison did not flag the tampered theorem cleanly"; exit 1
fi

# (a2) ReducibilityHints-only tamper check (pp.all text unchanged, raw kernel ConstantInfo differs)
sed 's/^def SphereConfig/abbrev SphereConfig/' ComparatorChallenges/ThomsonN10.lean > "$T/ChallengeH.lean"
diff ComparatorChallenges/ThomsonN10.lean "$T/ChallengeH.lean" >/dev/null && { echo "hints mutation did not apply"; exit 1; }
lake env lean --root="$T" -o "$T/ChallengeH.olean" "$T/ChallengeH.lean" >/dev/null 2>&1
[ -s "$T/ChallengeH.olean" ] || { echo "ChallengeH.olean was not generated"; exit 1; }
{ echo 'import ChallengeH'; sed -e "s/DUMPMOD/ChallengeH/g" -e "s#OUTFILE#$T/ChallengeH.tsv#" scripts/DumpBody.lean; } > "$T/DumpH.lean"
lake env env LEAN_PATH="$T:$LP" lean "$T/DumpH.lean"
HOUT="$(python3 scripts/compare_statements.py "$T/ChallengeH.tsv" "$LOGS/Solution.tsv" || true)"
printf '%s\n' "$HOUT" >> "$LOGS/negative-control.log"
if printf '%s\n' "$HOUT" | grep -q "definition value/hints/safety mismatches: \['ThomsonN10.SphereConfig'\]" \
   && printf '%s\n' "$HOUT" | grep -q "missing in Solution: \[\]" \
   && printf '%s\n' "$HOUT" | grep -q "kind/universe/type mismatches: \[\]" \
   && printf '%s\n' "$HOUT" | grep -q "axiom/opaque/quot/unsafe/partial declared in Solution cone: \[\]" \
   && printf '%s\n' "$HOUT" | grep -q "STATEMENT COMPARISON: FAILED"; then
  echo "NEGATIVE CONTROL (a2) OK: ReducibilityHints-only mutation detected via raw kernel ConstantInfo"
else
  echo "NEGATIVE CONTROL (a2) FAILED: hints mutation not caught cleanly"; printf '%s\n' "$HOUT"; exit 1
fi

# (b) Kernel certificate tamper check (decide +kernel must reject a false certificate assertion)
cat > "$T/TamperKernel.lean" <<'LEAN'
import ThomsonN10.StageB.LocalMinL6Data
theorem bad_cert : ThomsonN10.StageB.LocalMinL6Data.checkHChol = false := by
  decide +kernel
LEAN
if KOUT="$(lake env lean "$T/TamperKernel.lean" 2>&1)"; then
  echo "NEGATIVE CONTROL (b) FAILED: Lean accepted a false decide +kernel certificate!"
  exit 1
fi
if printf '%s\n' "$KOUT" | grep -qiE "type mismatch|proved that the proposition"; then
  echo "NEGATIVE CONTROL (b) OK: Lean kernel rejected false certificate assertion"
else
  echo "NEGATIVE CONTROL (b) UNEXPECTED ERROR: $KOUT"; exit 1
fi

# (c) Gate 2 scanner tamper checks (comment-blinding & option/token bypasses)
python3 - "$ROOT/scripts/check.sh" <<'PY'
import re, sys

check_src = open(sys.argv[1]).read()
m = re.search(r"python3 - <<'PY'\n(.*?)\nPY", check_src, re.S)
assert m, "Could not extract Gate 2 scanner from check.sh"
scanner_src = m.group(1)
# Execute only function/regex definitions (up to sol_path = ...)
prefix = scanner_src.split("sol_path = ")[0]
ns = {}
exec(prefix, ns)
strip_lean_comments = ns["strip_lean_comments"]
bad_pat = ns["bad_pat"]
opt_pat = ns["opt_pat"]
allowed_opts = ns["allowed_opts"]

def accepted(src: str) -> bool:
    clean = strip_lean_comments(src)
    deq = clean.replace("«", " ").replace("»", " ")
    if bad_pat.search(clean) or bad_pat.search(deq):
        return False
    for om in opt_pat.finditer(clean):
        if om.group(1) not in allowed_opts:
            return False
    return True

cases = {
    "string_comment_blind": 'def s := "/-"\naxiom bogus : False\n',
    "raw_string_comment_blind": 'def s := r#"/-"#\naxiom bogus : False\n',
    "french_quote_comment_blind": 'def «/-» := 0\naxiom bogus : False\n',
    "interpolated_sorry": 'def s : String := s!"{(by sorry : Nat)}"\n',
    "interpolated_native_decide": 'def s : String := s!"{(by native_decide : Bool)}"\n',
    "in_axiom": 'open Nat in axiom bogus : False\n',
    "nonrec_opaque": 'nonrec opaque foo : Nat := 0\n',
    "multi_attr_extern": '@[inline, extern "c_foo"] def bar : Nat := 0\n',
    "space_at_attr_extern": '@ [extern "c_foo"] def bar : Nat := 0\n',
    "attr_extern": 'attribute [extern "c_foo"] bar\n',
    "nested_bracket_attr_extern": 'attribute [foo [1], extern "c_foo"] bar\n',
    "builtin_initialize": 'builtin_initialize x : Nat := 0\n',
    "option_prefix_bypass": 'set_option maxHeartbeatsFoo 1\n',
    "option_french_quote": 'set_option «maxHeartbeats» 1\n',
    "option_linter_all": 'set_option linter.all false\n',
    "import_lean": 'import Lean\n',
    "import_all_lean": 'import all Lean\n',
    "open_lean": 'open Foo Lean\n',
    "multiline_open_lean": 'open\n  Lean\n',
    "direct_lean_meta": 'def x := Lean.Meta.mkFreshExprMVar\n',
    "scoped_notation": 'scoped notation "x" => 0\n',
}
for name, snippet in cases.items():
    assert not accepted(snippet), f"NEGATIVE CONTROL (c) FAILED: Gate 2 accepted {name!r}"
assert accepted("-- comment with axiom sorry\nset_option maxHeartbeats 1000\ndef ok := 1\n"), \
    "NEGATIVE CONTROL (c) FAILED: Gate 2 rejected valid snippet"
print(f"NEGATIVE CONTROL (c) OK: Gate 2 rejected all {len(cases)}/{len(cases)} scanner-bypass probes")
PY
