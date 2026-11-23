#!/usr/bin/env bash
# One-command check of the Thomson N=10 package against plain Mathlib.
# Enforces seven gates in sequence (any failure exits non-zero), plus optional Gate 7 kernel replay:
#   0. rejects tracked build caches (__pycache__/, *.pyc, .DS_Store, .lake/, logs/),
#   1. fails closed if SHA256SUMS.txt is missing, verifies all pinned SHA-256 hashes, and rejects
#      tracked-but-unpinned files and untracked .lean files in formal/lean/,
#   2. scans ThomsonN10/Solution.lean AND all supporting ThomsonN10/**/*.lean modules + lakefile.toml
#      for forbidden tokens and soundness-affecting options (string/quote-aware comment stripping),
#   3. fetches the pinned Mathlib cache,
#   4. builds both libraries, enforcing 4 expected `sorry` warnings in ComparatorChallenges and 0 in ThomsonN10/,
#   5. prints the axioms of all 4 challenge theorems + thomson_ten_main + 2 admissibility lemmas and
#      enforces exact 7-declaration coverage + strict whitelist {propext, Classical.choice, Quot.sound},
#   6. compares every challenge declaration against ThomsonN10/Solution.lean under both pp.all + pp.universes
#      AND raw kernel Expr / ConstantInfo (levelParams, hints, safety), while scanning all ThomsonN10.* modules
#      for axiom/opaque/quot,
#   7. (optional, with --replay or --replay-all) replays the compiled .olean dependency cone through
#      Lean.Kernel.Environment.replay.
# Needs: elan (Lean toolchain manager), git, python3. Never run `lake update`.
# Usage: bash scripts/check.sh                (run from anywhere; Gates 0-6)
#        bash scripts/check.sh --replay       (Gates 0-6 + kernel replay of all non-slice modules & slice M9)
#        bash scripts/check.sh --replay-all   (Gates 0-6 + kernel replay including all 19 Kronecker slices)
#        SKIP_BUILD=1 bash scripts/check.sh   (only Gates 0-2, no build)
set -euo pipefail

REPLAY_MODE="none"
for arg in "$@"; do
  case "$arg" in
    --replay)     REPLAY_MODE="standard" ;;
    --replay-all) REPLAY_MODE="all" ;;
    *) echo "UNKNOWN ARGUMENT: $arg (supported: --replay, --replay-all)"; exit 1 ;;
  esac
done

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
  TOP="$(git rev-parse --show-toplevel)"
  CACHED="$(git -C "$TOP" ls-files | grep -E '(__pycache__/|\.pyc$|\.DS_Store$|\.lake/|(^|/)logs/)' || true)"
  [ -z "$CACHED" ] || { echo "TRACKED CACHE FILES (git rm -r --cached them; .gitignore already covers them): $CACHED"; exit 1; }
  echo "none tracked"
else
  echo "not a git work tree: skipped"
fi

step "1. file identity (fail-closed against SHA256SUMS.txt)"
[ -s "$SUMS" ] || { echo "MISSING OR EMPTY $SUMS (fail-closed; run scripts/pin_hashes.sh if intentionally updating pins)"; exit 1; }
while read -r h f; do
  [ -n "$f" ] || continue
  [[ "$h" =~ ^[0-9a-f]{64}$ ]] || { echo "MALFORMED SHA-256 ENTRY in $SUMS: $h $f"; exit 1; }
  [ -e "$f" ] || { echo "MISSING pinned file: $f"; exit 1; }
  [ "$(sha "$f")" = "$h" ] || { echo "HASH MISMATCH: $f"; exit 1; }
done < "$SUMS"
echo "all $(wc -l < "$SUMS" | tr -d ' ') pinned hashes ok"
if command -v git >/dev/null 2>&1 && git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  UNPINNED="$(git ls-files . | grep -v -x -F "$SUMS" | grep -v -x -F -f <(sed 's/^[0-9a-f]*  //' "$SUMS") || true)"
  [ -z "$UNPINNED" ] || { echo "TRACKED BUT UNPINNED FILES (run scripts/pin_hashes.sh): $UNPINNED"; exit 1; }
  UNTRACKED_LEAN="$(git ls-files --others --exclude-standard -- '*.lean' | grep -vE '^(\.lake|logs)/' || true)"
  [ -z "$UNTRACKED_LEAN" ] || { echo "UNTRACKED .lean FILES in formal/lean/: $UNTRACKED_LEAN"; exit 1; }
fi
DISK_UNPINNED_LEAN="$(find . -path './.lake' -prune -o -path './logs' -prune -o -name '*.lean' -print | sed 's|^\./||' | grep -v -x -F -f <(sed 's/^[0-9a-f]*  //' "$SUMS") || true)"
[ -z "$DISK_UNPINNED_LEAN" ] || { echo "UNPINNED .lean FILES ON DISK in formal/lean/: $DISK_UNPINNED_LEAN"; exit 1; }
echo "no unpinned or untracked .lean files in formal/lean/"

step "2. token scan of $SOL and all supporting modules (any soundness-affecting hit is fatal)"
python3 - <<'PY'
import pathlib, re, sys

def strip_lean_comments(s: str) -> str:
    """Lexically strip Lean 4 line/block comments without letting string literals,
    raw string literals, char literals, or French-quoted identifiers blind the scanner."""
    out, i, n, depth = [], 0, len(s), 0
    ident_ch = set("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_'?!.")
    while i < n:
        if depth > 0:
            if s[i:i+2] == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif s[i:i+2] == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if s[i] == "\n" else " ")
                i += 1
            continue

        # depth == 0
        if s[i:i+2] == "--":
            while i < n and s[i] != "\n":
                out.append(" ")
                i += 1
        elif s[i:i+2] == "/-":
            depth += 1
            out.append("  ")
            i += 2
        elif s[i] == '"':
            # Double-quoted string literal: preserve verbatim without opening comments,
            # so "/-" cannot blind the scanner AND s!"{(by sorry : Nat)}" stays visible.
            out.append('"')
            i += 1
            while i < n and s[i] != '"':
                if s[i] == "\\" and i + 1 < n:
                    out.append(s[i:i+2])
                    i += 2
                else:
                    out.append(s[i])
                    i += 1
            if i < n:
                out.append('"')
                i += 1
        elif s[i] == "r" and (i == 0 or s[i-1] not in ident_ch):
            # Possible Lean raw string literal r#"..."# (keep content verbatim without opening comments)
            j = i + 1
            while j < n and s[j] == "#":
                j += 1
            if j > i + 1 and j < n and s[j] == '"':
                hashes = "#" * (j - i - 1)
                end_seq = '"' + hashes
                out.append(s[i:j+1])
                i = j + 1
                while i < n and not s.startswith(end_seq, i):
                    out.append(s[i])
                    i += 1
                if i < n:
                    out.append(end_seq)
                    i += len(end_seq)
            else:
                out.append(s[i])
                i += 1
        elif s[i] == "'" and (i == 0 or s[i-1] not in ident_ch):
            # Possible Lean char literal like '"' or '\\' or '\n'
            if i + 2 < n and s[i+1] != "\\" and s[i+1] != "\n" and s[i+2] == "'":
                out.append("' '")
                i += 3
            elif i + 3 < n and s[i+1] == "\\" and s[i+3] == "'":
                out.append("'  '")
                i += 4
            else:
                out.append(s[i])
                i += 1
        elif s[i] == "«":
            # French-quoted identifier: keep verbatim (so «...» tokens stay visible) without opening comments
            out.append("«")
            i += 1
            while i < n and s[i] != "»":
                out.append(s[i])
                i += 1
            if i < n:
                out.append("»")
                i += 1
        else:
            out.append(s[i])
            i += 1
    if depth != 0:
        raise ValueError(f"Unclosed block comment (depth={depth})")
    return "".join(out)

bad_pat = re.compile(
    r"\b(sorry|sorryAx|admit|native_decide|ofReduceBool|ofReduceNat|trustCompiler|skipKernelTC)\b"
    r"|\b(axiom|opaque|unsafe|partial)\b"
    r"|\b(extern|implemented_by|csimp|delab|app_delab|app_unexpander|unexpander|term_elab|command_elab|tactic_elab|builtin_init|builtin_initialize|macro_inline)\b"
    r"|@\s*\[(?:[^\[\]]|\[[^\]]*\])*\binit\b"
    r"|\battribute\s+\[(?:[^\[\]]|\[[^\]]*\])*\binit\b"
    r"|\bLean\."
    r"|\bopen(?:\s+(?:scoped|private))?(?:\s+[\w.«»]+)*\s+Lean\b"
    r"|\bimport(?:\s+(?:public|private|all|meta))*\s+Lean\b"
    r"|\b(meta|macro|macro_rules|syntax|declare_syntax_cat|elab|elab_rules|notation|infix|infixl|infixr|prefix|postfix|initialize|run_cmd)\b"
    r"|\blocal\s+instance\b"
    r"|#eval\b|#exit\b",
    re.MULTILINE,
)
opt_pat = re.compile(r"\bset_option\s+([^\s]+)")
allowed_opts = {"maxHeartbeats", "maxRecDepth"}

sol_path = pathlib.Path("ThomsonN10/Solution.lean")
all_paths = [pathlib.Path("ThomsonN10.lean")] + sorted(pathlib.Path("ThomsonN10").rglob("*.lean"))
if sol_path not in all_paths:
    print(f"MISSING {sol_path}")
    sys.exit(1)

for p in all_paths:
    clean = strip_lean_comments(p.read_text())
    dequoted = clean.replace("«", " ").replace("»", " ")
    for variant_name, txt in (("clean", clean), ("dequoted", dequoted)):
        m = bad_pat.search(txt)
        if m:
            line = txt[:m.start()].count("\n") + 1
            print(f"FORBIDDEN TOKEN in {p}:{line} ({variant_name}): {m.group(0)!r}")
            sys.exit(1)
    for om in opt_pat.finditer(clean):
        opt = om.group(1)
        line = clean[:om.start()].count("\n") + 1
        if p == sol_path:
            print(f"FORBIDDEN set_option in {p}:{line}: {opt} (Solution.lean allows zero set_option)")
            sys.exit(1)
        if opt not in allowed_opts:
            print(f"FORBIDDEN set_option in {p}:{line}: {opt} (allowed: {sorted(allowed_opts)})")
            sys.exit(1)

lake_txt = pathlib.Path("lakefile.toml").read_text()
m_lake = re.search(
    r"\b(leanOptions|moreLeanArgs|weakLeanArgs|moreGlobalServerArgs|moreServerArgs|precompileModules|supportInterpreter|extern_lib)\b",
    lake_txt,
)
if m_lake:
    print(f"FORBIDDEN compiler/interpreter option in lakefile.toml: {m_lake.group(0)!r}")
    sys.exit(1)
print(f"ThomsonN10.lean, all {len(all_paths) - 1} ThomsonN10/*.lean modules, and lakefile.toml passed full soundness token scan")
PY

if [ "${SKIP_BUILD:-0}" = "1" ]; then echo; echo "SKIP_BUILD=1: stopping before the build."; exit 0; fi

step "3. toolchain and Mathlib (pinned by lean-toolchain, lakefile.toml, lake-manifest.json)"
cat lean-toolchain
lake exe cache get || echo "cache get failed: continuing, Mathlib will compile from source (hours)"

step "4. lake build (the challenge has 4 expected 'declaration uses sorry' warnings; ThomsonN10/ must have none)"
/usr/bin/time -p lake build ThomsonN10 ComparatorChallenges 2>&1 | tee "$LOGS/build.log" | tail -25
[ -s "$LOGS/build.log" ] || { echo "EMPTY BUILD LOG"; exit 1; }
CHAL_SORRY="$(grep -c "warning: $CHAL:.*sorry" "$LOGS/build.log" || true)"
SOL_SORRY="$(grep -cE 'warning: ThomsonN10(\.lean|/.*\.lean):.*sorry' "$LOGS/build.log" || true)"
echo "sorry warnings in $CHAL: $CHAL_SORRY (expect 4)"
echo "sorry warnings in ThomsonN10/:  $SOL_SORRY (expect 0)"
[ "$CHAL_SORRY" = "4" ] || { echo "SORRY COUNT MISMATCH in $CHAL: got $CHAL_SORRY, expected 4"; exit 1; }
[ "$SOL_SORRY" = "0" ] || { echo "SORRY COUNT MISMATCH in ThomsonN10/: got $SOL_SORRY, expected 0"; exit 1; }

step "5. axioms of all challenge theorems, thomson_ten_main, and admissibility lemmas (strict whitelist)"
lake env lean scripts/CheckAxioms.lean | tee "$LOGS/axioms.log"
[ -s "$LOGS/axioms.log" ] || { echo "EMPTY AXIOM LOG"; exit 1; }
python3 - "$LOGS/axioms.log" <<'PY'
import re, sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = {
    "ThomsonN10.thomson_ten_M0",
    "ThomsonN10.thomson_ten_M1",
    "ThomsonN10.thomson_ten",
    "ThomsonN10.thomson_ten_unique",
    "ThomsonN10.thomson_ten_main",
    "ThomsonN10.gyroSqDip_injective",
    "ThomsonN10.gyroSqDip_mem",
}
pat_dep = re.compile(r"^'([^']+)' depends on axioms: \[(.*)\]$")
pat_none = re.compile(r"^'([^']+)' does not depend on any axioms$")

seen = {}
for raw_l in open(sys.argv[1]).read().splitlines():
    l = raw_l.strip()
    if "depends on axioms:" in l or "does not depend on any axioms" in l:
        m_dep = pat_dep.match(l)
        m_none = pat_none.match(l)
        if m_dep:
            name = m_dep.group(1)
            axs = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
        elif m_none:
            name = m_none.group(1)
            axs = set()
        else:
            print(f"UNRECOGNIZED AXIOM LINE: {l}")
            sys.exit(1)
        if name in seen:
            print(f"DUPLICATE AXIOM REPORT FOR: {name}")
            sys.exit(1)
        bad = axs - allowed
        if bad:
            print(f"DISALLOWED AXIOMS {sorted(bad)} in: {l}")
            sys.exit(1)
        seen[name] = axs

missing = sorted(expected - set(seen.keys()))
extra = sorted(set(seen.keys()) - expected)
if missing or extra:
    print(f"DECLARATION SET MISMATCH: missing={missing}, extra={extra}")
    sys.exit(1)
print(f"strict axiom whitelist OK across exact {len(seen)} expected declarations: subset of {sorted(allowed)}")
PY

step "6. statement fidelity: pp.all + raw kernel Expr/ConstantInfo + full ThomsonN10.* axiom/opaque/quot scan"
dump() {  # $1 = module, $2 = tag
  { printf 'import %s\n' "$1"; sed -e "s/DUMPMOD/$1/g" -e "s#OUTFILE#$LOGS/$2.tsv#" scripts/DumpBody.lean; } > "$LOGS/Dump$2.lean"
  lake env lean "$LOGS/Dump$2.lean"
}
dump ComparatorChallenges.ThomsonN10 Challenge
cut -f1 "$LOGS/Challenge.tsv" > "$LOGS/Challenge.names"
DUMP_ONLY="$LOGS/Challenge.names" SCAN_PREFIX=ThomsonN10 dump ThomsonN10.Solution Solution
[ -s "$LOGS/Solution.tsv" ] || { echo "EMPTY Solution.tsv (Solution.lean must directly declare the challenge constants)"; exit 1; }
if python3 scripts/compare_statements.py "$LOGS/Challenge.tsv" "$LOGS/Solution.tsv" | tee "$LOGS/statement.log"; then
  CHAL_CNT="$(wc -l < "$LOGS/Challenge.names" | tr -d ' ')"
  grep -q "^compared: ${CHAL_CNT} " "$LOGS/statement.log" || { echo "UNEXPECTED COMPARED COUNT (expected $CHAL_CNT)"; exit 1; }
  echo "statement comparison OK ($CHAL_CNT declarations, pp + raw kernel Expr/hints/safety)"
else
  echo "STATEMENT COMPARISON FAILED"; exit 1
fi

if [ "$REPLAY_MODE" != "none" ]; then
  step "7. kernel environment replay (Lean.Kernel.Environment.replay, mode=$REPLAY_MODE)"
  cat > "$LOGS/ReplayKernel.lean" <<'LEAN'
import Lean
open Lean

def isCompilerUnsafeRec (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  match n, ci with
  | .str p "_unsafe_rec", .defnInfo v =>
    v.safety == .partial &&
    match env.constants.map₁.get? p with
    | some (.defnInfo pv) => pv.safety == .safe
    | _ => false
  | _, _ => false

def replayModules (label : String) (baseMods : Array Name) (targetMods : Array Name)
    (mustContain : List Name := []) : IO Nat := do
  let t0 ← IO.monoMsNow
  let baseEnv ← importModules (baseMods.map fun m => { module := m }) {} 0
  let fullEnv ← importModules (targetMods.map fun m => { module := m }) {} 0
  let modNames := fullEnv.header.moduleNames
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in fullEnv.constants.map₁.toList do
    if !baseEnv.constants.map₁.contains n then
      if let some mIdx := fullEnv.getModuleIdxFor? n then
        if h : mIdx.toNat < modNames.size then
          let ms := (modNames[mIdx.toNat]'h).toString
          if !(ms == "ThomsonN10" || ms.startsWith "ThomsonN10.") then
            throw <| IO.userError s!"[{label}] Unexpected non-ThomsonN10 constant in replay set: {n} (from {ms})"
      match ci with
      | .axiomInfo _ | .opaqueInfo _ | .quotInfo _ =>
        throw <| IO.userError s!"[{label}] FORBIDDEN axiom/opaque/quot during replay: {n}"
      | .defnInfo v =>
        if v.safety != .safe && !isCompilerUnsafeRec fullEnv n ci then
          throw <| IO.userError s!"[{label}] FORBIDDEN unsafe/partial def during replay: {n}"
      | .inductInfo v =>
        if v.isUnsafe then
          throw <| IO.userError s!"[{label}] FORBIDDEN unsafe inductive during replay: {n}"
      | _ => pure ()
      newConsts := newConsts.insert n ci
  for req in mustContain do
    if !newConsts.contains req then
      throw <| IO.userError s!"[{label}] Required constant not in replay set: {req}"
  let _ ← Kernel.Environment.replay newConsts baseEnv.toKernelEnv
  let dt := (← IO.monoMsNow) - t0
  IO.println s!"[{label}] replayed {newConsts.size} constants via Lean.Kernel.Environment.replay OK ({dt} ms)"
  return newConsts.size

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let allSlices := args.contains "--all-slices"
  let coreDataMods : Array Name := #[
    `ThomsonN10.StageB.PolyKronCore,
    `ThomsonN10.StageB.AntiForcingData,
    `ThomsonN10.StageB.CapCertHarmData,
    `ThomsonN10.StageB.CapCertBernData,
    `ThomsonN10.StageB.CapCertSosData
  ]
  let sliceMods : Array Name := #[
    `ThomsonN10.StageB.CapCertSosSliceM9,
    `ThomsonN10.StageB.CapCertSosSliceM8,
    `ThomsonN10.StageB.CapCertSosSliceM7,
    `ThomsonN10.StageB.CapCertSosSliceM6,
    `ThomsonN10.StageB.CapCertSosSliceM5,
    `ThomsonN10.StageB.CapCertSosSliceM4,
    `ThomsonN10.StageB.CapCertSosSliceM3,
    `ThomsonN10.StageB.CapCertSosSliceM2,
    `ThomsonN10.StageB.CapCertSosSliceM1,
    `ThomsonN10.StageB.CapCertSosSlice0,
    `ThomsonN10.StageB.CapCertSosSlice1,
    `ThomsonN10.StageB.CapCertSosSlice2,
    `ThomsonN10.StageB.CapCertSosSlice3,
    `ThomsonN10.StageB.CapCertSosSlice4,
    `ThomsonN10.StageB.CapCertSosSlice5,
    `ThomsonN10.StageB.CapCertSosSlice6,
    `ThomsonN10.StageB.CapCertSosSlice7,
    `ThomsonN10.StageB.CapCertSosSlice8,
    `ThomsonN10.StageB.CapCertSosSlice9
  ]
  let n1 ← replayModules "Pass 1 (Mathlib-free core+data from Init)" #[`Init] coreDataMods
  let n2 ← replayModules "Pass 2 (Proof+Data+Solution modules)" (#[`Mathlib] ++ coreDataMods ++ sliceMods) #[`ThomsonN10.Solution]
    [`ThomsonN10.thomson_ten_M0, `ThomsonN10.thomson_ten_M1, `ThomsonN10.thomson_ten,
     `ThomsonN10.thomson_ten_unique, `ThomsonN10.thomson_ten_main]
  let replaySlices := if allSlices then sliceMods else #[`ThomsonN10.StageB.CapCertSosSliceM9]
  let mut n3 := 0
  for sm in replaySlices do
    let k ← replayModules s!"Pass 3 ({sm})" (#[`Init] ++ coreDataMods) #[sm]
    n3 := n3 + k
  IO.println s!"TOTAL KERNEL REPLAY OK: {n1 + n2 + n3} constants (Pass1={n1}, Pass2={n2}, Pass3={n3})"
LEAN
  if [ "$REPLAY_MODE" = "all" ]; then
    lake env lean --run "$LOGS/ReplayKernel.lean" --all-slices | tee "$LOGS/replay.log"
  else
    lake env lean --run "$LOGS/ReplayKernel.lean" | tee "$LOGS/replay.log"
  fi
  grep -q "^TOTAL KERNEL REPLAY OK:" "$LOGS/replay.log" || { echo "KERNEL REPLAY DID NOT COMPLETE"; exit 1; }
fi

step "DONE: all checks above passed (a failing step stops the script)"
