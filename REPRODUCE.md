# Reproducing the Thomson N = 10 Formal Proof and Independent Stage A Checks

This document describes how to verify both the complete Lean 4 kernel-checked proof (Stage B) and the independent 50-digit Python interval-arithmetic certificate verification (Stage A), as well as how to regenerate the arXiv paper figures and submission bundle.

## Requirements

- **Lean 4 formal proof (Stage B):** `elan`, `git`, `python3`, ~14 GB RAM for a parallel cold rebuild (~8 GB RAM if the 19 slice modules are built sequentially; ~4 GB for a cached check), ~10 GB disk for Mathlib cache.
  - Pinned Lean toolchain: `leanprover/lean4:v4.34.1` (`formal/lean/lean-toolchain`)
  - Pinned Mathlib commit: `d13f23b723b8a846827a245b89c10fc7d3f11612` (`formal/lean/lake-manifest.json`)
  - **Never run `lake update`**, as that modifies dependency pins.
- **Stage A independent numerical certificate verifier & paper figures:** Python 3.10+ with `mpmath`, `numpy`, `scipy`, `matplotlib`.

## 1. One-Command Lean 4 Verification (Official Gate)

From the repository root (`thomson-n10/`):

```sh
bash formal/lean/scripts/check.sh
# Optional: also run Lean.Kernel.Environment.replay on all non-slice modules + widest slice M9
bash formal/lean/scripts/check.sh --replay
```

This script executes every gate in sequence and exits non-zero on any failure:
1. Fails closed if `formal/lean/SHA256SUMS.txt` is missing, verifies the SHA-256 digest of all 47 other tracked files in `formal/lean/` (enforcing in particular that `ComparatorChallenges/ThomsonN10.lean` is untouched), and rejects any tracked-but-unpinned file, untracked `.lean` file in `formal/lean/`, or tracked bytecode cache.
2. Scans `ThomsonN10/Solution.lean` (zero `set_option` allowed), `ThomsonN10.lean`, all 35 modules in `ThomsonN10/` (12,088 lines, 52 `decide +kernel` sites, using a string/quote-aware Lean comment stripper), and `lakefile.toml` for forbidden tokens (`sorry`, `sorryAx`, `admit`, `native_decide`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`, `skipKernelTC`, `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`, `extern`, `csimp`, `delab`/`app_delab`/`app_unexpander`, `import`/`open ... Lean`, `meta`, macros/notations, `#eval`, `#exit`), allowing only exact `set_option maxHeartbeats` and `set_option maxRecDepth` outside `Solution.lean`.
3. Fetches the prebuilt Mathlib cache (`lake exe cache get`).
4. Builds `ThomsonN10` and `ComparatorChallenges` (`lake build ThomsonN10 ComparatorChallenges`, 8,962 Lake jobs), enforcing exactly **4** `sorry` warnings in `ComparatorChallenges/ThomsonN10.lean` and **0** in `ThomsonN10/`.
5. Runs `lake env lean scripts/CheckAxioms.lean` and enforces exact 7-declaration coverage + a strict axiom whitelist asserting that `thomson_ten_M0`, `thomson_ten_M1`, `thomson_ten`, `thomson_ten_unique`, `thomson_ten_main`, `gyroSqDip_injective`, and `gyroSqDip_mem` depend solely on subsets of:
   ```text
   [propext, Classical.choice, Quot.sound]
   ```
6. Dumps all 32 declarations (5 definitions with values) of `ComparatorChallenges.ThomsonN10` and `ThomsonN10.Solution` under both `pp.all` + `pp.universes` and an injective structural serializer of raw kernel `Expr` / `ConstantInfo` (`levelParams`, `hints`, `safety`)—while scanning all 2,339 constants across every `ThomsonN10.*` module for `axiom`/`opaque`/`quot` and non-compiler `unsafe`/`partial` declarations—and runs `scripts/compare_statements.py` (`SKIP = set()`, zero exemptions), verifying an exact verbatim match (`STATEMENT COMPARISON: OK`, pp-text SHA-256 `d24ec63ba8edf179f036aea0c845ad19c4e9a5b1bec373a971ad87e8f41abc0c`, raw kernel SHA-256 `c8a3af13f36551a95b58e7cfa49a44b02f2324d5588e63e033077edb9940c8ae`).
7. *(Optional, via `--replay` or `--replay-all`)* Replays the compiled `.olean` dependency cone through `Lean.Kernel.Environment.replay` (Pass 1: Mathlib-free core/data from `Init`; Pass 2: all proof/data/solution modules; Pass 3: widest-bitwidth slice `CapCertSosSliceM9` under `--replay`, or all 19 slices under `--replay-all`).

### Cold rebuild from zero `.olean` cache

To verify every Stage B module and all 19 parallel 2D-Kronecker slices from scratch without reusing compiled `ThomsonN10` or `ComparatorChallenges` artifacts (while keeping Mathlib's cache intact):

```sh
rm -rf formal/lean/.lake/build/lib/lean/ThomsonN10* \
       formal/lean/.lake/build/ir/ThomsonN10* \
       formal/lean/.lake/build/lib/lean/ComparatorChallenges* \
       formal/lean/.lake/build/ir/ComparatorChallenges*
```

On machines with $\le 24$ GB RAM, build the 19 Mathlib-free slice modules sequentially (or in pairs on 16--24 GB machines) before running `check.sh` so peak memory stays around ~6--8 GB rather than exceeding 14 GB (each `CapCertSosSlice*.lean` kernel check peaks at roughly 5.6--6.5 GB RSS and takes ~2--4 minutes at 100% CPU without swapping):

```sh
cd formal/lean
lake build ThomsonN10.StageB.CapCertSosData
for s in M9 M8 M7 M6 M5 M4 M3 M2 M1 0 1 2 3 4 5 6 7 8 9; do
  lake build ThomsonN10.StageB.CapCertSosSlice${s}
done
cd ../..
bash formal/lean/scripts/check.sh
```

### Negative controls (statement fidelity, kernel reduction & Gate 2 scanner)

Run after `check.sh`:

```sh
bash formal/lean/scripts/negative-control.sh
```

This runs four automated negative controls: (a) flips the inequality in `thomson_ten` on a scratch copy of the challenge file and verifies `compare_statements.py` rejects `Solution.tsv`, naming only `ThomsonN10.thomson_ten` with zero other mismatches; (a2) mutates `def SphereConfig` to `abbrev SphereConfig` (leaving `pp.all` text unchanged) and verifies raw kernel `ConstantInfo` catches the `ReducibilityHints` mismatch; (b) asserts a false certificate boolean via `decide +kernel` and verifies the Lean 4 kernel rejects it; and (c) tests 21 static scanner-bypass probes (string/raw-string/French-quote comment-blinding, interpolated-string `sorry`/`native_decide`, option prefix/quote/`linter.all` bypasses, `... in axiom`, multiline `open Lean`, `import all Lean`, direct `Lean.Meta`, spaced/nested-bracket `extern`, `builtin_initialize`) against Gate 2.

## 2. Independent Stage A Verification (Python Exact Fraction + 50-dps Interval Arithmetic)

```sh
python3 numerics/bounds/stage_a_closure.py
```

This runs out-of-process exact rational `LDL^T` verification of both proof-bearing untyped $S_3$ certificates (`n10-symcap-m4o5_M6K6.json` on `[-4/5, 1]` and `n10-symcap-m1_M10K10.json` on `[-1, 1]`; `certificates/` also archives 3 diagnostic comparison certificates tabulated in Table 2 of `paper/main.tex`), 50-digit interval isolation of $z^*$, 50-digit interval Bernstein L3 tube forcing (7 pieces, 7 boxes), 50-digit interval $\det_3/\det_4$ zero-DFS L4 rigidity, 50-digit explicit Gram--Schmidt L5 alignment ($\|Y-P\|_F \le 7.18 \times 10^{-4} \le 0.002$), 50-digit $30\times 30$ Bregman--Young L6 Hessian coercivity ($\mu_{\mathrm{net}} \ge 0.01977 > 0$), and 8/8 negative tamper controls (~80 seconds total, immune to `python3 -O`).

## 3. Regenerating Paper Figures and the arXiv Upload Archive

```sh
python3 paper/figures/make_paper_figures.py
bash paper/build_arxiv_tarball.sh
```

This regenerates `paper/figures/fig_{gsd,overview,minorant}.{pdf,png}` directly from the exact Lean certificate integers and packages `paper/arxiv-submission.tar.gz` ready for arXiv upload.
