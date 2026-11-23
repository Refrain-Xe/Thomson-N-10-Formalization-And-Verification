# Progress and Verification Log (`PROGRESS.md`)

This log records the complete development, Stage A numerical closure, Stage B Lean 4 formalization, automated gate results, and independent audit history for the Thomson $N = 10$ proof package.

---

## 1. Repository Foundation and Frozen Challenge Setup (2026-10-02, commits `a796d3d`–`ea36320`)

1. **Frozen challenge package (`formal/lean/ComparatorChallenges/ThomsonN10.lean`):**
   - Pinned `leanprover/lean4:v4.34.1` (`formal/lean/lean-toolchain`) and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612` (`formal/lean/lake-manifest.json`), with `lake update` never invoked.
   - Defined `R3`, `SphereConfig`, `coulombEnergy`, `cyl`, `gyroSqDip z` (upper square at height $+z$, azimuths $\pi/4 + k\pi/2$; lower square at height $-z$, azimuths $k\pi/2$; poles at $(0,0,\pm 1)$), proved admissibility (`gyroSqDip_injective`, `gyroSqDip_mem`), and fixed four challenge targets (`thomson_ten_M0`: $E \ge 45/2$; `thomson_ten_M1`: $E \ge 517/16$; `thomson_ten`: global optimality; `thomson_ten_unique`: $O(3) \times S_{10}$ uniqueness).
   - Commit `ea36320` adjusted three proof-body tactic lines in `gsd_north`, `gyroSqDip_injective`, and `gyroSqDip_mem` for compatibility with Mathlib `d13f23b7` while leaving all definitions and theorem statements unchanged. Since `ea36320`, `ComparatorChallenges/ThomsonN10.lean` has remained frozen byte-for-byte (SHA-256 `3d4381c411934ced92149abb85c1d7c078af12a67a75b05c82812effe2289b45`).
2. **Numerical optimization and family verification (`numerics/`):**
   - `python3 numerics/optimize.py` (64 random starts, seed `20261002`, L-BFGS-B + SLSQP polish): 64/64 starts converged identically to $E = 32.716949460147575$ (`|E - E_ref| = 1.476e-10`, `ACCEPTANCE OK`).
   - `python3 numerics/optimize.py --selftest`: exit `0` (`PASS`; rejects $\pm 0.5$-shifted reference energies).
   - `python3 numerics/family.py`: exit `0` (`FAMILY CHECK OK`, $z^* = 0.42268742406638066$, $E(z^*) = 32.716949460147582$, closed-form diff `7.11e-15`, sorted pairwise distance match `3.168e-11`).

---

## 2. Phase 1 — Stage A Exact Rational Certificates and 50-dps Closure (2026-11-23)

- **Structural collapse to two untyped $S_3$ certificates:** Lifting azimuthal harmonics to uncapped $K = M$ eliminated any need for a $(2,8)$-typed slab decomposition:
  1. **Global sharp certificate `certificates/n10-symcap-m1_M10K10.json`** ($[-1, 1]$, $M = K = 10$, 24 blocks): verified out of process by exact rational $LDL^\top$ (`~80 s`, identity error $= 0$), certified bound $32.7169494601\ldots$ within $8.59 \times 10^{-19}$ of $E^*$ (Lean $S_2 = 2^{160}$ integer Cholesky gap $1.834 \times 10^{-18}$), zero spurious contacts.
  2. **Antipodal-forcing certificate `certificates/n10-symcap-m4o5_M6K6.json`** ($[-4/5, 1]$, $M = K = 6$, 20 blocks): verified out of process by exact rational $LDL^\top$ (`0.22 s`, identity error $= 0$), certified bound $32.7266053930 > E_{\mathrm{gsd,hi}} + 9.65 \times 10^{-3}$ (Lean margin $> 9.026 \times 10^{-3}$).
  3. Three additional exploratory comparison certificates (`n10-symcap-m19o20_M8K8.json`, `n10-typed28-slab-m99o100_m19o20_M7K7.json`, `n10-typed28-cap-m1_m99o100_M7K7.json`) are also archived in `certificates/` and verified in Table 2 of `paper/main.tex`.
- **Independent 50-dps interval closure (`python3 numerics/bounds/stage_a_closure.py`):** exit `0` (~80–83 s, immune to `python3 -O`), producing `numerics/bounds/results/stage_a_closure.json` (`"closed": true`):
  - $z^* \in [211343712021993033 / (5 \times 10^{17}),\; 422687424043986067 / 10^{18}]$ isolation and $E(\mathrm{GSD}(z^*)) \le E_{\mathrm{gsd,hi}}$ (margin $\ge 3.13 \times 10^{-17}$);
  - 7-piece Bernstein L3 tube forcing (7 boxes, zero subdivisions, min gap $\ge 9.21 \times 10^{-15}$, $\ge 99.5\times$ margin);
  - zero-DFS $\det_3/\det_4$ L4 combinatorial rigidity;
  - explicit Gram–Schmidt L5 alignment ($\|Y - P\|_F \le 7.18 \times 10^{-4} \le 0.002$);
  - $30 \times 30$ Bregman–Young L6 local coercivity ($\mu_{\mathrm{net}} \ge 0.01977 > 0$);
  - 8/8 automated tamper negative controls passing under both normal `python3` and `python3 -O`.

---

## 3. Phase 2 — Stage B Complete Lean 4 Kernel Formalization (2026-11-23 – 2026-11-24)

- **35 modules under `formal/lean/ThomsonN10/` (12,088 lines, 1.69 MB, 52 `decide +kernel` sites, 0 `sorry`, 0 `native_decide`):**
  - `ThomsonN10/M0M1.lean` (275 lines): proves `thomson_ten_M0` ($\ge 45/2$) and `thomson_ten_M1` (degree-3 Legendre minorant $\ge 162/5 = 32.4 > 517/16$).
  - `ThomsonN10/StageB/` (33 modules, 11,348 lines, 1.65 MB):
    - Pure-`Init` (zero-Mathlib) core `PolyKronCore.lean` (299 lines) separating all 23 data and slice modules from Mathlib imports;
    - 19 `CapCertSosSlice{M9..9}.lean` modules (2D-Kronecker slices, $T \in \{-9,\dots,9\}$, $w(T) \in [191, 249]$) + `CapCertBernData.lean` (7 degree-37 Bernstein pieces) assembled in `CapCert.lean` (912 lines) to prove `cap_tube_forcing`;
    - `AntiForcingData.lean` + `AntiForcingCert.lean` (481 lines) proving `exists_near_antipodal`;
    - `RigidityL45Data.lean` (7 `decide +kernel` checks; `l5_frobSq.hi` reduces definitionally to `67`, and `l5_gs_ok` certifies `l5_frobSq.hi ≤ 400 = (1/500)^2 × 10^8`) + `RigidityL45.lean` (1,059 lines) proving zero-DFS rigidity and zero-SVD Gram–Schmidt alignment;
    - `LocalMinL6Data.lean` + `LocalMinL6.lean` (2,161 lines) proving IVT isolation of $z^*$, compact $O(3)$ gauge fixing, exact equilibrium criticality, Bregman–Young quadratic bound, and $30 \times 30$ integer-Cholesky penalized Hessian coercivity ($\mu \ge 991/100000$, net constant $1/200$).
  - `ThomsonN10/Solution.lean` (465 lines, zero `set_option`): exports all four frozen challenge theorems (`thomson_ten_M0`, `thomson_ten_M1`, `thomson_ten`, `thomson_ten_unique`) plus the strengthened `thomson_ten_main`.
- **Lean 4 verification gates (all exit `0`):**
  - `formal/lean/SHA256SUMS.txt`: pins all 47 other tracked files in `formal/lean/` (47/47 hashes verified).
  - `bash formal/lean/scripts/check.sh`: exit `0` (`8,962` jobs; 4 expected `sorry`s in `ComparatorChallenges/ThomsonN10.lean`, 0 in `ThomsonN10/`; 7/7 declarations strictly within `[propext, Classical.choice, Quot.sound]`; 32/32 challenge declarations matched verbatim under both `pp.all` + `pp.universes` and raw kernel `Expr`/`ConstantInfo`; 2,339 constants scanned across `ThomsonN10.*` cone with 0 disallowed hits).
  - `bash formal/lean/scripts/negative-control.sh`: exit `0` (controls `(a)`, `(a2)` `ReducibilityHints`, `(b)` kernel rejection, and `(c)` 21/21 Gate 2 scanner-bypass probes all passed).
  - `bash formal/lean/scripts/check.sh --replay`: exit `0` (`Lean.Kernel.Environment.replay` verified 2,303 constants: 906 Mathlib-free core/data from `Init`, 1,395 proof/data/solution constants, and 2 constants in widest slice `CapCertSosSliceM9`; `--replay-all` replays all 19 slices).

---

## 4. Phase 3 — Paper Package, Triple Zero-Context Blind Audit, and Release Hardening (2026-11-24)

- Authored publication-grade manuscript `paper/main.tex` (18 pages `amsart`, pure ASCII, 0 Overfull `\hbox`, 0 warnings), `paper/references.bib` (17 entries), 3 vector figures `paper/figures/fig_{gsd,overview,minorant}.{pdf,png}`, `paper/arxiv_metadata.txt`, `paper/thomson-n10-paper.pdf`, `paper/arxiv-submission.tar.gz`, `info/THEOREM_MAP.md`, `REPRODUCE.md`, `README.md`, and Apache-2.0 `LICENSE`.
- Completed a triple independent zero-context adversarial blind audit covering:
  1. **Lean 4 trust boundary & proof soundness** (independent `Lean.collectAxioms`, `pp.all` + raw kernel comparison, full 2,339-constant `ConstantInfo` / 46,076-constant transitive axiom walk, `Lean.Kernel.Environment.replay`, and line-by-line audit of all Stage B proofs): **PASS (0 blockers)**.
  2. **Stage A & numerics audit** (`stage_a_closure.py` normal and `-O`, out-of-process exact verification of all 5 certificates, byte-for-byte reproducibility of all 25 generated Lean modules from the 3 Python exporters): **PASS (0 blockers)**.
  3. **Manuscript, figures & release hygiene audit** (all 18 PDF pages and 3 figures visually inspected, standalone tarball compile tested, all 53 Lean line citations verified): identified 5 release-hygiene items (`LICENSE`, English rewrite of `PROGRESS.md` and `notes/strategy.md`, Author ORCID `0009-0005-2070-2282` + public GitHub URL, companion $N=9$ Zenodo DOI `10.5281/zenodo.24453172`, and clean git commit + clean `stage_a_closure.json` refresh) plus minor wording refinements (`l5_gs_ok`, `ComparatorChallenges` freeze wording, `47 other tracked files`, `typed28_sdpa.py` `-O` hardening) — all resolved and re-verified prior to pushing to GitHub.
