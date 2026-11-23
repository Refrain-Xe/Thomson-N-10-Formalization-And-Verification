# The Thomson Problem for $N = 10$: Complete Lean 4 Formal Proof Package

Among all configurations of ten distinct points on the unit sphere $S^2 \subset \mathbb{R}^3$, the $D_{4d}$ **gyroelongated square bipyramid** `gyroSqDip z*` ($z^* \approx 0.42268742404398606617$, $E(z^*) \approx 32.71694946014758815456$) uniquely minimizes the Coulomb energy $E(x) = \sum_{1 \le i < j \le 10} \|x_i - x_j\|^{-1}$ up to orthogonal transformations $O(3)$ and point relabelings $S_{10}$.

This repository contains the arXiv paper, the complete kernel-checked **Lean 4** formal proof (Stage B), the independent 50-digit interval-arithmetic verification suite (Stage A), all exact certificates, and one-command verification scripts.

## Start Here

- **[paper/main.tex](paper/main.tex)**: arXiv-ready LaTeX manuscript (with vector figures in `paper/figures/` and ready-to-upload archive `paper/arxiv-submission.tar.gz`; metadata in [paper/arxiv_metadata.txt](paper/arxiv_metadata.txt)).
- **[info/THEOREM_MAP.md](info/THEOREM_MAP.md)**: exact section-by-section map from every mathematical lemma in the paper to Lean 4 declarations and line numbers.
- **[REPRODUCE.md](REPRODUCE.md)**: step-by-step build and verification instructions (Lean 4 + Stage A Python checks).
- **[formal/lean/ThomsonN10/Solution.lean](formal/lean/ThomsonN10/Solution.lean)**: complete formal proofs of all four fixed challenge theorems (`thomson_ten_M0`, `thomson_ten_M1`, `thomson_ten`, `thomson_ten_unique`) plus the strengthened `thomson_ten_main`.
- **[formal/lean/ComparatorChallenges/ThomsonN10.lean](formal/lean/ComparatorChallenges/ThomsonN10.lean)**: fixed challenge statements (statements unchanged since initial commit; file frozen since commit `ea36320` and pinned in `SHA256SUMS.txt`).

## Main Theorems Proved in Lean 4

All four challenge statements fixed in `ComparatorChallenges/ThomsonN10.lean` are proved in `ThomsonN10/Solution.lean` on pinned **Lean `v4.34.1`** and **Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`**:

| Lean Theorem | Statement | Axioms |
|---|---|---|
| `ThomsonN10.thomson_ten_M0` | $\forall x \in \mathrm{SphereConfig}\;10,\; 45/2 \le E(x)$ | `[propext, Classical.choice, Quot.sound]` |
| `ThomsonN10.thomson_ten_M1` | $\forall x \in \mathrm{SphereConfig}\;10,\; 517/16 \le E(x)$ | `[propext, Classical.choice, Quot.sound]` |
| `ThomsonN10.thomson_ten` | $\exists z \in (0,1),\; \forall x \in \mathrm{SphereConfig}\;10,\; E(\mathrm{gyroSqDip}\;z) \le E(x)$ | `[propext, Classical.choice, Quot.sound]` |
| `ThomsonN10.thomson_ten_unique` | Every global minimizer equals $g \circ \mathrm{gyroSqDip}\;z \circ \sigma$ for $g \in O(3)$, $\sigma \in S_{10}$, $z \in (0,1)$ | `[propext, Classical.choice, Quot.sound]` |
| `ThomsonN10.thomson_ten_main` | Strengthened outer-quantified theorem: $\exists z^* \in [z^*_{\mathrm{lo}}, z^*_{\mathrm{hi}}]$ ($\mathrm{critGap}(z^*)=0$) proving global optimality and $E(x)=E(\mathrm{GSD}(z^*)) \iff x \in (O(3)\times S_{10})\cdot\mathrm{GSD}(z^*)$ | `[propext, Classical.choice, Quot.sound]` |

## Proof Overview (Two Untyped $S_3$ Certificates, Zero DFS, Zero SVD)

Unlike $N=7$ and $N=9$, our $N=10$ proof requires **no** typed $(2,8)$-slab split, **no** backtracking DFS, and **no** matrix SVD/Procrustes library. Given any configuration $x \in \mathrm{SphereConfig}\;10$ with $E(x) \le E_{\mathrm{gsd,hi}} = 327169494601475882 / 10^{16}$:

1. **Antipodal Forcing (`StageB/AntiForcingCert.lean`):** A small untyped $S_3$-invariant degree-$10$ three-point SDP certificate ($M=K=6$, scale $2^{72}$) on $[-4/5, 1]$ proves that every configuration with all $t_{ij} \ge -4/5$ satisfies $E(x) \ge 32.725975\ldots > E_{\mathrm{gsd,hi}} + 9.026 \times 10^{-3}$, forcing at least one near-antipodal pair $t_{i_0 j_0} < -4/5$.
2. **Global Sharp $S_3$ Certificate & Bernstein Tube Forcing (`StageB/CapCert.lean`):** A single global untyped $S_3$-invariant degree-$18$ three-point SDP certificate ($M=K=10$, scale $2^{160}$, verified across **19 parallel 2D-Kronecker slices** via binary bit-tries) on all of $[-1, 1]$ yields a certified lower bound within $1.834 \times 10^{-18}$ of $E(\mathrm{gyroSqDip}\;z^*)$ (per-pair deficit budget $2\Delta_{\mathrm{cap}} - R_2 \le 9.4546 \times 10^{-17} < \varepsilon_y = 5 \times 10^{-16}$). A $7$-piece degree-$37$ Bernstein polynomial certificate (`CapCertBernData.lean`) forces every pair either into Tube 0 ($[-1, -1 + 10^{-7}]$) or within $1/20000 = 5 \times 10^{-5}$ of one of the six interior levels $\nu_1(z^*),\dots,\nu_6(z^*)$.
3. **Zero-DFS Rigidity & Explicit Gram–Schmidt Alignment (`StageB/RigidityL45.lean`):** Five kernel-checked scale-$10^8$ interval $\det_3/\det_4$ lemmas directly determine a permutation $\sigma \in S_{10}$ matching all 45 pair colors to `nodeOf10` with **zero** DFS, and explicit Gram–Schmidt orthogonalization on $(x_{\sigma(8)}, x_{\sigma(4)}, x_{\sigma(5)})$ yields $g_1 \in O(3)$ with $\sum_{i=0}^9 \|g_1(x_{\sigma(i)}) - \mathrm{GSD}(z^*)_i\|^2 \le (1/500)^2$ (`l5_frobSq.hi` reduces definitionally to `67`, i.e., `67/10^8`, and `l5_gs_ok` certifies `l5_frobSq.hi ≤ 400 = (1/500)^2 × 10^8`) with **zero** SVD machinery.
4. **Strict Local Minimality (`StageB/LocalMinL6.lean`):** IVT isolation of $z^*$ (width $10^{-18}$, `critGap z* = 0`), compact $O(3)$ rotational gauge fixing, exact equilibrium criticality, an algebraic Bregman–Young quadratic bound, and a $30\times 30$ integer-Cholesky penalized Hessian bound ($\mu \ge 991/100000$) establish internally inside `local_min_ball` that $E(y) - E(P) \ge \frac{1}{200}\sum_{i=0}^9 \|g(y_i) - P_i\|^2$, concluding global optimality and $O(3) \times S_{10}$ uniqueness.

## Repository Layout

```text
thomson-n10/
├── README.md                  This overview
├── REPRODUCE.md               Full reproduction instructions
├── PROGRESS.md                Campaign and verification log
├── paper/                     arXiv LaTeX source (main.tex), BibTeX, figures, submission tarball
├── info/THEOREM_MAP.md        Paper-to-Lean theorem & line-number index
├── formal/lean/               Self-contained Lake package (Lean v4.34.1, Mathlib d13f23b7; 35 modules, 12,088 lines)
│   ├── ComparatorChallenges/  Fixed challenge statements (frozen since ea36320, pinned in SHA256SUMS.txt)
│   ├── ThomsonN10/Solution.lean  Proofs of M0, M1, thomson_ten, thomson_ten_unique, thomson_ten_main (465 lines)
│   ├── ThomsonN10/M0M1.lean      Self-contained M0 (45/2) and M1 (517/16) proofs (275 lines)
│   ├── ThomsonN10/StageB/        33 Stage B modules (1.65 MB, 11,348 lines, 52 decide +kernel sites)
│   ├── SHA256SUMS.txt            SHA-256 pins for all 47 other tracked files in formal/lean/
│   └── scripts/                  check.sh, CheckAxioms.lean, DumpBody.lean, compare_statements.py, negative-control.sh, pin_hashes.sh
├── certificates/              2 proof-bearing untyped S_3 certificates + 3 archived diagnostic comparison certificates (Table 2)
├── numerics/                  SDP solvers, Stage A 50-dps closure verifier, Lean exporters
├── notes/                     Proof strategy notes
└── LICENSE                    Apache-2.0 license
```

## Quick Verification Commands

```sh
# Lean 4 full verification gate (SHA256 pin + full-cone token scan + build + axioms + statement comparison)
bash formal/lean/scripts/check.sh
bash formal/lean/scripts/negative-control.sh

# Independent Stage A exact Fraction + 50-dps interval-arithmetic verification
python3 numerics/bounds/stage_a_closure.py
```

## Author & License

- **Author:** Yang Li (Changsha University of Science and Technology, Changsha, China; ORCID: [0009-0005-2070-2282](https://orcid.org/0009-0005-2070-2282); Email: `ly3069777195@outlook.com`)
- **License:** Apache-2.0 ([LICENSE](LICENSE))

## References

- J. J. Thomson (1904), *On the structure of the atom*, Phil. Mag. 7, 237–265.
- C. Bachoc, F. Vallentin (2008), *New upper bounds for kissing numbers from semidefinite programming*, J. Amer. Math. Soc. 21, 909–924.
- H. Cohn, J. Woo (2012), *Three-point bounds for energy minimization*, J. Amer. Math. Soc. 25, 929–958.
- L. Kryvonos, L. Liehr, M. A. Taylor (2026), *Energy minimization for eight points on the sphere*, arXiv:2609.22077.
- Vals AI (2026), *The pentagonal bipyramid is the unique minimiser of the Coulomb energy of seven points on the sphere*, https://github.com/huwngtran/thomson-n7-lean.
- Y. Li (2026), *The tricapped trigonal prism is the unique minimizer of the Coulomb energy of nine points on the sphere*, Zenodo preprint, https://doi.org/10.5281/zenodo.24453172, https://github.com/Refrain-Xe/Thomson-N-9-Formalization-And-Verification.
