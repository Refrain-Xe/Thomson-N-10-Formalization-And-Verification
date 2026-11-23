# Theorem Map: Paper Claims to Lean 4 Declarations

Every declaration below is checked by the Lean 4 kernel (`leanprover/lean4:v4.34.1`, Mathlib `d13f23b7`) with zero `sorry`s, zero `native_decide`, and only the three standard axioms `[propext, Classical.choice, Quot.sound]`.

## 1. Fixed Challenge Statements and Strengthened Main Theorem (`formal/lean/ThomsonN10/Solution.lean`)

All 32 declarations (5 definitions with values) of `ComparatorChallenges/ThomsonN10.lean` are matched verbatim under both `pp.all` + `pp.universes` and an injective structural serializer of raw kernel `Expr` / `ConstantInfo` (`levelParams`, `hints`, `safety`) by `scripts/compare_statements.py` (`SKIP = set()`, zero exemptions; full `ThomsonN10.*` cone scanned for `axiom`/`opaque`/`quot` and non-compiler `unsafe`/`partial`; compared Challenge pp-text SHA-256 `d24ec63ba8edf179f036aea0c845ad19c4e9a5b1bec373a971ad87e8f41abc0c`, raw kernel SHA-256 `c8a3af13f36551a95b58e7cfa49a44b02f2324d5588e63e033077edb9940c8ae`), and `Solution.lean` additionally exports `ThomsonN10.thomson_ten_main` matching Theorem 1.1 verbatim.

| Mathematical Object / Claim | Lean Declaration | File & Line (`formal/lean/ThomsonN10/`) |
|---|---|---|
| Euclidean space $\mathbb{R}^3$ | `ThomsonN10.R3` | `Solution.lean:58` |
| Admissible $n$-point unit-sphere configurations | `ThomsonN10.SphereConfig` | `Solution.lean:62` |
| Coulomb energy $\sum_{i<j}\|x_i - x_j\|^{-1}$ | `ThomsonN10.coulombEnergy` | `Solution.lean:66` |
| Cylindrical coordinates $(\rho,\theta,h)$ | `ThomsonN10.cyl` | `Solution.lean:70` |
| $D_{4d}$ gyroelongated square bipyramid `gyroSqDip z` | `ThomsonN10.gyroSqDip` | `Solution.lean:76` |
| Admissibility of `gyroSqDip z` ($z \in (0,1)$) | `ThomsonN10.gyroSqDip_injective`, `gyroSqDip_mem` | `Solution.lean:146`, `194` |
| Milestone M0 ($E(x) \ge 45/2 = 22.5$) | `ThomsonN10.thomson_ten_M0` | `Solution.lean:213` |
| Milestone M1 ($E(x) \ge 517/16 = 32.3125$, via deg-3 Legendre $\ge 162/5$) | `ThomsonN10.thomson_ten_M1` | `Solution.lean:219` |
| **Challenge Target (Global Optimality)** | `ThomsonN10.thomson_ten` | `Solution.lean:343` |
| **Challenge Target ($O(3)\times S_{10}$ Uniqueness)** | `ThomsonN10.thomson_ten_unique` | `Solution.lean:369` |
| **Theorem 1.1 Verbatim ($\exists z^* \in [z^*_{\mathrm{lo}}, z^*_{\mathrm{hi}}]$, `critGap` $=0$, optimality & $\iff$ uniqueness)** | `ThomsonN10.thomson_ten_main` | `Solution.lean:411` |

## 2. Stage B Proof Spine (`formal/lean/ThomsonN10/`)

| Paper Section | Mathematical Step | Lean Declaration | File & Line (`formal/lean/ThomsonN10/`) |
|---|---|---|---|
| §2.1 | Warm-up bounds M0 ($45/2$) & M1 ($517/16$) | `M0M1.m0_lower_bound`, `M0M1.m1_lower_bound` | `M0M1.lean:27`, `214` |
| §4.1 | Three-point spherical kernels $Q_k(u,v,t)$ | `StageB.Q3` | `StageB/ThreePoint.lean:141` |
| §4.1 | Three-point Gram positivity $\det G \ge 0$ | `StageB.detG_nonneg_of_unit` | `StageB/ThreePoint.lean:86` |
| §7.1 | Four-point linear dependence $\det_4 = 0$ in $\mathbb{R}^3$ | `StageB.det4_eq_zero_of_unit` | `StageB/ThreePoint.lean:105` |
| §4.1 (Lemma 4.1) | Three-point harmonic positivity $\sum_{i,j,l} h \ge 0$ | `StageB.PolyKron.sum_harmListEv_nonneg` | `StageB/PolyKron.lean:1290` |
| §4.1 | Untyped $S_3$ 10-point assembly identity | `StageB.cap_assembly_10` | `StageB/ThreePoint.lean:336` |
| §9.1 | Mathlib-free pure `Int`/`Nat` engine (`BPiece`, `Poly3`, `Trie`, `kev2T`) | `StageB.PolyKron.BPiece`, `StageB.PolyKronFast.Trie`, `kev2T` | `StageB/PolyKronCore.lean:52`, `198`, `225` |
| §9.1 | $3\text{D}$ Kronecker polynomial zero lemma | `StageB.PolyKron.eq_zero_of_kev3_zero` | `StageB/PolyKron.lean:355` |
| §9.1 | $2\text{D}$-Kronecker multi-slice zero lemma | `StageB.PolyKronFast.eq_zero_of_kev2_slices` | `StageB/PolyKronFast.lean:468` |
| §6.2 | Bernstein polynomial nonnegativity on $[u_1/u_2, w_1/w_2]$ | `StageB.PolyKron.BPiece.nonneg` | `StageB/PolyKron.lean:137` |
| **§5 (Cert 2)** | **Antipodal forcing ($E \le E_{\mathrm{gsd,hi}} \implies \exists i\ne j, \langle x_i,x_j\rangle < -4/5$)** | `StageB.AntiForcingCert.exists_near_antipodal` | `StageB/AntiForcingCert.lean:473` |
| §6.1 | Global cap slack polynomial identity (via 19 Kronecker slices) | `StageB.CapCert.id_slack` *(private)* | `StageB/CapCert.lean:336` |
| §6.1 | Global cap 1D minorant $H(t) \le (1+R_2)\varphi(t)$ on $[-1, 1)$ | `StageB.CapCert.minorCap_bound` *(private)* | `StageB/CapCert.lean:542` |
| §6.2 | $7$-piece Bernstein exclusion outside $7$ $y$-tubes | `StageB.CapCert.y_in_tube_of_Peps_neg` *(private)* | `StageB/CapCert.lean:600` |
| **§6.2 (Cert 1)** | **Global tube forcing ($E \le E_{\mathrm{gsd,hi}} \implies 7$-tube containment)** | `StageB.CapCert.cap_tube_forcing` | `StageB/CapCert.lean:695` |
| §7.1 | Tube disjointness + five zero-DFS scale-$10^8$ $\det_3/\det_4$ rigidity lemmas (6 declarations) | `StageB.RigidityL45Data.{tubeIv_disjoint_ok, pr_pairs_ok, uu_tri_ok, uul_diag_ok, u012w_ok, twist_ok}` | `StageB/RigidityL45Data.lean:98–261` |
| **§7.1 (L4)** | **Zero-DFS combinatorial rigidity to `nodeOf10` up to $\sigma \in S_{10}$** | `StageB.RigidityL45.l4_combinatorial_rigidity` | `StageB/RigidityL45.lean:400` |
| §7.2 | Orthonormal frame to linear isometry `R3 ≃ₗᵢ[ℝ] R3` & ball check (`l5_frobSq.hi` reduces to `67`; `l5_gs_ok` certifies `≤ 400 = (1/500)^2 × 10^8`) | `StageB.RigidityL45.frameIso` *(private)*, `RigidityL45Data.l5_gs_ok` | `StageB/RigidityL45.lean:764`, `StageB/RigidityL45Data.lean:300` |
| **§7.2 (L5)** | **Zero-SVD explicit Gram–Schmidt alignment on permuted $y_i = x_{\sigma(i)}$ ($\sum \|g(y_i)-P_i\|^2 \le (1/500)^2$)** | `StageB.RigidityL45.l5_gram_schmidt_alignment` | `StageB/RigidityL45.lean:819` |
| §2.2 | Coordinate bridge (`cyl` formula $= \mathrm{gsdPt}\;z\;i$) & closed-form energy | `StageB.LocalMinL6.cyl_gyroSqDip_eq_gsdPt`, `coulombEnergy10_gsdPt` | `StageB/LocalMinL6.lean:98`, `173` |
| §2.2 | IVT stationary height $z^* \in [z^*_{\mathrm{lo}}, z^*_{\mathrm{hi}}]$ & $E(\mathrm{GSD}(z^*)) \le E_{\mathrm{gsd,hi}}$ | `StageB.LocalMinL6.critGap`, `exists_z_star` | `StageB/LocalMinL6.lean:216`, `425` |
| §8.1 | Compact $O(3)$ rotational gauge fixing | `StageB.LocalMinL6.exists_gauge` | `StageB/LocalMinL6.lean:762` |
| §8.2 | Exact $D_{4d}$ equilibrium criticality at $z^*$ | `StageB.LocalMinL6.gsd_critical` | `StageB/LocalMinL6.lean:495` |
| §8.2 | 1D algebraic Bregman quadratic lower bound (Young's inequality applied inline in `local_min_ball`) | `StageB.LocalMinL6.breg_ge_quad` | `StageB/LocalMinL6.lean:629` |
| §8.3 | $30\times 30$ integer-Cholesky penalized Hessian bound ($\mu \ge 991/100000$) | `StageB.LocalMinL6.Q_pen`, `hessian_lower_bound` | `StageB/LocalMinL6.lean:1036`, `1727` |
| **§8.3 (L6)** | **Strict local minimality & equality rigidity ($\implies$) on ball $1/500$** | `StageB.LocalMinL6.local_min_ball` | `StageB/LocalMinL6.lean:1935` |
| §3 | Assembly helper (low energy $\implies$ aligned inside $1/500$ ball) | `ThomsonN10.low_energy_to_ball` *(private)* | `Solution.lean:313` |

## 3. Kernel Decision Sites (`decide +kernel`)

Total non-comment `decide +kernel` invocations in the proof dependency cone (35 modules, 12,088 lines): **52**
(`AntiForcingData`: 7, `CapCertHarmData`: 2, `CapCertBernData`: 9, `CapCertSosData`: 6, `CapCertSosSlice{M9..9}`: 19, `RigidityL45Data`: 7, `LocalMinL6Data`: 2). Zero occurrences of `native_decide`.
