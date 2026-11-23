# Proof Strategy and Structural Overview (`notes/strategy.md`)

This note summarizes the proof architecture that settles global optimality and $O(3) \times S_{10}$ uniqueness of the $D_{4d}$ gyroelongated square bipyramid for the $N = 10$ Thomson problem, together with the key structural simplifications over earlier three-point SDP proofs for $N = 7$ and $N = 9$.

---

## 1. Geometry of the $D_{4d}$ Gyroelongated Square Bipyramid (GSD)

For $z \in (0, 1)$, the one-parameter $D_{4d}$ family `gyroSqDip z` places:
- an upper square of radius $\rho = \sqrt{1 - z^2}$ at height $+z$ and azimuths $\pi/4 + k\pi/2$ ($k = 0,1,2,3$),
- a lower square of radius $\rho = \sqrt{1 - z^2}$ at height $-z$ and azimuths $k\pi/2$ ($k = 0,1,2,3$),
- a north pole $(0,0,1)$ (index $8$) and a south pole $(0,0,-1)$ (index $9$).

Its $\binom{10}{2} = 45$ pairwise inner products fall into **7 distinct levels** $\nu_0(z) < \dots < \nu_6(z)$:

| Level | Formula $\nu_k(z)$ | Multiplicity | Value at $z^*$ | Pair class |
|---:|---|---:|---:|---|
| 0 | $-1$ | 1 | $-1.0000000000$ | Pole–pole $(8,9)$ |
| 1 | $-(1 - z^2)/\sqrt{2} - z^2$ | 8 | $-0.7594364465$ | Far cross-square |
| 2 | $2z^2 - 1$ | 4 | $-0.6426707232$ | Square diagonals |
| 3 | $-z$ | 8 | $-0.4226874240$ | Pole–opposite square |
| 4 | $z^2$ | 8 | $+0.1786646584$ | Square edges |
| 5 | $+(1 - z^2)/\sqrt{2} - z^2$ | 8 | $+0.4021071298$ | Near cross-square |
| 6 | $+z$ | 8 | $+0.4226874240$ | Pole–same square |

Setting `critGap z = 0` isolates the unique critical half-height
$$z^* \in \left[\frac{211343712021993033}{5 \times 10^{17}},\; \frac{422687424043986067}{10^{18}}\right] \quad (\text{width } 10^{-18}),$$
with $z^* \approx 0.42268742404398606617$ and $E(\mathrm{GSD}(z^*)) \approx 32.71694946014758815456 \le E_{\mathrm{gsd,hi}} := 327169494601475882 / 10^{16}$.

---

## 2. Why $N = 10$ Collapses to Two Untyped $S_3$ Certificates (No Typed Slab, Zero DFS, Zero SVD)

Earlier formal proofs for $N = 7$ and $N = 9$ required typed $(2, N-2)$ pole-ring slab splits, backtracking DFS for combinatorial rigidity, and formal Procrustes/SVD libraries for frame alignment. For $N = 10$, lifting the azimuthal harmonic order to uncapped $K = M$ yields four decisive simplifications:

1. **Global untyped zero-gap closure on all of $[-1, 1]$ (`StageB/CapCert.lean`):**
   A single untyped $S_3$-equivariant degree-18 three-point SDP certificate ($M = K = 10$, 24 blocks) achieves a certified lower bound within $8.59 \times 10^{-19}$ of $E^*$ in exact rational arithmetic (and within $1.834 \times 10^{-18}$ in $S_2 = 2^{160}$ integer Cholesky form inside Lean 4), with zero spurious contacts and **no** $(2,8)$-typed certificate required. (We also solved and archived two $(2,8)$-typed certificates at $M = K = 7$ and one cap certificate on $[-19/20, 1]$ at $M = K = 8$ as diagnostics; see Table 2 of `paper/main.tex`.)
2. **Small untyped antipodal forcing on $[-4/5, 1]$ (`StageB/AntiForcingCert.lean`):**
   A degree-10 untyped $S_3$ certificate ($M = K = 6$, 20 blocks, $S_2 = 2^{72}$) certifies $E(x) \ge 32.725975\ldots > E_{\mathrm{gsd,hi}} + 9.026 \times 10^{-3}$ whenever all $t_{ij} \ge -4/5$, immediately supplying a near-antipodal pole pair $t_{i_0 j_0} < -4/5$.
3. **7-piece degree-37 Bernstein tube forcing (`StageB/CapCertBernData.lean`):**
   The global certificate yields per-pair deficit budget $2\Delta_{\mathrm{cap}} - R_2 \le 9.4546 \times 10^{-17} < \varepsilon_y = 5 \times 10^{-16}$ (safety factor $\ge 5.28\times$). Seven degree-37 Bernstein polynomials on $y = \sqrt{(1-t)/2} \in [0, 1]$ confine every pair either to Tube 0 ($[-1, -1 + 10^{-7}]$) or within $1/20000 = 5 \times 10^{-5}$ of one of $\nu_1(z^*), \dots, \nu_6(z^*)$.
4. **Zero-DFS combinatorial rigidity and zero-SVD Gram–Schmidt alignment (`StageB/RigidityL45.lean`):**
   Because Tubes 1–6 lie strictly above $-4/5$, the forced pair lies in Tube 0. Five kernel-checked scale-$10^8$ interval $\det_3 / \det_4$ lemmas uniquely reconstruct the full 7-color adjacency pattern up to $\sigma \in S_{10}$ with **zero** backtracking search. Explicit Gram–Schmidt orthogonalization on $(x_{\sigma(8)}, x_{\sigma(4)}, x_{\sigma(5)})$ directly constructs $g_1 \in O(3)$ (`frameIso`) placing the configuration inside the Frobenius ball of radius $1/500$ (`l5_frobSq.hi` reduces definitionally to `67`, i.e. $67/10^8$, and `l5_gs_ok` certifies `l5_frobSq.hi ≤ 400 = (1/500)^2 × 10^8`).

---

## 3. Local Strict Minimality and Global Uniqueness (`StageB/LocalMinL6.lean`)

Inside the $1/500$ Frobenius ball around $P = \mathrm{GSD}(z^*)$:
- **Compact $O(3)$ rotational gauge fixing (`exists_gauge`)** maximizes $\sum_i \langle g(y_i), P_i \rangle$ over $g \in O(3)$ so the displacement $d_i = g(y_i) - P_i$ satisfies the linearized rotational orthogonality constraints $\sum_i P_i \times d_i = 0$.
- **Exact equilibrium criticality (`gsd_critical`)** eliminates the first-order term via radial Lagrange multipliers $\lambda_R(z^*), \lambda_P(z^*)$.
- **Algebraic Bregman–Young bound (`breg_ge_quad`)** and a **$30 \times 30$ integer-Cholesky penalized Hessian certificate (`hessian_lower_bound`, $\mu \ge 991/100000$)** establish internally inside `local_min_ball` the net coercivity bound
  $$E(y) - E(P) \;\ge\; \frac{1}{200}\sum_{i=0}^{9}\|g(y_i) - P_i\|^2,$$
  proving both global optimality (`thomson_ten`) and $O(3) \times S_{10}$ uniqueness (`thomson_ten_unique`, `thomson_ten_main`).
