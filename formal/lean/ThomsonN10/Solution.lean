import Mathlib
import ThomsonN10.M0M1
import ThomsonN10.StageB.AntiForcingCert
import ThomsonN10.StageB.CapCert
import ThomsonN10.StageB.RigidityL45
import ThomsonN10.StageB.LocalMinL6

/-!
# Thomson problem for N = 10 — full formal solution

This file contains kernel-checked proofs of all four challenge statements fixed in
`ComparatorChallenges/ThomsonN10.lean`, plus the strengthened joint theorem `thomson_ten_main`:

* `thomson_ten_M0` : every 10-point configuration of distinct points on the unit sphere has
  Coulomb energy at least `45 / 2 = 22.5`.
* `thomson_ten_M1` : every such configuration has Coulomb energy at least `517 / 16 = 32.3125`
  (proved in `ThomsonN10.M0M1` via a degree-3 Legendre polynomial minorant achieving `162 / 5 = 32.4`).
* `thomson_ten` : some D4d gyroelongated square bipyramid `gyroSqDip z` (`z ∈ (0, 1)`) is a global
  minimiser of the Coulomb energy among all 10-point configurations on the unit sphere `S²`.
* `thomson_ten_unique` : every global minimiser is isometric to `gyroSqDip z` up to an
  orthogonal transformation of `ℝ³` and a relabelling of the 10 points.
* `thomson_ten_main` : strengthened joint theorem fixing a single stationary height
  `z* ∈ [zStarLo, zStarHi] ⊂ (0, 1)` (width `10⁻¹⁸`, `critGap z* = 0`) that globally minimises
  `coulombEnergy` and characterises all global minimisers via `↔`.

The definitions `R3`, `SphereConfig`, `coulombEnergy`, `cyl`, `gyroSqDip` and auxiliary lemmas
through `gyroSqDip_mem` below are a verbatim copy of lines 29–184 of
`ComparatorChallenges/ThomsonN10.lean`.

**The full Stage B proof pipeline (2-certificate untyped `S₃` architecture):**
Let `z* ∈ [zStarLo, zStarHi] ⊂ (0, 1)` be the exact critical height of `gyroSqDip`
(`StageB.LocalMinL6.exists_z_star`), certified via IVT to satisfy `E(gyroSqDip z*) ≤ E_gsd_hi`.
Given any `x ∈ SphereConfig 10` with `E(x) ≤ E_gsd_hi`:
1. *Antipodal forcing (`StageB.AntiForcingCert.exists_near_antipodal`).* An untyped `S₃`-invariant
   degree-10 three-point SDP certificate on `[-4/5, 1]` (`M = 6, K = 6`) proves that every
   configuration with all pairwise dot products `≥ -4/5` has energy strictly above `E_gsd_hi`,
   forcing at least one near-antipodal pair `⟪x i, x j⟫ < -4/5`.
2. *Global cap & L3 tube forcing (`StageB.CapCert.cap_tube_forcing`).* A single global untyped
   `S₃`-invariant degree-18 three-point SDP certificate on the entire interval `[-1, 1]`
   (`M = 10, K = 10`, verified over 19 2D-Kronecker slices with zero spurious contacts) together
   with a 7-piece degree-37 Bernstein certificate forces every pairwise dot product either into
   `[-1, -1 + 10⁻⁷]` (color `0`) or within `1/20000` of one of the 6 interior levels `ν₁(z*), …, ν₆(z*)`.
3. *Zero-DFS combinatorial rigidity & explicit Gram-Schmidt alignment (`StageB.RigidityL45`).*
   Five kernel-checked scale-`10⁸` Gram `det3`/`det4` interval lemmas uniquely determine the
   7-colour edge pattern up to `σ ∈ S₁₀`, and an explicit Gram-Schmidt frame on `(y 8, y 4, y 5)`
   produces a linear isometry `g : R3 ≃ₗᵢ[ℝ] R3` with `∑ i, ‖g (x (σ i)) - gsdPt z* i‖² ≤ (1/500)²`.
4. *Local strict minimality (`StageB.LocalMinL6.local_min_ball`).* Compact `O(3)` Procrustes gauge
   fixing, exact Bregman-Young convexity bounds, and a 30×30 integer Cholesky lower bound on the
   penalised Hessian prove `E(gyroSqDip z*) ≤ E(x)` with equality iff `x` is orthogonally and
   permutationally equivalent to `gyroSqDip z*`.
-/

open Real

namespace ThomsonN10

/-- Euclidean 3-space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- `n` pairwise distinct points on the unit sphere of `ℝ³`.
Injectivity is essential: with `1 / 0 = 0` in Lean, coincident points would otherwise be free. -/
def SphereConfig (n : ℕ) : Set (Fin n → R3) :=
  {x | (∀ i, ‖x i‖ = 1) ∧ Function.Injective x}

/-- Coulomb (Riesz `s = 1`) energy `∑_{i<j} 1 / ‖x i - x j‖`. -/
noncomputable def coulombEnergy {n : ℕ} (x : Fin n → R3) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ‖x i - x j‖⁻¹

/-- The point with cylindrical coordinates `(ρ, θ, h)`. -/
noncomputable def cyl (ρ θ h : ℝ) : R3 := !₂[ρ * cos θ, ρ * sin θ, h]

/-- The D4d gyroelongated square bipyramid with square-height parameter `z` (for `z ∈ (0,1)`):
indices `0..3` are the upper square (height `z`, radius `√(1 - z²)`, angles `π/4 + kπ/2`),
indices `4..7` are the lower square (height `-z`, same radius, angles `kπ/2`, i.e. rotated by
`π/4` against the upper one), index `8` is the north pole and index `9` the south pole. -/
noncomputable def gyroSqDip (z : ℝ) : Fin 10 → R3 := fun i =>
  if (i : ℕ) < 4 then cyl (√(1 - z ^ 2)) (π / 4 + 2 * π * (i : ℕ) / 4) z
  else if (i : ℕ) < 8 then cyl (√(1 - z ^ 2)) (2 * π * ((i : ℕ) - 4) / 4) (-z)
  else if (i : ℕ) = 8 then cyl 0 0 1
  else cyl 0 0 (-1)

/-! ## Auxiliary facts (already proved; they show the definitions are well-posed) -/

lemma norm_sq_cyl_sub (ρ θ h ρ' θ' h' : ℝ) :
    ‖cyl ρ θ h - cyl ρ' θ' h'‖ ^ 2 = ρ ^ 2 + ρ' ^ 2 - 2 * ρ * ρ' * cos (θ - θ') + (h - h') ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [cyl, Fin.sum_univ_three, cos_sub]
  nlinarith [sin_sq_add_cos_sq θ, sin_sq_add_cos_sq θ']

lemma norm_sq_cyl (ρ θ h : ℝ) : ‖cyl ρ θ h‖ ^ 2 = ρ ^ 2 + h ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [cyl, Fin.sum_univ_three, mul_pow]
  nlinarith [sin_sq_add_cos_sq θ]

lemma int_eq_zero_of_cos_eq_one (m : ℕ) (hm : 0 < m) (d : ℤ) (hd : |d| < m)
    (h : cos (2 * π * d / m) = 1) : d = 0 := by
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (n : ℝ) * m = d := by
    field_simp at hn
    nlinarith [Real.pi_pos]
  have h2 : n * (m : ℤ) = d := by exact_mod_cast h1
  have hm2 : (0 : ℤ) < m := by exact_mod_cast hm
  rw [abs_lt] at hd
  rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
  · nlinarith
  · subst hn0; simpa using h2.symm
  · nlinarith

lemma cos_sub_eq_one_of_cyl_eq {ρ θ θ' h : ℝ} (hρ : 0 < ρ)
    (H : cyl ρ θ h = cyl ρ θ' h) : cos (θ - θ') = 1 := by
  have := norm_sq_cyl_sub ρ θ h ρ θ' h
  rw [H, sub_self, norm_zero] at this
  have hρ2 : 0 < ρ ^ 2 := by positivity
  nlinarith

lemma sq_idx_inj {i j : ℕ} (hd : |(i : ℤ) - j| < 4)
    (H : cos (2 * π * ((i : ℝ) - j) / 4) = 1) : i = j := by
  have := int_eq_zero_of_cos_eq_one 4 (by norm_num) ((i : ℤ) - j) (by exact_mod_cast hd)
    (by convert H using 2; push_cast; ring)
  omega

lemma gsd_top {z : ℝ} {i : Fin 10} (hi : (i : ℕ) < 4) :
    gyroSqDip z i = cyl (√(1 - z ^ 2)) (π / 4 + 2 * π * (i : ℕ) / 4) z := by
  simp [gyroSqDip, hi]

lemma gsd_bot {z : ℝ} {i : Fin 10} (hi : 4 ≤ (i : ℕ)) (hi' : (i : ℕ) < 8) :
    gyroSqDip z i = cyl (√(1 - z ^ 2)) (2 * π * ((i : ℕ) - 4) / 4) (-z) := by
  have h4 : ¬ (i : ℕ) < 4 := by omega
  simp [gyroSqDip, h4, hi']

lemma gsd_north {z : ℝ} : gyroSqDip z 8 = cyl 0 0 1 := by
  have h4 : ¬ ((8 : ℕ) < 4) := by norm_num
  simp [gyroSqDip, h4]

lemma gsd_south {z : ℝ} : gyroSqDip z 9 = cyl 0 0 (-1) := by
  have h4 : ¬ ((9 : ℕ) < 4) := by norm_num
  have h8 : ¬ ((9 : ℕ) < 8) := by norm_num
  simp [gyroSqDip, h4, h8]

lemma gsd_cases (i : Fin 10) :
    (i : ℕ) < 4 ∨ (4 ≤ (i : ℕ) ∧ (i : ℕ) < 8) ∨ (i : ℕ) = 8 ∨ (i : ℕ) = 9 := by
  have := i.isLt
  omega

theorem gyroSqDip_injective {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    Function.Injective (gyroSqDip z) := by
  obtain ⟨hz0, hz1⟩ := hz
  have hr : 0 < √(1 - z ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  intro i j hij
  have h2 := congrArg (fun v : R3 => v 2) hij
  rcases gsd_cases i with hi | ⟨hi, hi'⟩ | hi8 | hi9 <;>
    rcases gsd_cases j with hj | ⟨hj, hj'⟩ | hj8 | hj9
  · rw [gsd_top hi, gsd_top hj] at hij
    refine Fin.ext (sq_idx_inj (by rw [abs_lt]; constructor <;> omega) ?_)
    have := cos_sub_eq_one_of_cyl_eq hr hij
    convert this using 2; ring
  · simp [gsd_top hi, gsd_bot hj hj', cyl] at h2; linarith
  · obtain rfl := (Fin.ext hj8 : j = (8 : Fin 10))
    simp [gsd_top hi, gsd_north, cyl] at h2; linarith
  · obtain rfl := (Fin.ext hj9 : j = (9 : Fin 10))
    simp [gsd_top hi, gsd_south, cyl] at h2; linarith
  · simp [gsd_bot hi hi', gsd_top hj, cyl] at h2; linarith
  · rw [gsd_bot hi hi', gsd_bot hj hj'] at hij
    refine Fin.ext (sq_idx_inj (by rw [abs_lt]; constructor <;> omega) ?_)
    have := cos_sub_eq_one_of_cyl_eq hr hij
    convert this using 2; ring
  · obtain rfl := (Fin.ext hj8 : j = (8 : Fin 10))
    simp [gsd_bot hi hi', gsd_north, cyl] at h2; linarith
  · obtain rfl := (Fin.ext hj9 : j = (9 : Fin 10))
    simp [gsd_bot hi hi', gsd_south, cyl] at h2; linarith
  · obtain rfl := (Fin.ext hi8 : i = (8 : Fin 10))
    simp [gsd_top hj, gsd_north, cyl] at h2; linarith
  · obtain rfl := (Fin.ext hi8 : i = (8 : Fin 10))
    simp [gsd_bot hj hj', gsd_north, cyl] at h2; linarith
  · obtain rfl := (Fin.ext hi8 : i = (8 : Fin 10))
    obtain rfl := (Fin.ext hj8 : j = (8 : Fin 10))
    rfl
  · obtain rfl := (Fin.ext hi8 : i = (8 : Fin 10))
    obtain rfl := (Fin.ext hj9 : j = (9 : Fin 10))
    simp [gsd_north, gsd_south, cyl] at h2; norm_num at h2
  · obtain rfl := (Fin.ext hi9 : i = (9 : Fin 10))
    simp [gsd_south, gsd_top hj, cyl] at h2; linarith
  · obtain rfl := (Fin.ext hi9 : i = (9 : Fin 10))
    simp [gsd_south, gsd_bot hj hj', cyl] at h2; linarith
  · obtain rfl := (Fin.ext hi9 : i = (9 : Fin 10))
    obtain rfl := (Fin.ext hj8 : j = (8 : Fin 10))
    simp [gsd_south, gsd_north, cyl] at h2; norm_num at h2
  · obtain rfl := (Fin.ext hi9 : i = (9 : Fin 10))
    obtain rfl := (Fin.ext hj9 : j = (9 : Fin 10))
    rfl

/-- The gyroelongated square bipyramid is an admissible configuration for every `z ∈ (0,1)`. -/
theorem gyroSqDip_mem : ∀ z ∈ Set.Ioo (0 : ℝ) 1, gyroSqDip z ∈ SphereConfig 10 := by
  intro z hz
  refine ⟨fun i => ?_, gyroSqDip_injective hz⟩
  obtain ⟨hz0, hz1⟩ := hz
  have hr : √(1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by nlinarith)
  have : ‖gyroSqDip z i‖ ^ 2 = 1 := by
    rcases gsd_cases i with hi | ⟨hi, hi'⟩ | hi8 | hi9
    · rw [gsd_top hi, norm_sq_cyl, hr]; ring
    · rw [gsd_bot hi hi', norm_sq_cyl, hr]; ring
    · obtain rfl := (Fin.ext hi8 : i = (8 : Fin 10))
      rw [gsd_north, norm_sq_cyl]; norm_num
    · obtain rfl := (Fin.ext hi9 : i = (9 : Fin 10))
      rw [gsd_south, norm_sq_cyl]; norm_num
  nlinarith [norm_nonneg (gyroSqDip z i)]

/-! ## Milestones M0 and M1 (proved via `ThomsonN10.M0M1`) -/

/-- **Milestone M0 (weak lower bound, N = 10).** Every configuration of 10 distinct points on the
unit sphere has Coulomb energy at least `45 / 2 = 22.5`. -/
theorem thomson_ten_M0 :
    ∀ x ∈ SphereConfig 10, (45 / 2 : ℝ) ≤ coulombEnergy x := fun _ hx =>
  ThomsonN10.M0M1.m0_lower_bound hx.1 hx.2

/-- **Milestone M1 (first nontrivial lower bound, N = 10).** Every configuration of 10 distinct
points on the unit sphere has Coulomb energy at least `517 / 16 = 32.3125`. -/
theorem thomson_ten_M1 :
    ∀ x ∈ SphereConfig 10, (517 / 16 : ℝ) ≤ coulombEnergy x := fun _ hx =>
  ThomsonN10.M0M1.m1_lower_bound hx.1 hx.2

/-! ## Full Stage B proofs of `thomson_ten`, `thomson_ten_unique`, and `thomson_ten_main` -/

private lemma gyroSqDip_eq_gsdPt (z : ℝ) :
    gyroSqDip z = StageB.LocalMinL6.gsdPt z := by
  funext i
  exact StageB.LocalMinL6.cyl_gyroSqDip_eq_gsdPt z i

private lemma coulombEnergy_eq_10 (x : Fin 10 → R3) :
    coulombEnergy x = StageB.coulombEnergy10 x := rfl

private lemma coulombEnergy_isometry (g : R3 ≃ₗᵢ[ℝ] R3) (x : Fin 10 → R3) :
    coulombEnergy (fun i => g (x i)) = coulombEnergy x := by
  unfold coulombEnergy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sub, g.norm_map]

private lemma coulombEnergy_perm (x : Fin 10 → R3) (σ : Equiv.Perm (Fin 10)) :
    coulombEnergy (fun i => x (σ i)) = coulombEnergy x := by
  have hdouble : ∀ y : Fin 10 → R3,
      2 * coulombEnergy y = ∑ i : Fin 10, ∑ j : Fin 10, if i = j then 0 else ‖y i - y j‖⁻¹ := by
    intro y
    unfold coulombEnergy
    have hrow : ∀ i : Fin 10,
        (∑ j : Fin 10, if i = j then 0 else ‖y i - y j‖⁻¹) =
        (∑ j ∈ Finset.Ioi i, ‖y i - y j‖⁻¹) + (∑ j ∈ Finset.Iio i, ‖y i - y j‖⁻¹) := by
      intro i
      have huniv : (Finset.univ : Finset (Fin 10)) = insert i (Finset.Ioi i ∪ Finset.Iio i) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi,
          Finset.mem_Iio, true_iff]; exact eq_or_ne j i |>.imp_right lt_or_gt_of_ne |>.imp_right Or.symm
      have hnot : i ∉ Finset.Ioi i ∪ Finset.Iio i := by simp
      have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
      rw [huniv, Finset.sum_insert hnot, Finset.sum_union hdisj]
      simp only [↓reduceIte, zero_add]
      congr 1
      · exact Finset.sum_congr rfl fun j hj => by simp [ne_of_lt (Finset.mem_Ioi.mp hj)]
      · exact Finset.sum_congr rfl fun j hj => by simp [ne_of_gt (Finset.mem_Iio.mp hj)]
    simp_rw [hrow, Finset.sum_add_distrib]
    have hflip : ∑ i : Fin 10, ∑ j ∈ Finset.Iio i, ‖y i - y j‖⁻¹ =
        ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, ‖y i - y j‖⁻¹ := by
      have e1 : ∀ i : Fin 10, ∑ j ∈ Finset.Iio i, ‖y i - y j‖⁻¹ =
          ∑ j : Fin 10, if j < i then ‖y i - y j‖⁻¹ else 0 := fun i => by
        rw [← Finset.sum_filter]; congr 1; ext j; simp
      have e2 : ∀ i : Fin 10, ∑ j ∈ Finset.Ioi i, ‖y i - y j‖⁻¹ =
          ∑ j : Fin 10, if i < j then ‖y i - y j‖⁻¹ else 0 := fun i => by
        rw [← Finset.sum_filter]; congr 1; ext j; simp
      simp_rw [e1, e2]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        by_cases h : j < i <;> simp [h, norm_sub_rev]
    linarith
  have h1 := hdouble (fun i => x (σ i))
  have h2 := hdouble x
  have hperm : (∑ i : Fin 10, ∑ j : Fin 10, if i = j then (0 : ℝ) else ‖x (σ i) - x (σ j)‖⁻¹) =
      ∑ i : Fin 10, ∑ j : Fin 10, if i = j then 0 else ‖x i - x j‖⁻¹ := by
    have hinner : ∀ i : Fin 10,
        (∑ j : Fin 10, if i = j then (0 : ℝ) else ‖x (σ i) - x (σ j)‖⁻¹) =
        ∑ j : Fin 10, if σ i = j then 0 else ‖x (σ i) - x j‖⁻¹ := by
      intro i
      rw [← Equiv.sum_comp σ (fun j => if σ i = j then (0 : ℝ) else ‖x (σ i) - x j‖⁻¹)]
      exact Finset.sum_congr rfl fun j _ => by simp [σ.injective.eq_iff]
    simp_rw [hinner]
    exact Equiv.sum_comp σ (fun i => ∑ j : Fin 10, if i = j then (0 : ℝ) else ‖x i - x j‖⁻¹)
  linarith

private lemma E_gsd_hi_eq_AF :
    StageB.LocalMinL6.E_gsd_hi = StageB.AntiForcingCert.E_gsd_hi := by
  unfold StageB.LocalMinL6.E_gsd_hi StageB.LocalMinL6Data.E_gsd_hi_q
    StageB.AntiForcingCert.E_gsd_hi StageB.AntiForcingData.E_gsd_hi_num
    StageB.AntiForcingData.E_gsd_hi_den
  norm_num

private lemma E_gsd_hi_eq_Cap :
    StageB.LocalMinL6.E_gsd_hi = StageB.CapCert.E_gsd_hi := by
  unfold StageB.LocalMinL6.E_gsd_hi StageB.LocalMinL6Data.E_gsd_hi_q
    StageB.CapCert.E_gsd_hi StageB.CapCertHarmData.E_gsd_hi_num
    StageB.CapCertHarmData.E_gsd_hi_den
  norm_num

private lemma zStarLo_eq_Cap :
    StageB.LocalMinL6Data.zStarLo = StageB.CapCert.zStarLo := by
  norm_num [StageB.LocalMinL6Data.zStarLo, StageB.CapCert.zStarLo]

private lemma zStarHi_eq_Cap :
    StageB.LocalMinL6Data.zStarHi = StageB.CapCert.zStarHi := by
  norm_num [StageB.LocalMinL6Data.zStarHi, StageB.CapCert.zStarHi]

private lemma nuOf10_eq_Cap (k : ℕ) (z : ℝ) :
    StageB.CapCert.nuOf10 k z = StageB.LocalMinL6.nuOf10 k z := by
  rcases k with _ | _ | _ | _ | _ | _ | _ <;> rfl

private lemma low_energy_to_ball {zStar : ℝ}
    (hzLo : (StageB.LocalMinL6Data.zStarLo : ℝ) ≤ zStar)
    (hzHi : zStar ≤ (StageB.LocalMinL6Data.zStarHi : ℝ))
    {x : Fin 10 → R3} (hx : x ∈ SphereConfig 10)
    (hE : coulombEnergy x ≤ StageB.LocalMinL6.E_gsd_hi) :
    ∃ (g : R3 ≃ₗᵢ[ℝ] R3) (σ : Equiv.Perm (Fin 10)),
      ∑ i : Fin 10, ‖g (x (σ i)) - StageB.LocalMinL6.gsdPt zStar i‖ ^ 2 ≤ (1 / 500 : ℝ) ^ 2 := by
  obtain ⟨hu, hinj⟩ := hx
  have hE_af : StageB.coulombEnergy10 x ≤ StageB.AntiForcingCert.E_gsd_hi := by
    rw [← coulombEnergy_eq_10, ← E_gsd_hi_eq_AF]; exact hE
  have hE_cap : StageB.coulombEnergy10 x ≤ StageB.CapCert.E_gsd_hi := by
    rw [← coulombEnergy_eq_10, ← E_gsd_hi_eq_Cap]; exact hE
  have hanti := StageB.AntiForcingCert.exists_near_antipodal x hu hinj hE_af
  have hzLo_cap : (StageB.CapCert.zStarLo : ℝ) ≤ zStar := by rw [← zStarLo_eq_Cap]; exact hzLo
  have hzHi_cap : zStar ≤ (StageB.CapCert.zStarHi : ℝ) := by rw [← zStarHi_eq_Cap]; exact hzHi
  have htube_cap := StageB.CapCert.cap_tube_forcing x hu hinj hE_cap zStar hzLo_cap hzHi_cap
  have htube : ∀ i j : Fin 10, i ≠ j →
      (@inner ℝ R3 _ (x i) (x j) ≤ -1 + 1 / 10000000) ∨
      ∃ k : ℕ, 1 ≤ k ∧ k < 7 ∧ |@inner ℝ R3 _ (x i) (x j) - StageB.LocalMinL6.nuOf10 k zStar| ≤ 1 / 20000 := by
    intro i j hij
    rcases htube_cap i j hij with h0 | ⟨k, hk1, hk7, hk⟩
    · exact Or.inl h0
    · rw [nuOf10_eq_Cap] at hk; exact Or.inr ⟨k, hk1, hk7, hk⟩
  obtain ⟨σ, hpat⟩ := StageB.RigidityL45.l4_combinatorial_rigidity x hu hzLo hzHi htube hanti
  obtain ⟨g, hball⟩ := StageB.RigidityL45.l5_gram_schmidt_alignment (fun i => x (σ i))
    (fun i => hu (σ i)) hzLo hzHi hpat
  exact ⟨g, σ, hball⟩

/-- **Main target (Thomson, N = 10).** Some D4d gyroelongated square bipyramid (numerically
`z ≈ 0.422687424`, energy `≈ 32.716949460`) is a global minimiser among 10-point configurations. -/
theorem thomson_ten :
    ∃ z ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x ∈ SphereConfig 10, coulombEnergy (gyroSqDip z) ≤ coulombEnergy x := by
  obtain ⟨zStar, hzLo, hzHi, hcrit, hE_star⟩ := StageB.LocalMinL6.exists_z_star
  have hz0 : (0 : ℝ) < zStar :=
    lt_of_lt_of_le (by exact_mod_cast StageB.LocalMinL6Data.zStar_bounds.1) hzLo
  have hz1 : zStar < 1 :=
    lt_of_le_of_lt hzHi (by exact_mod_cast StageB.LocalMinL6Data.zStar_bounds.2.2)
  refine ⟨zStar, ⟨hz0, hz1⟩, fun x hx => ?_⟩
  by_cases hE : coulombEnergy x ≤ StageB.LocalMinL6.E_gsd_hi
  · obtain ⟨g, σ, hclose⟩ := low_energy_to_ball hzLo hzHi hx hE
    let y : Fin 10 → R3 := fun i => g (x (σ i))
    have hyu : ∀ i, ‖y i‖ = 1 := fun i => by simp [y, hx.1 (σ i)]
    have hyinj : Function.Injective y := g.injective.comp (hx.2.comp σ.injective)
    have hloc := (StageB.LocalMinL6.local_min_ball hzLo hzHi hcrit hyu hyinj hclose).1
    have hEy : coulombEnergy y = coulombEnergy x := by
      dsimp only [y]
      rw [coulombEnergy_isometry g (fun i => x (σ i)), coulombEnergy_perm x σ]
    rw [gyroSqDip_eq_gsdPt, coulombEnergy_eq_10, ← hEy, coulombEnergy_eq_10]
    exact hloc
  · have hgt : StageB.LocalMinL6.E_gsd_hi < coulombEnergy x := not_le.mp hE
    rw [gyroSqDip_eq_gsdPt, coulombEnergy_eq_10]
    linarith

/-- **Uniqueness (N = 10).** Any global minimiser is a gyroelongated square bipyramid up to an
orthogonal transformation of `ℝ³` and a relabelling of the points. -/
theorem thomson_ten_unique :
    ∀ x ∈ SphereConfig 10, (∀ y ∈ SphereConfig 10, coulombEnergy x ≤ coulombEnergy y) →
      ∃ (g : R3 ≃ₗᵢ[ℝ] R3) (σ : Equiv.Perm (Fin 10)) (z : ℝ) (hz : z ∈ Set.Ioo (0 : ℝ) 1),
        ∀ i, x i = g (gyroSqDip z (σ i)) := by
  intro x hx hmin
  obtain ⟨zStar, hzLo, hzHi, hcrit, hE_star⟩ := StageB.LocalMinL6.exists_z_star
  have hz0 : (0 : ℝ) < zStar :=
    lt_of_lt_of_le (by exact_mod_cast StageB.LocalMinL6Data.zStar_bounds.1) hzLo
  have hz1 : zStar < 1 :=
    lt_of_le_of_lt hzHi (by exact_mod_cast StageB.LocalMinL6Data.zStar_bounds.2.2)
  have hzIoo : zStar ∈ Set.Ioo (0 : ℝ) 1 := ⟨hz0, hz1⟩
  have hEx_le_star : coulombEnergy x ≤ coulombEnergy (gyroSqDip zStar) :=
    hmin (gyroSqDip zStar) (gyroSqDip_mem zStar hzIoo)
  have hEx_le_hi : coulombEnergy x ≤ StageB.LocalMinL6.E_gsd_hi := by
    rw [gyroSqDip_eq_gsdPt] at hEx_le_star
    simp_rw [coulombEnergy_eq_10] at hEx_le_star ⊢
    linarith
  obtain ⟨g₁, σ, hclose⟩ := low_energy_to_ball hzLo hzHi hx hEx_le_hi
  let y : Fin 10 → R3 := fun i => g₁ (x (σ i))
  have hyu : ∀ i, ‖y i‖ = 1 := fun i => by simp [y, hx.1 (σ i)]
  have hyinj : Function.Injective y := g₁.injective.comp (hx.2.comp σ.injective)
  obtain ⟨hloc_le, hloc_eq⟩ := StageB.LocalMinL6.local_min_ball hzLo hzHi hcrit hyu hyinj hclose
  have hEy : coulombEnergy y = coulombEnergy x := by
    dsimp only [y]
    rw [coulombEnergy_isometry g₁ (fun i => x (σ i)), coulombEnergy_perm x σ]
  have hEq : StageB.coulombEnergy10 y = StageB.coulombEnergy10 (StageB.LocalMinL6.gsdPt zStar) := by
    rw [gyroSqDip_eq_gsdPt] at hEx_le_star
    simp_rw [coulombEnergy_eq_10] at hEx_le_star hEy
    linarith
  obtain ⟨g₂, hg₂⟩ := hloc_eq hEq
  refine ⟨g₂.trans g₁.symm, σ.symm, zStar, hzIoo, fun i => ?_⟩
  have hi := hg₂ (σ.symm i)
  simp only [y, Equiv.apply_symm_apply] at hi
  rw [gyroSqDip_eq_gsdPt]
  have hstep : g₁.symm (g₁ (x i)) = g₁.symm (g₂ (StageB.LocalMinL6.gsdPt zStar (σ.symm i))) :=
    congrArg g₁.symm hi
  simpa [LinearIsometryEquiv.trans_apply] using hstep

/-- **Strengthened joint global optimality and `O(3) × S₁₀` uniqueness (Theorem 1.1).**
There exists a single stationary square half-height `zStar ∈ [zStarLo, zStarHi] ⊂ (0, 1)`
(width `10⁻¹⁸`, `critGap zStar = 0`) that globally minimises `coulombEnergy` on `SphereConfig 10`
and characterises all global minimisers up to linear isometry and point relabelling (`↔`). -/
theorem thomson_ten_main :
    ∃ zStar ∈ Set.Icc (StageB.LocalMinL6Data.zStarLo : ℝ) (StageB.LocalMinL6Data.zStarHi : ℝ),
      StageB.LocalMinL6.critGap zStar = 0 ∧
      (∀ x ∈ SphereConfig 10, coulombEnergy (gyroSqDip zStar) ≤ coulombEnergy x) ∧
      (∀ x ∈ SphereConfig 10,
        coulombEnergy x = coulombEnergy (gyroSqDip zStar) ↔
          ∃ (g : R3 ≃ₗᵢ[ℝ] R3) (σ : Equiv.Perm (Fin 10)),
            ∀ i, x i = g (gyroSqDip zStar (σ i))) := by
  obtain ⟨zStar, hzLo, hzHi, hcrit, hE_star⟩ := StageB.LocalMinL6.exists_z_star
  refine ⟨zStar, ⟨hzLo, hzHi⟩, hcrit, ?_, ?_⟩
  · intro x hx
    by_cases hE : coulombEnergy x ≤ StageB.LocalMinL6.E_gsd_hi
    · obtain ⟨g, σ, hclose⟩ := low_energy_to_ball hzLo hzHi hx hE
      let y : Fin 10 → R3 := fun i => g (x (σ i))
      have hyu : ∀ i, ‖y i‖ = 1 := fun i => by simp [y, hx.1 (σ i)]
      have hyinj : Function.Injective y := g.injective.comp (hx.2.comp σ.injective)
      have hloc := (StageB.LocalMinL6.local_min_ball hzLo hzHi hcrit hyu hyinj hclose).1
      have hEy : coulombEnergy y = coulombEnergy x := by
        dsimp only [y]
        rw [coulombEnergy_isometry g (fun i => x (σ i)), coulombEnergy_perm x σ]
      rw [gyroSqDip_eq_gsdPt, coulombEnergy_eq_10, ← hEy, coulombEnergy_eq_10]
      exact hloc
    · have hgt : StageB.LocalMinL6.E_gsd_hi < coulombEnergy x := not_le.mp hE
      rw [gyroSqDip_eq_gsdPt, coulombEnergy_eq_10]
      linarith
  · intro x hx
    constructor
    · intro hEq
      have hEx_le_hi : coulombEnergy x ≤ StageB.LocalMinL6.E_gsd_hi := by
        rw [hEq, gyroSqDip_eq_gsdPt, coulombEnergy_eq_10]
        exact hE_star
      obtain ⟨g₁, σ, hclose⟩ := low_energy_to_ball hzLo hzHi hx hEx_le_hi
      let y : Fin 10 → R3 := fun i => g₁ (x (σ i))
      have hyu : ∀ i, ‖y i‖ = 1 := fun i => by simp [y, hx.1 (σ i)]
      have hyinj : Function.Injective y := g₁.injective.comp (hx.2.comp σ.injective)
      obtain ⟨_, hloc_eq⟩ := StageB.LocalMinL6.local_min_ball hzLo hzHi hcrit hyu hyinj hclose
      have hEy : coulombEnergy y = coulombEnergy x := by
        dsimp only [y]
        rw [coulombEnergy_isometry g₁ (fun i => x (σ i)), coulombEnergy_perm x σ]
      have hEq' : StageB.coulombEnergy10 y = StageB.coulombEnergy10 (StageB.LocalMinL6.gsdPt zStar) := by
        rw [← coulombEnergy_eq_10, ← coulombEnergy_eq_10, hEy, hEq, gyroSqDip_eq_gsdPt]
      obtain ⟨g₂, hg₂⟩ := hloc_eq hEq'
      refine ⟨g₂.trans g₁.symm, σ.symm, fun i => ?_⟩
      have hi := hg₂ (σ.symm i)
      simp only [y, Equiv.apply_symm_apply] at hi
      rw [gyroSqDip_eq_gsdPt]
      have hstep : g₁.symm (g₁ (x i)) = g₁.symm (g₂ (StageB.LocalMinL6.gsdPt zStar (σ.symm i))) :=
        congrArg g₁.symm hi
      simpa [LinearIsometryEquiv.trans_apply] using hstep
    · rintro ⟨g, σ, hfg⟩
      have hx_eq : x = fun i => g (gyroSqDip zStar (σ i)) := funext hfg
      rw [hx_eq, coulombEnergy_isometry g (fun i => gyroSqDip zStar (σ i)),
        coulombEnergy_perm (gyroSqDip zStar) σ]

end ThomsonN10
