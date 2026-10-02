import Mathlib

/-!
# Thomson problem for N = 10: the fixed challenge statements

Minimise the Coulomb energy `E(x) = ∑_{i<j} 1 / ‖x i - x j‖` over configurations of `N` pairwise
distinct points on the unit sphere `S² ⊂ ℝ³`.

For `N = 10` the (numerically known) minimiser is the D4d gyroelongated square bipyramid: two
squares of radius `√(1 - z²)` at heights `±z`, rotated by `π/4` against each other, plus a pole at
each of `(0, 0, ±1)`; numerically `z ≈ 0.422687424`, `E ≈ 32.716949460`
(reproduced by `numerics/optimize.py` and `numerics/family.py`).

**Provenance.** The definitions `R3`, `SphereConfig`, `coulombEnergy`, `cyl` and the auxiliary
lemmas `norm_sq_cyl_sub`, `norm_sq_cyl`, `int_eq_zero_of_cos_eq_one`, `cos_sub_eq_one_of_cyl_eq`
are taken verbatim (up to the namespace) from
`references/thomson-n7-lean/formal/lean/ComparatorChallenges/ThomsonN7.lean`, where they were
fully proved (no `sorry`) as part of the N = 7 package. `gyroSqDip` and its admissibility lemmas
follow the pattern of `pentBipyramid` / `triCapPrism` in that file, with modulus `4` replacing
`5` / `3`. The four challenge statements at the end are new for this repository and are all
left as `sorry`: they are the fixed target of the project. `scripts/check.sh` builds this file
and counts exactly four `declaration uses sorry` warnings here.

This file is the trusted statement file: once `ThomsonN10/Solution.lean` proves the four
theorems, `scripts/compare_statements.py` (and, later, the Lean Comparator) checks that the
solution's statements match these byte for byte in fully elaborated form.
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


/-! ## Challenge statements (to be proved) -/

/-- **Milestone M0 (weak lower bound, N = 10).** Every configuration of 10 distinct points on the
unit sphere has Coulomb energy at least `45 / 2 = 22.5`: there are `(10 choose 2) = 45` pairs and
each pair is at distance at most `2`. This is the trivial baseline that any real lower bound must
beat. -/
theorem thomson_ten_M0 :
    ∀ x ∈ SphereConfig 10, (45 / 2 : ℝ) ≤ coulombEnergy x := by
  sorry

/-- **Milestone M1 (first nontrivial lower bound, N = 10).** Every configuration of 10 distinct
points on the unit sphere has Coulomb energy at least `517 / 16 = 32.3125`. This is the stage-one
target of `notes/strategy.md` (a two-point / averaging style bound, before the three-point
semidefinite machinery); it is still `32.3125 < 32.716949460…` below the conjectured optimum. -/
theorem thomson_ten_M1 :
    ∀ x ∈ SphereConfig 10, (517 / 16 : ℝ) ≤ coulombEnergy x := by
  sorry

/-- **Main target (Thomson, N = 10).** Some D4d gyroelongated square bipyramid (numerically
`z ≈ 0.422687424`, energy `≈ 32.716949460`) is a global minimiser among 10-point configurations. -/
theorem thomson_ten :
    ∃ z ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x ∈ SphereConfig 10, coulombEnergy (gyroSqDip z) ≤ coulombEnergy x := by
  sorry

/-- **Uniqueness (N = 10).** Any global minimiser is a gyroelongated square bipyramid up to an
orthogonal transformation of `ℝ³` and a relabelling of the points. -/
theorem thomson_ten_unique :
    ∀ x ∈ SphereConfig 10, (∀ y ∈ SphereConfig 10, coulombEnergy x ≤ coulombEnergy y) →
      ∃ (g : R3 ≃ₗᵢ[ℝ] R3) (σ : Equiv.Perm (Fin 10)) (z : ℝ) (hz : z ∈ Set.Ioo (0 : ℝ) 1),
        ∀ i, x i = g (gyroSqDip z (σ i)) := by
  sorry

end ThomsonN10
