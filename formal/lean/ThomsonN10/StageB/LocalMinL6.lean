import ThomsonN10.StageB.LocalMinL6Data
import ThomsonN10.StageB.ThreePoint

/-!
# Thomson N = 10 Stage B — Module 6: Strict Local Minimality & Uniqueness (`L6`)

Proves:
1. `exists_z_star`: existence of the exact critical parameter `z* ∈ [zStarLo, zStarHi] ⊂ (0, 1)`
   with `critGap z* = 0` and `coulombEnergy10 (gsdPt z*) ≤ E_gsd_hi`.
2. `gsd_critical`: exact `D₄d` force-balance criticality at `z*`.
3. `breg_ge_quad`: Bregman quadratic lower bound via elementary derivatives of `φ(t) = (2 - 2t)^(-1/2)`.
4. `exists_gauge`: Procrustes gauge lemma (`∑ᵢ Pᵢ ⊗ g(yᵢ)` symmetric without increasing `ℓ²` distance).
5. `hessian_lower_bound`: strict coercivity of the `30 × 30` penalized Bregman-Young Hessian certified by
   `LocalMinL6Data.H_iv_ok` and `LocalMinL6Data.H_chol_ok`.
6. `local_min_ball`: every injective unit-sphere configuration `y` with `∑ᵢ ‖y i - gsdPt z* i‖² ≤ (1/500)²`
   satisfies `coulombEnergy10 (gsdPt z*) ≤ coulombEnergy10 y`, with equality iff `y` is an `O(3)`-image of `gsdPt z*`.
-/

set_option maxHeartbeats 12000000

namespace ThomsonN10.StageB.LocalMinL6

open Finset ThomsonN10.StageB ThomsonN10.StageB.LocalMinL6Data
open scoped RealInnerProductSpace

/-! ## Section 1: `gsdPt`, Cylindrical Equivalence, `nuOf10`, and `phiVal` -/

/-- Canonical rational upper bound `E_gsd_hi = 32.7169494601475882`. -/
noncomputable def E_gsd_hi : ℝ := (E_gsd_hi_q : ℝ)

/-- Exact Cartesian coordinates of the `D₄d` gyroelongated square bipyramid `gyroSqDip z`. -/
noncomputable def gsdPt (z : ℝ) : Fin 10 → R3 := fun i =>
  let r := Real.sqrt (1 - z ^ 2)
  let s := r * Real.sqrt 2 / 2
  match i.val with
  | 0 => !₂[ s,  s,  z]
  | 1 => !₂[-s,  s,  z]
  | 2 => !₂[-s, -s,  z]
  | 3 => !₂[ s, -s,  z]
  | 4 => !₂[ r,  0, -z]
  | 5 => !₂[ 0,  r, -z]
  | 6 => !₂[-r,  0, -z]
  | 7 => !₂[ 0, -r, -z]
  | 8 => !₂[ 0,  0,  1]
  | _ => !₂[ 0,  0, -1]

/-- The 7 exact inner-product level curves of `gyroSqDip z` in sorted order (`k = 0..6`). -/
noncomputable def nuOf10 (k : ℕ) (z : ℝ) : ℝ :=
  match k with
  | 0 => -1
  | 1 => -((1 - z ^ 2) * Real.sqrt 2 / 2 + z ^ 2)
  | 2 => 2 * z ^ 2 - 1
  | 3 => -z
  | 4 => z ^ 2
  | 5 => (1 - z ^ 2) * Real.sqrt 2 / 2 - z ^ 2
  | _ => z

lemma nodeOf10_symm_fin : ∀ i j : Fin 10, nodeOf10 i.val j.val = nodeOf10 j.val i.val := by
  decide

lemma nodeOf10_lt7 : ∀ i j : Fin 10, i ≠ j → nodeOf10 i.val j.val < 7 := by
  decide

private lemma fin10_val_simp :
    (0 : Fin 10).val = 0 ∧ (1 : Fin 10).val = 1 ∧ (2 : Fin 10).val = 2 ∧
    (3 : Fin 10).val = 3 ∧ (4 : Fin 10).val = 4 ∧ (5 : Fin 10).val = 5 ∧
    (6 : Fin 10).val = 6 ∧ (7 : Fin 10).val = 7 ∧ (8 : Fin 10).val = 8 ∧
    (9 : Fin 10).val = 9 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma fin3_val_simp :
    (0 : Fin 3).val = 0 ∧ (1 : Fin 3).val = 1 ∧ (2 : Fin 3).val = 2 := ⟨rfl, rfl, rfl⟩

private lemma sum_univ_ten {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  abel

lemma gsdPt_norm (z : ℝ) (hz : z ^ 2 ≤ 1) (i : Fin 10) : ‖gsdPt z i‖ = 1 := by
  have hr2 : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by linarith)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : ‖gsdPt z i‖ ^ 2 = 1 := by
    rw [norm_sq_R3_expand]
    fin_cases i <;> simp [gsdPt] <;> ring_nf <;> simp only [hr2, hs2] <;> ring
  nlinarith [norm_nonneg (gsdPt z i)]

lemma gsdPt_inner (z : ℝ) (hz : z ^ 2 ≤ 1) (i j : Fin 10) (hij : i ≠ j) :
    ⟪gsdPt z i, gsdPt z j⟫ = nuOf10 (nodeOf10 i.val j.val) z := by
  have hr2 : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by linarith)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [inner_R3_expand]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (simp [gsdPt, nuOf10, nodeOf10]; try (first | ring1 | ((try ring_nf); simp only [hr2, hs2]; ring1)))

/-- Exact trig values bridging cylindrical `gyroSqDip` coordinates to `gsdPt`. -/
lemma cyl_gyroSqDip_eq_gsdPt (z : ℝ) (i : Fin 10) :
    (if (i : ℕ) < 4 then
        !₂[Real.sqrt (1 - z ^ 2) * Real.cos (Real.pi / 4 + 2 * Real.pi * (i : ℕ) / 4),
           Real.sqrt (1 - z ^ 2) * Real.sin (Real.pi / 4 + 2 * Real.pi * (i : ℕ) / 4), z]
     else if (i : ℕ) < 8 then
        !₂[Real.sqrt (1 - z ^ 2) * Real.cos (2 * Real.pi * ((i : ℕ) - 4) / 4),
           Real.sqrt (1 - z ^ 2) * Real.sin (2 * Real.pi * ((i : ℕ) - 4) / 4), -z]
     else if (i : ℕ) = 8 then !₂[(0 : ℝ) * Real.cos 0, (0 : ℝ) * Real.sin 0, 1]
     else !₂[(0 : ℝ) * Real.cos 0, (0 : ℝ) * Real.sin 0, -1] : R3) =
    gsdPt z i := by
  have hc34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hs34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hc54 : Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_four]
  have hs54 : Real.sin (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_four]
  have hc74 : Real.cos (7 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_four]
  have hs74 : Real.sin (7 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_four]
  have hc32 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two]; ring
  have hs32 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  fin_cases i
  · rw [show Real.pi / 4 + 2 * Real.pi * ((0 : ℕ) : ℝ) / 4 = Real.pi / 4 by push_cast; ring,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    ext a; fin_cases a <;> simp [gsdPt] <;> ring
  · rw [show Real.pi / 4 + 2 * Real.pi * ((1 : ℕ) : ℝ) / 4 = 3 * Real.pi / 4 by push_cast; ring, hc34, hs34]
    ext a; fin_cases a <;> simp [gsdPt] <;> ring
  · rw [show Real.pi / 4 + 2 * Real.pi * ((2 : ℕ) : ℝ) / 4 = 5 * Real.pi / 4 by push_cast; ring, hc54, hs54]
    ext a; fin_cases a <;> simp [gsdPt] <;> ring
  · rw [show Real.pi / 4 + 2 * Real.pi * ((3 : ℕ) : ℝ) / 4 = 7 * Real.pi / 4 by push_cast; ring, hc74, hs74]
    ext a; fin_cases a <;> simp [gsdPt] <;> ring
  · rw [show 2 * Real.pi * (((4 : ℕ) : ℝ) - 4) / 4 = 0 by push_cast; ring, Real.cos_zero, Real.sin_zero]
    ext a; fin_cases a <;> simp [gsdPt]
  · rw [show 2 * Real.pi * (((5 : ℕ) : ℝ) - 4) / 4 = Real.pi / 2 by push_cast; ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    ext a; fin_cases a <;> simp [gsdPt]
  · rw [show 2 * Real.pi * (((6 : ℕ) : ℝ) - 4) / 4 = Real.pi by push_cast; ring, Real.cos_pi, Real.sin_pi]
    ext a; fin_cases a <;> simp [gsdPt]
  · rw [show 2 * Real.pi * (((7 : ℕ) : ℝ) - 4) / 4 = 3 * Real.pi / 2 by push_cast; ring, hc32, hs32]
    ext a; fin_cases a <;> simp [gsdPt]
  · ext a; fin_cases a <;> simp [gsdPt]
  · ext a; fin_cases a <;> simp [gsdPt]

/-- Closed-form values of `phi (nuOf10 k z)` for `k = 0..6` and `z ∈ (0, 1)`. -/
noncomputable def phiVal (z : ℝ) : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => 1 / Real.sqrt (2 + 2 * z ^ 2 + (1 - z ^ 2) * Real.sqrt 2)
  | 2 => 1 / (2 * Real.sqrt (1 - z ^ 2))
  | 3 => 1 / Real.sqrt (2 + 2 * z)
  | 4 => 1 / (Real.sqrt 2 * Real.sqrt (1 - z ^ 2))
  | 5 => 1 / Real.sqrt (2 + 2 * z ^ 2 - (1 - z ^ 2) * Real.sqrt 2)
  | _ => 1 / Real.sqrt (2 - 2 * z)

lemma phi_nuOf10_eq_phiVal (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : ℕ) (hk : k < 7) :
    phi (nuOf10 k z) = phiVal z k := by
  have h1mz : 0 ≤ 1 - z ^ 2 := by nlinarith
  interval_cases k
  · simp only [phi, nuOf10, phiVal, one_div]; congr 1
    rw [show (2 : ℝ) - 2 * (-1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · simp only [phi, nuOf10, phiVal, one_div]; congr 1; congr 1; ring
  · simp only [phi, nuOf10, phiVal, one_div]; congr 1
    rw [show 2 - 2 * (2 * z ^ 2 - 1) = 4 * (1 - z ^ 2) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  · simp only [phi, nuOf10, phiVal, one_div]; congr 1; congr 1; ring
  · simp only [phi, nuOf10, phiVal, one_div]; congr 1
    rw [show 2 - 2 * z ^ 2 = 2 * (1 - z ^ 2) by ring, Real.sqrt_mul (by norm_num)]
  · simp only [phi, nuOf10, phiVal, one_div]; congr 1; congr 1; ring
  · simp only [phi, nuOf10, phiVal, one_div]

lemma coulombEnergy10_gsdPt (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    coulombEnergy10 (gsdPt z) =
      1 / 2 + 2 / Real.sqrt (1 - z ^ 2) + 4 * Real.sqrt 2 / Real.sqrt (1 - z ^ 2)
      + 8 / Real.sqrt (2 + 2 * z ^ 2 + (1 - z ^ 2) * Real.sqrt 2)
      + 8 / Real.sqrt (2 + 2 * z ^ 2 - (1 - z ^ 2) * Real.sqrt 2)
      + 8 / Real.sqrt (2 + 2 * z)
      + 8 / Real.sqrt (2 - 2 * z) := by
  have hzsq : z ^ 2 ≤ 1 := by nlinarith
  have hnorm : ∀ i, ‖gsdPt z i‖ = 1 := gsdPt_norm z hzsq
  have hpair : ∀ i j : Fin 10, i ≠ j → ‖gsdPt z i - gsdPt z j‖⁻¹ = phiVal z (nodeOf10 i.val j.val) := by
    intro i j hij
    rw [inv_norm_eq_phi (hnorm i) (hnorm j), gsdPt_inner z hzsq i j hij]
    exact phi_nuOf10_eq_phiVal z hz0 hz1 (nodeOf10 i.val j.val) (nodeOf10_lt7 i j hij)
  have hsum : coulombEnergy10 (gsdPt z) =
      ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, phiVal z (nodeOf10 i.val j.val) := by
    unfold coulombEnergy10
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      hpair i j (ne_of_lt (Finset.mem_Ioi.mp hj))
  rw [hsum]
  have hcount : ∀ f : ℕ → ℝ,
      ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, f (nodeOf10 i.val j.val) =
        f 0 + 8 * f 1 + 4 * f 2 + 8 * f 3 + 8 * f 4 + 8 * f 5 + 8 * f 6 := by
    intro f
    have hI : ∀ i : Fin 10, ∑ j ∈ Finset.Ioi i, f (nodeOf10 i.val j.val) =
        ∑ j : Fin 10, if i < j then f (nodeOf10 i.val j.val) else 0 := fun i => by
      rw [← Finset.sum_filter]; congr 1; ext j; simp
    simp_rw [hI]
    simp only [sum_univ_ten]
    simp [nodeOf10]
    ring
  rw [hcount (phiVal z)]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hrho_ne : Real.sqrt (1 - z ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by nlinarith))
  simp only [phiVal]
  have h4 : 8 * (1 / (Real.sqrt 2 * Real.sqrt (1 - z ^ 2))) = 4 * Real.sqrt 2 / Real.sqrt (1 - z ^ 2) := by
    field_simp; nlinarith [hs2]
  rw [h4]
  ring

/-! ## Section 2: Criticality Function `critGap` & Existence of `z*` -/

/-- Exact stationarity gap `(1/8) dE/dz` for the `D₄d` gyroelongated square bipyramid family. -/
noncomputable def critGap (z : ℝ) : ℝ :=
  2 * z / (Real.sqrt 2 * Real.sqrt (1 - z ^ 2)) ^ 3
    + 2 * z / (2 * Real.sqrt (1 - z ^ 2)) ^ 3
    - (2 + Real.sqrt 2) * z / Real.sqrt (2 + 2 * z ^ 2 - (1 - z ^ 2) * Real.sqrt 2) ^ 3
    - (2 - Real.sqrt 2) * z / Real.sqrt (2 + 2 * z ^ 2 + (1 - z ^ 2) * Real.sqrt 2) ^ 3
    + 1 / Real.sqrt (2 - 2 * z) ^ 3
    - 1 / Real.sqrt (2 + 2 * z) ^ 3

lemma sqrt_lo_le {a : ℝ} {q : ℚ} (hq0 : (0 : ℚ) < q) (hsq : (q : ℝ) ^ 2 ≤ a) :
    (q : ℝ) ≤ Real.sqrt a := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have ha : 0 ≤ a := le_trans (sq_nonneg _) hsq
  nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a]

lemma sqrt_le_hi {a : ℝ} {q : ℚ} (hq0 : (0 : ℚ) < q) (hsq : a ≤ (q : ℝ) ^ 2) :
    Real.sqrt a ≤ (q : ℝ) := by
  have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0.le
  exact Real.sqrt_le_iff.mpr ⟨hqR, hsq⟩

private lemma inv_pow3_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : 1 / b ^ 3 ≤ 1 / a ^ 3 :=
  one_div_le_one_div_of_le (pow_pos ha 3) (pow_le_pow_left₀ ha.le hab 3)

private lemma critGap_zStarLo_neg : critGap (zStarLo : ℝ) < 0 := by
  obtain ⟨hs2l, hs2h, hs2p, hs2lt2, hrl, hrlp, ha1h, ha1p, ha3h, ha3p, ha5h, ha5p, ha6l, ha6p⟩ := critLo_sq_ok
  have hz0 : (0 : ℝ) < (zStarLo : ℝ) := by norm_num [zStarLo]
  have h1mz : (0 : ℝ) ≤ 1 - (zStarLo : ℝ) ^ 2 := by norm_num [zStarLo]
  have hs2_lo : (cLo_s2l : ℝ) ≤ Real.sqrt 2 := sqrt_lo_le hs2p (by exact_mod_cast hs2l)
  have hs2_hi : Real.sqrt 2 ≤ (cLo_s2h : ℝ) := sqrt_le_hi (by norm_num [cLo_s2h]) (by exact_mod_cast hs2h)
  have hr_lo : (cLo_rl : ℝ) ≤ Real.sqrt (1 - (zStarLo : ℝ) ^ 2) := sqrt_lo_le hrlp (by exact_mod_cast hrl)
  have ha1 : Real.sqrt (2 + 2 * (zStarLo : ℝ) ^ 2 + (1 - (zStarLo : ℝ) ^ 2) * Real.sqrt 2) ≤ (cLo_a1h : ℝ) := by
    have hq : 2 + 2 * (zStarLo : ℝ) ^ 2 + (1 - (zStarLo : ℝ) ^ 2) * (cLo_s2h : ℝ) ≤ (cLo_a1h : ℝ) ^ 2 := by
      exact_mod_cast ha1h
    exact sqrt_le_hi ha1p (by nlinarith)
  have ha3 : Real.sqrt (2 + 2 * (zStarLo : ℝ)) ≤ (cLo_a3h : ℝ) := sqrt_le_hi ha3p (by exact_mod_cast ha3h)
  have ha5 : Real.sqrt (2 + 2 * (zStarLo : ℝ) ^ 2 - (1 - (zStarLo : ℝ) ^ 2) * Real.sqrt 2) ≤ (cLo_a5h : ℝ) := by
    have hq : 2 + 2 * (zStarLo : ℝ) ^ 2 - (1 - (zStarLo : ℝ) ^ 2) * (cLo_s2l : ℝ) ≤ (cLo_a5h : ℝ) ^ 2 := by
      exact_mod_cast ha5h
    exact sqrt_le_hi ha5p (by nlinarith)
  have ha6 : (cLo_a6l : ℝ) ≤ Real.sqrt (2 - 2 * (zStarLo : ℝ)) := sqrt_lo_le ha6p (by exact_mod_cast ha6l)
  have ha5_pos : 0 < Real.sqrt (2 + 2 * (zStarLo : ℝ) ^ 2 - (1 - (zStarLo : ℝ) ^ 2) * Real.sqrt 2) := by
    have : (cLo_s2h : ℝ) < 2 := by exact_mod_cast hs2lt2
    exact Real.sqrt_pos.mpr (by nlinarith)
  have ha1_pos : 0 < Real.sqrt (2 + 2 * (zStarLo : ℝ) ^ 2 + (1 - (zStarLo : ℝ) ^ 2) * Real.sqrt 2) :=
    Real.sqrt_pos.mpr (by nlinarith [Real.sqrt_nonneg 2])
  have t1 : 2 * (zStarLo : ℝ) / (Real.sqrt 2 * Real.sqrt (1 - (zStarLo : ℝ) ^ 2)) ^ 3 ≤
      2 * (zStarLo : ℝ) / ((cLo_s2l : ℝ) * (cLo_rl : ℝ)) ^ 3 := by
    have hp : (0 : ℝ) < ((cLo_s2l : ℝ) * (cLo_rl : ℝ)) ^ 3 := by
      have : (0 : ℝ) < (cLo_s2l : ℝ) := by exact_mod_cast hs2p
      have : (0 : ℝ) < (cLo_rl : ℝ) := by exact_mod_cast hrlp
      positivity
    refine div_le_div_of_nonneg_left (by positivity) hp ?_
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul hs2_lo hr_lo (by exact_mod_cast hrlp.le) (Real.sqrt_nonneg _)) 3
  have t2 : 2 * (zStarLo : ℝ) / (2 * Real.sqrt (1 - (zStarLo : ℝ) ^ 2)) ^ 3 ≤
      2 * (zStarLo : ℝ) / (2 * (cLo_rl : ℝ)) ^ 3 := by
    have hp : (0 : ℝ) < (2 * (cLo_rl : ℝ)) ^ 3 := by
      have : (0 : ℝ) < (cLo_rl : ℝ) := by exact_mod_cast hrlp
      positivity
    refine div_le_div_of_nonneg_left (by positivity) hp ?_
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have t3 : (2 + (cLo_s2l : ℝ)) * (zStarLo : ℝ) / (cLo_a5h : ℝ) ^ 3 ≤
      (2 + Real.sqrt 2) * (zStarLo : ℝ) / Real.sqrt (2 + 2 * (zStarLo : ℝ) ^ 2 - (1 - (zStarLo : ℝ) ^ 2) * Real.sqrt 2) ^ 3 := by
    have hinv : ((cLo_a5h : ℝ) ^ 3)⁻¹ ≤ (Real.sqrt (2 + 2 * (zStarLo : ℝ) ^ 2 - (1 - (zStarLo : ℝ) ^ 2) * Real.sqrt 2) ^ 3)⁻¹ := by
      simpa only [one_div] using inv_pow3_anti ha5_pos ha5
    have hnum : (2 + (cLo_s2l : ℝ)) * (zStarLo : ℝ) ≤ (2 + Real.sqrt 2) * (zStarLo : ℝ) := by nlinarith
    have ha5pR : (0 : ℝ) < (cLo_a5h : ℝ) := by exact_mod_cast ha5p
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul hnum hinv (by positivity) (by positivity)
  have t4 : (2 - (cLo_s2h : ℝ)) * (zStarLo : ℝ) / (cLo_a1h : ℝ) ^ 3 ≤
      (2 - Real.sqrt 2) * (zStarLo : ℝ) / Real.sqrt (2 + 2 * (zStarLo : ℝ) ^ 2 + (1 - (zStarLo : ℝ) ^ 2) * Real.sqrt 2) ^ 3 := by
    have hinv : ((cLo_a1h : ℝ) ^ 3)⁻¹ ≤ (Real.sqrt (2 + 2 * (zStarLo : ℝ) ^ 2 + (1 - (zStarLo : ℝ) ^ 2) * Real.sqrt 2) ^ 3)⁻¹ := by
      simpa only [one_div] using inv_pow3_anti ha1_pos ha1
    have hnum : (2 - (cLo_s2h : ℝ)) * (zStarLo : ℝ) ≤ (2 - Real.sqrt 2) * (zStarLo : ℝ) := by nlinarith
    have h0 : 0 ≤ (2 - (cLo_s2h : ℝ)) * (zStarLo : ℝ) := by
      have : (cLo_s2h : ℝ) < 2 := by exact_mod_cast hs2lt2
      nlinarith
    have ha1pR : (0 : ℝ) < (cLo_a1h : ℝ) := by exact_mod_cast ha1p
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul hnum hinv (by positivity) (by linarith)
  have t5 : 1 / Real.sqrt (2 - 2 * (zStarLo : ℝ)) ^ 3 ≤ 1 / (cLo_a6l : ℝ) ^ 3 :=
    inv_pow3_anti (by exact_mod_cast ha6p) ha6
  have t6 : 1 / (cLo_a3h : ℝ) ^ 3 ≤ 1 / Real.sqrt (2 + 2 * (zStarLo : ℝ)) ^ 3 :=
    inv_pow3_anti (Real.sqrt_pos.mpr (by linarith)) ha3
  have hneg : 2 * (zStarLo : ℝ) / ((cLo_s2l : ℝ) * (cLo_rl : ℝ)) ^ 3
      + 2 * (zStarLo : ℝ) / (2 * (cLo_rl : ℝ)) ^ 3
      - (2 + (cLo_s2l : ℝ)) * (zStarLo : ℝ) / (cLo_a5h : ℝ) ^ 3
      - (2 - (cLo_s2h : ℝ)) * (zStarLo : ℝ) / (cLo_a1h : ℝ) ^ 3
      + 1 / (cLo_a6l : ℝ) ^ 3 - 1 / (cLo_a3h : ℝ) ^ 3 < 0 := by
    exact_mod_cast critLo_neg_ok
  unfold critGap
  linarith

private lemma critGap_zStarHi_pos : 0 < critGap (zStarHi : ℝ) := by
  obtain ⟨hs2l, hs2h, hs2p, hs2lt2, hrh, hrhp, ha1l, ha1p, ha3l, ha3p, ha5l, ha5p, ha6h, ha6p⟩ := critHi_sq_ok
  have hz0 : (0 : ℝ) < (zStarHi : ℝ) := by norm_num [zStarHi]
  have h1mz : (0 : ℝ) < 1 - (zStarHi : ℝ) ^ 2 := by norm_num [zStarHi]
  have hs2_lo : (cHi_s2l : ℝ) ≤ Real.sqrt 2 := sqrt_lo_le hs2p (by exact_mod_cast hs2l)
  have hs2_hi : Real.sqrt 2 ≤ (cHi_s2h : ℝ) := sqrt_le_hi (by norm_num [cHi_s2h]) (by exact_mod_cast hs2h)
  have hr_hi : Real.sqrt (1 - (zStarHi : ℝ) ^ 2) ≤ (cHi_rh : ℝ) := sqrt_le_hi hrhp (by exact_mod_cast hrh)
  have hr_pos : 0 < Real.sqrt (1 - (zStarHi : ℝ) ^ 2) := Real.sqrt_pos.mpr h1mz
  have ha1 : (cHi_a1l : ℝ) ≤ Real.sqrt (2 + 2 * (zStarHi : ℝ) ^ 2 + (1 - (zStarHi : ℝ) ^ 2) * Real.sqrt 2) := by
    have hq : (cHi_a1l : ℝ) ^ 2 ≤ 2 + 2 * (zStarHi : ℝ) ^ 2 + (1 - (zStarHi : ℝ) ^ 2) * (cHi_s2l : ℝ) := by
      exact_mod_cast ha1l
    exact sqrt_lo_le ha1p (by nlinarith)
  have ha3 : (cHi_a3l : ℝ) ≤ Real.sqrt (2 + 2 * (zStarHi : ℝ)) := sqrt_lo_le ha3p (by exact_mod_cast ha3l)
  have ha5 : (cHi_a5l : ℝ) ≤ Real.sqrt (2 + 2 * (zStarHi : ℝ) ^ 2 - (1 - (zStarHi : ℝ) ^ 2) * Real.sqrt 2) := by
    have hq : (cHi_a5l : ℝ) ^ 2 ≤ 2 + 2 * (zStarHi : ℝ) ^ 2 - (1 - (zStarHi : ℝ) ^ 2) * (cHi_s2h : ℝ) := by
      exact_mod_cast ha5l
    exact sqrt_lo_le ha5p (by nlinarith)
  have ha6 : Real.sqrt (2 - 2 * (zStarHi : ℝ)) ≤ (cHi_a6h : ℝ) := sqrt_le_hi ha6p (by exact_mod_cast ha6h)
  have t1 : 2 * (zStarHi : ℝ) / ((cHi_s2h : ℝ) * (cHi_rh : ℝ)) ^ 3 ≤
      2 * (zStarHi : ℝ) / (Real.sqrt 2 * Real.sqrt (1 - (zStarHi : ℝ) ^ 2)) ^ 3 := by
    have hp : (0 : ℝ) < (Real.sqrt 2 * Real.sqrt (1 - (zStarHi : ℝ) ^ 2)) ^ 3 := by positivity
    refine div_le_div_of_nonneg_left (by positivity) hp ?_
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul hs2_hi hr_hi hr_pos.le (by norm_num [cHi_s2h])) 3
  have t2 : 2 * (zStarHi : ℝ) / (2 * (cHi_rh : ℝ)) ^ 3 ≤
      2 * (zStarHi : ℝ) / (2 * Real.sqrt (1 - (zStarHi : ℝ) ^ 2)) ^ 3 := by
    have hp : (0 : ℝ) < (2 * Real.sqrt (1 - (zStarHi : ℝ) ^ 2)) ^ 3 := by positivity
    refine div_le_div_of_nonneg_left (by positivity) hp ?_
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have t3 : (2 + Real.sqrt 2) * (zStarHi : ℝ) / Real.sqrt (2 + 2 * (zStarHi : ℝ) ^ 2 - (1 - (zStarHi : ℝ) ^ 2) * Real.sqrt 2) ^ 3 ≤
      (2 + (cHi_s2h : ℝ)) * (zStarHi : ℝ) / (cHi_a5l : ℝ) ^ 3 := by
    have hinv : (Real.sqrt (2 + 2 * (zStarHi : ℝ) ^ 2 - (1 - (zStarHi : ℝ) ^ 2) * Real.sqrt 2) ^ 3)⁻¹ ≤ ((cHi_a5l : ℝ) ^ 3)⁻¹ := by
      simpa only [one_div] using inv_pow3_anti (by exact_mod_cast ha5p) ha5
    have hnum : (2 + Real.sqrt 2) * (zStarHi : ℝ) ≤ (2 + (cHi_s2h : ℝ)) * (zStarHi : ℝ) := by nlinarith
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul hnum hinv (by positivity) (by norm_num [cHi_s2h, zStarHi])
  have t4 : (2 - Real.sqrt 2) * (zStarHi : ℝ) / Real.sqrt (2 + 2 * (zStarHi : ℝ) ^ 2 + (1 - (zStarHi : ℝ) ^ 2) * Real.sqrt 2) ^ 3 ≤
      (2 - (cHi_s2l : ℝ)) * (zStarHi : ℝ) / (cHi_a1l : ℝ) ^ 3 := by
    have hinv : (Real.sqrt (2 + 2 * (zStarHi : ℝ) ^ 2 + (1 - (zStarHi : ℝ) ^ 2) * Real.sqrt 2) ^ 3)⁻¹ ≤ ((cHi_a1l : ℝ) ^ 3)⁻¹ := by
      simpa only [one_div] using inv_pow3_anti (by exact_mod_cast ha1p) ha1
    have hnum : (2 - Real.sqrt 2) * (zStarHi : ℝ) ≤ (2 - (cHi_s2l : ℝ)) * (zStarHi : ℝ) := by nlinarith
    have h0 : 0 ≤ (2 - (cHi_s2l : ℝ)) * (zStarHi : ℝ) := by
      have : (cHi_s2l : ℝ) < 2 := by norm_num [cHi_s2l]
      nlinarith
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul hnum hinv (by positivity) h0
  have t5 : 1 / (cHi_a6h : ℝ) ^ 3 ≤ 1 / Real.sqrt (2 - 2 * (zStarHi : ℝ)) ^ 3 :=
    inv_pow3_anti (Real.sqrt_pos.mpr (by norm_num [zStarHi])) ha6
  have t6 : 1 / Real.sqrt (2 + 2 * (zStarHi : ℝ)) ^ 3 ≤ 1 / (cHi_a3l : ℝ) ^ 3 :=
    inv_pow3_anti (by exact_mod_cast ha3p) ha3
  have hpos : 0 < 2 * (zStarHi : ℝ) / ((cHi_s2h : ℝ) * (cHi_rh : ℝ)) ^ 3
      + 2 * (zStarHi : ℝ) / (2 * (cHi_rh : ℝ)) ^ 3
      - (2 + (cHi_s2h : ℝ)) * (zStarHi : ℝ) / (cHi_a5l : ℝ) ^ 3
      - (2 - (cHi_s2l : ℝ)) * (zStarHi : ℝ) / (cHi_a1l : ℝ) ^ 3
      + 1 / (cHi_a6h : ℝ) ^ 3 - 1 / (cHi_a3l : ℝ) ^ 3 := by
    exact_mod_cast critHi_pos_ok
  unfold critGap
  linarith

private lemma continuousOn_critGap : ContinuousOn critGap (Set.Icc (zStarLo : ℝ) (zStarHi : ℝ)) := by
  have hz_pos : ∀ z ∈ Set.Icc (zStarLo : ℝ) (zStarHi : ℝ), (0 : ℝ) < z := fun z hz => by
    have : (0 : ℝ) < (zStarLo : ℝ) := by norm_num [zStarLo]
    linarith [hz.1]
  have hz_lt1 : ∀ z ∈ Set.Icc (zStarLo : ℝ) (zStarHi : ℝ), z < 1 := fun z hz => by
    have : (zStarHi : ℝ) < 1 := by norm_num [zStarHi]
    linarith [hz.2]
  have hs2_lt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hrho_pos : ∀ z ∈ Set.Icc (zStarLo : ℝ) (zStarHi : ℝ), (0 : ℝ) < Real.sqrt (1 - z ^ 2) := fun z hz =>
    Real.sqrt_pos.mpr (by nlinarith [hz_pos z hz, hz_lt1 z hz])
  have hcont_rho : ContinuousOn (fun z : ℝ => Real.sqrt (1 - z ^ 2)) (Set.Icc (zStarLo : ℝ) (zStarHi : ℝ)) :=
    (continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn
  have hcont_a5 : ContinuousOn (fun z : ℝ => Real.sqrt (2 + 2 * z ^ 2 - (1 - z ^ 2) * Real.sqrt 2))
      (Set.Icc (zStarLo : ℝ) (zStarHi : ℝ)) :=
    ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).sub
      ((continuous_const.sub (continuous_id.pow 2)).mul continuous_const)).sqrt.continuousOn
  have hcont_a1 : ContinuousOn (fun z : ℝ => Real.sqrt (2 + 2 * z ^ 2 + (1 - z ^ 2) * Real.sqrt 2))
      (Set.Icc (zStarLo : ℝ) (zStarHi : ℝ)) :=
    ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).add
      ((continuous_const.sub (continuous_id.pow 2)).mul continuous_const)).sqrt.continuousOn
  have hcont_a6 : ContinuousOn (fun z : ℝ => Real.sqrt (2 - 2 * z))
      (Set.Icc (zStarLo : ℝ) (zStarHi : ℝ)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).sqrt.continuousOn
  have hcont_a3 : ContinuousOn (fun z : ℝ => Real.sqrt (2 + 2 * z))
      (Set.Icc (zStarLo : ℝ) (zStarHi : ℝ)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).sqrt.continuousOn
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc1 : ContinuousOn (fun z : ℝ => 2 * z / (Real.sqrt 2 * Real.sqrt (1 - z ^ 2)) ^ 3)
      (Set.Icc (zStarLo : ℝ) (zStarHi : ℝ)) :=
    (continuousOn_const.mul continuousOn_id).div ((continuousOn_const.mul hcont_rho).pow 3) fun z hz =>
      pow_ne_zero 3 (mul_ne_zero (ne_of_gt hs2_pos) (ne_of_gt (hrho_pos z hz)))
  have hc2 : ContinuousOn (fun z : ℝ => 2 * z / (2 * Real.sqrt (1 - z ^ 2)) ^ 3)
      (Set.Icc (zStarLo : ℝ) (zStarHi : ℝ)) :=
    (continuousOn_const.mul continuousOn_id).div ((continuousOn_const.mul hcont_rho).pow 3) fun z hz =>
      pow_ne_zero 3 (mul_ne_zero two_ne_zero (ne_of_gt (hrho_pos z hz)))
  have hc3 : ContinuousOn (fun z : ℝ => (2 + Real.sqrt 2) * z / Real.sqrt (2 + 2 * z ^ 2 - (1 - z ^ 2) * Real.sqrt 2) ^ 3)
      (Set.Icc (zStarLo : ℝ) (zStarHi : ℝ)) :=
    (continuousOn_const.mul continuousOn_id).div (hcont_a5.pow 3) fun z hz =>
      pow_ne_zero 3 (ne_of_gt (Real.sqrt_pos.mpr (by
        have h1 : 0 < 1 - z ^ 2 := by nlinarith [hz_pos z hz, hz_lt1 z hz]
        nlinarith [hs2_lt2, h1, hz_pos z hz])))
  have hc4 : ContinuousOn (fun z : ℝ => (2 - Real.sqrt 2) * z / Real.sqrt (2 + 2 * z ^ 2 + (1 - z ^ 2) * Real.sqrt 2) ^ 3)
      (Set.Icc (zStarLo : ℝ) (zStarHi : ℝ)) :=
    (continuousOn_const.mul continuousOn_id).div (hcont_a1.pow 3) fun z hz =>
      pow_ne_zero 3 (ne_of_gt (Real.sqrt_pos.mpr (by
        have h1 : 0 < 1 - z ^ 2 := by nlinarith [hz_pos z hz, hz_lt1 z hz]
        nlinarith [hs2_pos, h1, hz_pos z hz])))
  have hc5 : ContinuousOn (fun z : ℝ => 1 / Real.sqrt (2 - 2 * z) ^ 3)
      (Set.Icc (zStarLo : ℝ) (zStarHi : ℝ)) :=
    continuousOn_const.div (hcont_a6.pow 3) fun z hz =>
      pow_ne_zero 3 (ne_of_gt (Real.sqrt_pos.mpr (by linarith [hz_lt1 z hz])))
  have hc6 : ContinuousOn (fun z : ℝ => 1 / Real.sqrt (2 + 2 * z) ^ 3)
      (Set.Icc (zStarLo : ℝ) (zStarHi : ℝ)) :=
    continuousOn_const.div (hcont_a3.pow 3) fun z hz =>
      pow_ne_zero 3 (ne_of_gt (Real.sqrt_pos.mpr (by linarith [hz_pos z hz])))
  unfold critGap
  exact ((((hc1.add hc2).sub hc3).sub hc4).add hc5).sub hc6

/-- **Existence of exact critical `z*`**: lies in `[zStarLo, zStarHi] ⊂ (0, 1)`,
satisfies `critGap z* = 0`, and has `coulombEnergy10 (gsdPt z*) ≤ E_gsd_hi`. -/
theorem exists_z_star :
    ∃ zStar : ℝ, (zStarLo : ℝ) ≤ zStar ∧ zStar ≤ (zStarHi : ℝ) ∧
      critGap zStar = 0 ∧ coulombEnergy10 (gsdPt zStar) ≤ E_gsd_hi := by
  have hle : (zStarLo : ℝ) ≤ (zStarHi : ℝ) := by exact_mod_cast zStar_bounds.2.1.le
  have hmem : (0 : ℝ) ∈ Set.Icc (critGap (zStarLo : ℝ)) (critGap (zStarHi : ℝ)) :=
    ⟨critGap_zStarLo_neg.le, critGap_zStarHi_pos.le⟩
  obtain ⟨zStar, hzmem, hcrit⟩ := intermediate_value_Icc hle continuousOn_critGap hmem
  obtain ⟨hz1, hz2⟩ := hzmem
  have hzLo0 : (0 : ℝ) < (zStarLo : ℝ) := by exact_mod_cast zStar_bounds.1
  have hz0 : 0 < zStar := lt_of_lt_of_le hzLo0 hz1
  have hzlt1 : zStar < 1 := lt_of_le_of_lt hz2 (by exact_mod_cast zStar_bounds.2.2)
  obtain ⟨hs2l, hs2h, hs2p, hrl, hrh, hrlp, hr1l, hr1h, hr1p, hr3l, hr3h, hr3p,
          hr5l, hr5h, hr5p, hr6l, hr6h, hr6p⟩ := env_sq_ok
  have hs2_lo : (s2Lo : ℝ) ≤ Real.sqrt 2 := sqrt_lo_le hs2p (by exact_mod_cast hs2l)
  have hs2_hi : Real.sqrt 2 ≤ (s2Hi : ℝ) := sqrt_le_hi (by norm_num [s2Hi]) (by exact_mod_cast hs2h)
  have hrho_lo : (rhoStarLo : ℝ) ≤ Real.sqrt (1 - zStar ^ 2) :=
    sqrt_lo_le hrlp (le_trans (by exact_mod_cast hrl : (rhoStarLo : ℝ) ^ 2 ≤ 1 - (zStarHi : ℝ) ^ 2) (by nlinarith))
  have hr1_lo : (r1Lo : ℝ) ≤ Real.sqrt (2 + 2 * zStar ^ 2 + (1 - zStar ^ 2) * Real.sqrt 2) := by
    have hq : (r1Lo : ℝ) ^ 2 ≤ 2 + 2 * (zStarLo : ℝ) ^ 2 + (1 - (zStarHi : ℝ) ^ 2) * (s2Lo : ℝ) := by
      exact_mod_cast hr1l
    have h1 : 0 ≤ 1 - (zStarHi : ℝ) ^ 2 := by norm_num [zStarHi]
    have h2 : 1 - (zStarHi : ℝ) ^ 2 ≤ 1 - zStar ^ 2 := by nlinarith
    have h3 : (1 - (zStarHi : ℝ) ^ 2) * (s2Lo : ℝ) ≤ (1 - zStar ^ 2) * Real.sqrt 2 :=
      mul_le_mul h2 hs2_lo (by exact_mod_cast hs2p.le) (by linarith)
    exact sqrt_lo_le hr1p (by nlinarith)
  have hr3_lo : (r3Lo : ℝ) ≤ Real.sqrt (2 + 2 * zStar) :=
    sqrt_lo_le hr3p (le_trans (by exact_mod_cast hr3l : (r3Lo : ℝ) ^ 2 ≤ 2 + 2 * (zStarLo : ℝ)) (by linarith))
  have hr5_lo : (r5Lo : ℝ) ≤ Real.sqrt (2 + 2 * zStar ^ 2 - (1 - zStar ^ 2) * Real.sqrt 2) := by
    have hq : (r5Lo : ℝ) ^ 2 ≤ 2 + 2 * (zStarLo : ℝ) ^ 2 - (1 - (zStarLo : ℝ) ^ 2) * (s2Hi : ℝ) := by
      exact_mod_cast hr5l
    have h1 : 0 ≤ 1 - zStar ^ 2 := by nlinarith
    have h2 : 1 - zStar ^ 2 ≤ 1 - (zStarLo : ℝ) ^ 2 := by nlinarith
    have h3 : (1 - zStar ^ 2) * Real.sqrt 2 ≤ (1 - (zStarLo : ℝ) ^ 2) * (s2Hi : ℝ) :=
      mul_le_mul h2 hs2_hi (Real.sqrt_nonneg 2) (by linarith)
    exact sqrt_lo_le hr5p (by nlinarith)
  have hr6_lo : (r6Lo : ℝ) ≤ Real.sqrt (2 - 2 * zStar) :=
    sqrt_lo_le hr6p (le_trans (by exact_mod_cast hr6l : (r6Lo : ℝ) ^ 2 ≤ 2 - 2 * (zStarHi : ℝ)) (by linarith))
  have hE : coulombEnergy10 (gsdPt zStar) ≤ E_gsd_hi := by
    rw [coulombEnergy10_gsdPt zStar hz0 hzlt1]
    have t1 : 2 / Real.sqrt (1 - zStar ^ 2) ≤ 2 / (rhoStarLo : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hrlp) hrho_lo
    have t2 : 4 * Real.sqrt 2 / Real.sqrt (1 - zStar ^ 2) ≤ 4 * (s2Hi : ℝ) / (rhoStarLo : ℝ) :=
      div_le_div₀ (by norm_num [s2Hi]) (by linarith) (by exact_mod_cast hrlp) hrho_lo
    have t3 : 8 / Real.sqrt (2 + 2 * zStar ^ 2 + (1 - zStar ^ 2) * Real.sqrt 2) ≤ 8 / (r1Lo : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hr1p) hr1_lo
    have t4 : 8 / Real.sqrt (2 + 2 * zStar ^ 2 - (1 - zStar ^ 2) * Real.sqrt 2) ≤ 8 / (r5Lo : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hr5p) hr5_lo
    have t5 : 8 / Real.sqrt (2 + 2 * zStar) ≤ 8 / (r3Lo : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hr3p) hr3_lo
    have t6 : 8 / Real.sqrt (2 - 2 * zStar) ≤ 8 / (r6Lo : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hr6p) hr6_lo
    have hq := (Rat.cast_le (K := ℝ)).mpr E_hi_env_ok
    push_cast at hq
    unfold E_gsd_hi
    linarith
  exact ⟨zStar, hz1, hz2, hcrit, hE⟩

/-! ## Section 3: Exact `D₄d` Force-Balance Criticality at `z*` -/

noncomputable def lamR (z : ℝ) : ℝ :=
  Real.sqrt 2 / Real.sqrt (2 + 2 * z ^ 2 - (1 - z ^ 2) * Real.sqrt 2) ^ 3
    - Real.sqrt 2 / Real.sqrt (2 + 2 * z ^ 2 + (1 - z ^ 2) * Real.sqrt 2) ^ 3
    - 1 / (2 * Real.sqrt (1 - z ^ 2)) ^ 3

noncomputable def lamP (z : ℝ) : ℝ :=
  4 * z / Real.sqrt (2 - 2 * z) ^ 3 - 4 * z / Real.sqrt (2 + 2 * z) ^ 3 - 1 / 8

noncomputable def lamOf (z : ℝ) (i : Fin 10) : ℝ :=
  if i.val < 8 then lamR z else lamP z

lemma gsd_critical {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hcrit : critGap z = 0) (i : Fin 10) :
    ∑ j ∈ Finset.univ.erase i, phi ⟪gsdPt z i, gsdPt z j⟫ ^ 3 • gsdPt z j =
      lamOf z i • gsdPt z i := by
  have hzsq : z ^ 2 ≤ 1 := by nlinarith
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hterm : ∀ j ∈ Finset.univ.erase i,
      phi ⟪gsdPt z i, gsdPt z j⟫ ^ 3 = phiVal z (nodeOf10 i.val j.val) ^ 3 := by
    intro j hj
    have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    rw [gsdPt_inner z hzsq i j hne, phi_nuOf10_eq_phiVal z hz0 hz1 _ (nodeOf10_lt7 i j hne)]
  have hrew : ∑ j ∈ Finset.univ.erase i, phi ⟪gsdPt z i, gsdPt z j⟫ ^ 3 • gsdPt z j =
      ∑ j : Fin 10, if j = i then 0 else phiVal z (nodeOf10 i.val j.val) ^ 3 • gsdPt z j := by
    have heq : Finset.univ.erase i = Finset.univ.filter (fun j => j ≠ i) := by ext j; simp
    have hite : ∑ j : Fin 10, (if j = i then (0 : R3) else phiVal z (nodeOf10 i.val j.val) ^ 3 • gsdPt z j) =
        ∑ j : Fin 10, if j ≠ i then phiVal z (nodeOf10 i.val j.val) ^ 3 • gsdPt z j else 0 :=
      Finset.sum_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]
    rw [hite, ← Finset.sum_filter, ← heq]
    exact Finset.sum_congr rfl fun j hj => by rw [hterm j hj]
  rw [hrew]
  ext a
  simp only [PiLp.smul_apply, smul_eq_mul]
  have hsum_apply : (∑ j : Fin 10, if j = i then (0 : R3) else phiVal z (nodeOf10 i.val j.val) ^ 3 • gsdPt z j) a =
      ∑ j : Fin 10, if j = i then (0 : ℝ) else phiVal z (nodeOf10 i.val j.val) ^ 3 * gsdPt z j a := by
    have hfold : ∀ s : Finset (Fin 10),
        (∑ j ∈ s, if j = i then (0 : R3) else phiVal z (nodeOf10 i.val j.val) ^ 3 • gsdPt z j) a =
        ∑ j ∈ s, if j = i then (0 : ℝ) else phiVal z (nodeOf10 i.val j.val) ^ 3 * gsdPt z j a := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, PiLp.add_apply, ih]
        split_ifs <;> simp
    exact hfold Finset.univ
  rw [hsum_apply]
  have hlamR : lamR z = Real.sqrt 2 * phiVal z 5 ^ 3 - Real.sqrt 2 * phiVal z 1 ^ 3 - phiVal z 2 ^ 3 := by
    unfold lamR phiVal; simp only [_root_.one_div_pow]; ring
  have hlamP : lamP z = 4 * z * phiVal z 6 ^ 3 - 4 * z * phiVal z 3 ^ 3 - phiVal z 0 ^ 3 := by
    unfold lamP phiVal; simp only [_root_.one_div_pow]; norm_num; ring
  have hcrit_phi :
      2 * z * phiVal z 4 ^ 3 + 2 * z * phiVal z 2 ^ 3
        - (2 + Real.sqrt 2) * z * phiVal z 5 ^ 3
        - (2 - Real.sqrt 2) * z * phiVal z 1 ^ 3
        + phiVal z 6 ^ 3 - phiVal z 3 ^ 3 = 0 := by
    have h1 := hcrit
    unfold critGap at h1
    unfold phiVal
    simp only [_root_.one_div_pow]
    linear_combination h1
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases a <;>
    simp [sum_univ_ten, gsdPt, lamOf, hlamR, hlamP, nodeOf10] <;>
    first
    | ring1
    | linear_combination hcrit_phi
    | linear_combination -hcrit_phi
    | ((try ring_nf); simp only [hs2_sq]; ring1)

/-! ## Section 4: Bregman Convexity Lower Bound (`breg_ge_quad`) -/

private def dfactorialOdd : ℕ → ℚ
  | 0 => 1
  | m + 1 => (2 * m + 1) * dfactorialOdd m

private noncomputable def phiDeriv (m : ℕ) (t : ℝ) : ℝ :=
  (dfactorialOdd m : ℝ) / Real.sqrt ((2 - 2 * t) ^ (2 * m + 1))

private lemma hasDerivAt_phiDeriv (m : ℕ) (t : ℝ) (ht : t < 1) :
    HasDerivAt (phiDeriv m) (phiDeriv (m + 1) t) t := by
  have hu : (0 : ℝ) < 2 - 2 * t := by nlinarith
  have huden : (0 : ℝ) < (2 - 2 * t) ^ (2 * m + 1) := by positivity
  have hd2 : HasDerivAt (fun s => 2 - 2 * s) (-2 : ℝ) t := by
    simpa using (HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id' t)).const_sub (2 : ℝ)
  have hpow := hd2.pow (2 * m + 1)
  rw [show (2 * m + 1 - 1 : ℕ) = 2 * m from by omega] at hpow
  have hs := hpow.sqrt (ne_of_gt huden)
  simp only [Pi.pow_apply] at hs
  have hc : HasDerivAt (fun _ : ℝ => (dfactorialOdd m : ℝ)) 0 t := hasDerivAt_const _ _
  have g0 : Real.sqrt ((2 - 2 * t) ^ (2 * m + 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 huden)
  have u0 : (2 : ℝ) - 2 * t ≠ 0 := ne_of_gt hu
  have h5 : (((2 * m + 1 : ℕ) : ℝ) * (2 - 2 * t) ^ (2 * m) * -2) /
      (2 * Real.sqrt ((2 - 2 * t) ^ (2 * m + 1))) =
      -(((2 * m + 1 : ℕ) : ℝ) * (2 - 2 * t) ^ (2 * m)) /
        Real.sqrt ((2 - 2 * t) ^ (2 * m + 1)) := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero g0) g0]; ring
  have hdiv := hc.div (hs.congr_deriv h5) g0
  refine hdiv.congr_deriv ?_
  have e1 : (2 - 2 * t) ^ (2 * m + 1) = (2 - 2 * t) ^ (2 * m) * (2 - 2 * t) := pow_succ _ (2 * m)
  have e3 : (2 * (m + 1) + 1 : ℕ) = 2 * m + 3 := by omega
  have hn : (2 * m + 3 : ℕ) = 2 + (2 * m + 1) := by omega
  have e2 : Real.sqrt ((2 - 2 * t) ^ (2 * m + 3)) =
      (2 - 2 * t) * Real.sqrt ((2 - 2 * t) ^ (2 * m + 1)) := by
    have h4 : (2 - 2 * t) ^ (2 * m + 3) = (2 - 2 * t) ^ 2 * (2 - 2 * t) ^ (2 * m + 1) := by rw [hn, pow_add]
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq hu.le]
  have hg2 : (2 - 2 * t) ^ (2 * m) * (2 - 2 * t) =
      Real.sqrt ((2 - 2 * t) ^ (2 * m + 1)) * Real.sqrt ((2 - 2 * t) ^ (2 * m + 1)) := by
    rw [← e1, Real.mul_self_sqrt huden.le]
  have hcast : ((2 * m + 1 : ℕ) : ℝ) * ((dfactorialOdd m : ℚ) : ℝ) =
      ((dfactorialOdd (m + 1) : ℚ) : ℝ) := by norm_num [dfactorialOdd]
  simp only [phiDeriv, e3]
  rw [← hcast, e2, mul_div_assoc', div_eq_div_iff (pow_ne_zero 2 g0) (mul_ne_zero u0 g0)]
  rw [sub_mul, mul_assoc, zero_mul, zero_sub, div_mul_eq_mul_div, ← mul_assoc,
    ← mul_div_assoc', div_self g0, mul_one]
  linear_combination ((2 * m + 1 : ℕ) : ℝ) * ((dfactorialOdd m : ℚ) : ℝ) * hg2

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih]

private lemma phiDeriv_zero_eq (t : ℝ) : phiDeriv 0 t = phi t := by
  unfold phiDeriv phi dfactorialOdd; simp [one_div]

private lemma phiDeriv_one_eq {t : ℝ} (ht : t < 1) : phiDeriv 1 t = phi t ^ 3 := by
  unfold phiDeriv phi
  have hpos : 0 < 2 - 2 * t := by linarith
  have hsq : Real.sqrt ((2 - 2 * t) ^ 3) = Real.sqrt (2 - 2 * t) ^ 3 := sqrt_pow_eq hpos.le 3
  have h1 : (dfactorialOdd 1 : ℝ) = 1 := by norm_num [dfactorialOdd]
  have hpow : (2 * 1 + 1 : ℕ) = 3 := rfl
  rw [hpow, hsq, h1]; field_simp

private lemma phiDeriv_two_eq {t : ℝ} (ht : t < 1) : phiDeriv 2 t = 3 * phi t ^ 5 := by
  unfold phiDeriv phi
  have hpos : 0 < 2 - 2 * t := by linarith
  have hsq : Real.sqrt ((2 - 2 * t) ^ 5) = Real.sqrt (2 - 2 * t) ^ 5 := sqrt_pow_eq hpos.le 5
  have h3 : (dfactorialOdd 2 : ℝ) = 3 := by norm_num [dfactorialOdd]
  have hpow : (2 * 2 + 1 : ℕ) = 5 := rfl
  rw [hpow, hsq, h3]; field_simp

private lemma phi_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) : phi a ≤ phi b := by
  unfold phi
  exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith))

/-- **Bregman quadratic lower bound**: for `|τ| ≤ τ_max` and `t0 + τ_max < 1`:
`phi (t0 + τ) - phi t0 - phi t0 ^ 3 * τ ≥ (3 / 2) * phi (t0 - τ_max) ^ 5 * τ ^ 2`. -/
lemma breg_ge_quad {t0 τ τ_max : ℝ} (hτm : 0 ≤ τ_max) (habs : |τ| ≤ τ_max) (hlt : t0 + τ_max < 1) :
    (3 / 2 : ℝ) * phi (t0 - τ_max) ^ 5 * τ ^ 2 ≤ phi (t0 + τ) - phi t0 - phi t0 ^ 3 * τ := by
  let c : ℝ := phi (t0 - τ_max) ^ 5
  let g : ℝ → ℝ := fun s => phi (t0 + s) - phi t0 - phi t0 ^ 3 * s - (3 / 2) * c * s ^ 2
  let g' : ℝ → ℝ := fun s => phi (t0 + s) ^ 3 - phi t0 ^ 3 - 3 * c * s
  have hg_deriv : ∀ s ∈ Set.Icc (-τ_max) τ_max, HasDerivAt g (g' s) s := by
    intro s hs
    have hlt_s : t0 + s < 1 := by linarith [hs.2]
    have hd0 : HasDerivAt (fun x => phiDeriv 0 (t0 + x)) (phiDeriv 1 (t0 + s) * 1) s :=
      (hasDerivAt_phiDeriv 0 (t0 + s) hlt_s).comp s ((hasDerivAt_id s).const_add t0)
    have hd_phi : HasDerivAt (fun x => phi (t0 + x)) (phi (t0 + s) ^ 3) s := by
      have heq : (fun x => phi (t0 + x)) = (fun x => phiDeriv 0 (t0 + x)) := by
        ext x; exact (phiDeriv_zero_eq _).symm
      rw [phiDeriv_one_eq hlt_s, mul_one] at hd0
      rw [heq]; exact hd0
    have hd_lin : HasDerivAt (fun x => phi t0 ^ 3 * x) (phi t0 ^ 3 * 1) s := (hasDerivAt_id s).const_mul _
    have hd_sq : HasDerivAt (fun x => (3 / 2 : ℝ) * c * x ^ 2) ((3 / 2 : ℝ) * c * (2 * s ^ 1)) s :=
      ((hasDerivAt_pow 2 s).const_mul _).congr_deriv (by ring)
    exact (((hd_phi.sub (hasDerivAt_const s _)).sub hd_lin).sub hd_sq).congr_deriv (by dsimp only [g']; ring)
  have hg'_deriv : ∀ s ∈ Set.Icc (-τ_max) τ_max, HasDerivAt g' (3 * phi (t0 + s) ^ 5 - 3 * c) s := by
    intro s hs
    have hlt_s : t0 + s < 1 := by linarith [hs.2]
    have hd1 : HasDerivAt (fun x => phiDeriv 1 (t0 + x)) (phiDeriv 2 (t0 + s) * 1) s :=
      (hasDerivAt_phiDeriv 1 (t0 + s) hlt_s).comp s ((hasDerivAt_id s).const_add t0)
    have hd_phi3 : HasDerivAt (fun x => phi (t0 + x) ^ 3) (3 * phi (t0 + s) ^ 5) s := by
      have hev : ∀ᶠ x in nhds s, phi (t0 + x) ^ 3 = phiDeriv 1 (t0 + x) := by
        have hopen : IsOpen {x : ℝ | t0 + x < 1} := isOpen_lt (continuous_const.add continuous_id) continuous_const
        filter_upwards [hopen.mem_nhds hlt_s] with x hx
        exact (phiDeriv_one_eq hx).symm
      rw [phiDeriv_two_eq hlt_s, mul_one] at hd1
      exact hd1.congr_of_eventuallyEq hev
    have hd_lin : HasDerivAt (fun x => 3 * c * x) (3 * c * 1) s := (hasDerivAt_id s).const_mul _
    exact ((hd_phi3.sub (hasDerivAt_const s _)).sub hd_lin).congr_deriv (by ring)
  have hg'_mono : MonotoneOn g' (Set.Icc (-τ_max) τ_max) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (hg'_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg'_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hmem := interior_subset hs
    rw [(hg'_deriv s hmem).deriv]
    have hle : phi (t0 - τ_max) ≤ phi (t0 + s) := phi_mono (by linarith [hmem.1]) (by linarith [hmem.2])
    have hnn : 0 ≤ phi (t0 - τ_max) := by unfold phi; exact inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hpow := pow_le_pow_left₀ hnn hle 5
    dsimp only [c]; linarith
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg0 : g 0 = 0 := by simp [g]
  rw [abs_le] at habs
  have hres : 0 ≤ g τ := by
    by_cases hτ : 0 ≤ τ
    · have hmono : MonotoneOn g (Set.Icc 0 τ_max) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun s hs => (hg_deriv s ⟨by linarith [hs.1], hs.2⟩).continuousAt.continuousWithinAt)
          (fun s hs => (hg_deriv s ⟨by linarith [(interior_subset hs).1], (interior_subset hs).2⟩).differentiableAt.differentiableWithinAt) ?_
        intro s hs
        have hm := interior_subset hs
        rw [(hg_deriv s ⟨by linarith [hm.1], hm.2⟩).deriv, ← hg'0]
        exact hg'_mono ⟨by linarith, hτm⟩ ⟨by linarith [hm.1], hm.2⟩ hm.1
      rw [← hg0]
      exact hmono ⟨le_refl _, hτm⟩ ⟨hτ, habs.2⟩ hτ
    · push Not at hτ
      have hanti : AntitoneOn g (Set.Icc (-τ_max) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun s hs => (hg_deriv s ⟨hs.1, by linarith [hs.2]⟩).continuousAt.continuousWithinAt)
          (fun s hs => (hg_deriv s ⟨(interior_subset hs).1, by linarith [(interior_subset hs).2]⟩).differentiableAt.differentiableWithinAt) ?_
        intro s hs
        have hm := interior_subset hs
        rw [(hg_deriv s ⟨hm.1, by linarith [hm.2]⟩).deriv, ← hg'0]
        exact hg'_mono ⟨hm.1, by linarith [hm.2]⟩ ⟨by linarith, hτm⟩ hm.2
      rw [← hg0]
      exact hanti ⟨habs.1, hτ.le⟩ ⟨by linarith, le_refl _⟩ hτ.le
  dsimp only [g, c] at hres
  linarith

/-! ## Section 5: Procrustes Gauge Lemma (`exists_gauge`) -/

private noncomputable def planeRot (u v : R3) (c s : ℝ) : R3 →L[ℝ] R3 :=
  ContinuousLinearMap.id ℝ R3
    + (c - 1) • ((innerSL ℝ u).smulRight u + (innerSL ℝ v).smulRight v)
    + s • ((innerSL ℝ u).smulRight v - (innerSL ℝ v).smulRight u)

private lemma planeRot_apply (u v : R3) (c s : ℝ) (w : R3) :
    planeRot u v c s w = w + ((c - 1) * ⟪u, w⟫ - s * ⟪v, w⟫) • u
      + ((c - 1) * ⟪v, w⟫ + s * ⟪u, w⟫) • v := by
  simp [planeRot]; module

private lemma norm_planeRot (u v : R3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (w : R3) : ‖planeRot u v c s w‖ = ‖w‖ := by
  rw [planeRot_apply]
  set p := (c - 1) * ⟪u, w⟫ - s * ⟪v, w⟫ with hp
  set q := (c - 1) * ⟪v, w⟫ + s * ⟪u, w⟫ with hq
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  have hu2 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hv2 : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have h1 : ‖w + p • u + q • v‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hu2, hv2, huv, hvu]
    rw [real_inner_comm u w, real_inner_comm v w]
    have h2 : p ^ 2 + q ^ 2 = ((c - 1) ^ 2 + s ^ 2) * (⟪u, w⟫ ^ 2 + ⟪v, w⟫ ^ 2) := by rw [hp, hq]; ring
    have h3 : p * ⟪u, w⟫ + q * ⟪v, w⟫ = (c - 1) * (⟪u, w⟫ ^ 2 + ⟪v, w⟫ ^ 2) := by rw [hp, hq]; ring
    nlinarith [h2, h3]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

private def IsoSet : Set (R3 →L[ℝ] R3) := {A | ∀ x, ‖A x‖ = ‖x‖}

private lemma isoSet_isCompact : IsCompact IsoSet := by
  have hclosed : IsClosed IsoSet := by
    have : IsoSet = ⋂ x : R3, {A : R3 →L[ℝ] R3 | ‖A x‖ = ‖x‖} := by ext A; simp [IsoSet]
    rw [this]
    exact isClosed_iInter fun x => isClosed_eq ((ContinuousLinearMap.apply ℝ R3 x).continuous.norm) continuous_const
  have hbdd : Bornology.IsBounded IsoSet := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun A hA => ?_⟩
    rw [mem_closedBall_zero_iff]
    exact A.opNorm_le_bound zero_le_one fun x => by simp [hA x]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private noncomputable def procScore {n : ℕ} (P y : Fin n → R3) (A : R3 →L[ℝ] R3) : ℝ :=
  ∑ i, ⟪P i, A (y i)⟫

private lemma eq_zero_of_mul_le_sq_mul {α β : ℝ} (h : ∀ t : ℝ, t * β ≤ t ^ 2 * α) : β = 0 := by
  set d := 1 + |α|
  have hd0 : 0 < d := by positivity
  set t := β / d
  have htd : t * d = β := by dsimp only [t]; field_simp
  have h1 := h t
  rw [← htd] at h1
  have h3 : 1 ≤ d - α := by have := le_abs_self α; linarith
  have h4 : t ^ 2 ≤ 0 := by nlinarith [sq_nonneg t]
  have h5 : t = 0 := by nlinarith [sq_nonneg t]
  rw [← htd, h5, zero_mul]

/-- **Procrustes Gauge Lemma**: finds `g : R3 ≃ₗᵢ[ℝ] R3` making `∑ᵢ Pᵢ ⊗ g(yᵢ)` symmetric
without increasing `∑ᵢ ‖g (y i) - P i‖²`. -/
theorem exists_gauge {n : ℕ} (P y : Fin n → R3) :
    ∃ g : R3 ≃ₗᵢ[ℝ] R3,
      (∀ a b : Fin 3, ∑ i, P i a * g (y i) b = ∑ i, P i b * g (y i) a) ∧
      ∑ i, ‖g (y i) - P i‖ ^ 2 ≤ ∑ i, ‖y i - P i‖ ^ 2 := by
  have hcont : Continuous (procScore P y) :=
    continuous_finsetSum _ fun i _ => continuous_const.inner (ContinuousLinearMap.apply ℝ R3 (y i)).continuous
  have hid_mem : ContinuousLinearMap.id ℝ R3 ∈ IsoSet := fun _ => rfl
  obtain ⟨A, hA, hmax⟩ := isoSet_isCompact.exists_isMaxOn ⟨_, hid_mem⟩ hcont.continuousOn
  let g : R3 ≃ₗᵢ[ℝ] R3 :=
    LinearIsometry.toLinearIsometryEquiv { toLinearMap := A.toLinearMap, norm_map' := hA } rfl
  refine ⟨g, fun a b => ?_, ?_⟩
  · by_cases hab : a = b
    · rw [hab]
    · let u : R3 := EuclideanSpace.single a 1
      let v : R3 := EuclideanSpace.single b 1
      have hu : ‖u‖ = 1 := by simp [u]
      have hv : ‖v‖ = 1 := by simp [v]
      have huv : ⟪u, v⟫ = 0 := by simp [u, v, EuclideanSpace.inner_single_left, hab]
      set α := ∑ i, (⟪u, A (y i)⟫ * ⟪P i, u⟫ + ⟪v, A (y i)⟫ * ⟪P i, v⟫)
      set β := ∑ i, (⟪u, A (y i)⟫ * ⟪P i, v⟫ - ⟪v, A (y i)⟫ * ⟪P i, u⟫)
      have hβ0 : β = 0 := eq_zero_of_mul_le_sq_mul (α := α) fun t => by
        have hd : 0 < 1 + t ^ 2 := by positivity
        set c := (1 - t ^ 2) / (1 + t ^ 2)
        set s := 2 * t / (1 + t ^ 2)
        have hcs : c ^ 2 + s ^ 2 = 1 := by dsimp only [c, s]; field_simp; ring
        have hcomp : (planeRot u v c s).comp A ∈ IsoSet := fun w => by
          rw [ContinuousLinearMap.comp_apply, norm_planeRot u v hu hv huv c s hcs, hA w]
        have h1 := hmax hcomp
        change procScore P y ((planeRot u v c s).comp A) ≤ procScore P y A at h1
        have h2 : procScore P y ((planeRot u v c s).comp A) = procScore P y A + (c - 1) * α + s * β := by
          unfold procScore
          simp only [ContinuousLinearMap.comp_apply, planeRot_apply, inner_add_right, real_inner_smul_right,
            α, β, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h2] at h1
        have h4 : c - 1 = -(2 * t ^ 2) / (1 + t ^ 2) := by dsimp only [c]; field_simp; ring
        have h5 : (-(2 * t ^ 2) / (1 + t ^ 2)) * α + (2 * t / (1 + t ^ 2)) * β =
            2 / (1 + t ^ 2) * (t * β - t ^ 2 * α) := by ring
        have h6 : 0 < 2 / (1 + t ^ 2) := by positivity
        dsimp only [s] at h1
        rw [h4, add_assoc, h5] at h1
        nlinarith [h1, h6]
      dsimp only [β, u, v] at hβ0
      simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
        RCLike.conj_to_real, one_mul] at hβ0
      rw [Finset.sum_sub_distrib] at hβ0
      have e1 : ∑ i, P i a * g (y i) b = ∑ i, A (y i) b * P i a := Finset.sum_congr rfl fun i _ => mul_comm _ _
      have e2 : ∑ i, P i b * g (y i) a = ∑ i, A (y i) a * P i b := Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [e1, e2]; linarith
  · have hid := hmax hid_mem
    change procScore P y (ContinuousLinearMap.id ℝ R3) ≤ procScore P y A at hid
    have key : ∀ B ∈ IsoSet, ∑ i, ‖B (y i) - P i‖ ^ 2 = ∑ i, (‖y i‖ ^ 2 + ‖P i‖ ^ 2) - 2 * procScore P y B := by
      intro B hB
      unfold procScore
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_sub_sq_real, hB (y i), real_inner_comm]; ring
    have k1 := key A hA
    have k2 := key (ContinuousLinearMap.id ℝ R3) hid_mem
    have hgA : ∀ i, g (y i) = A (y i) := fun _ => rfl
    simp_rw [hgA]
    simp only [ContinuousLinearMap.id_apply] at k2
    linarith

/-! ## Section 6: Scale-`10^8` Interval Soundness & `30 × 30` Penalized Hessian Coercivity -/

def _root_.ThomsonN10.StageB.LocalMinL6Data.Iv8.inR (I : Iv8) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ 100000000 * x ∧ 100000000 * x ≤ (I.hi : ℝ)

lemma i8Add_sound {I J : Iv8} {x y : ℝ} (hx : I.inR x) (hy : J.inR y) :
    (i8Add I J).inR (x + y) := by
  unfold Iv8.inR i8Add at *; push_cast; constructor <;> linarith

lemma i8Sub_sound {I J : Iv8} {x y : ℝ} (hx : I.inR x) (hy : J.inR y) :
    (i8Sub I J).inR (x - y) := by
  unfold Iv8.inR i8Sub at *; push_cast; constructor <;> linarith

lemma i8Neg_sound {I : Iv8} {x : ℝ} (hx : I.inR x) : (i8Neg I).inR (-x) := by
  unfold Iv8.inR i8Neg at *; push_cast; constructor <;> linarith

lemma i8Div2_sound {I : Iv8} {x : ℝ} (hx : I.inR x) : (i8Div2 I).inR (x / 2) := by
  unfold Iv8.inR i8Div2 at *
  have h1 : 2 * Int.ediv I.lo 2 ≤ I.lo := by
    change 2 * (I.lo / 2) ≤ I.lo
    have he := Int.mul_ediv_add_emod I.lo 2
    have hm := Int.emod_nonneg I.lo (by norm_num : (2 : ℤ) ≠ 0)
    linarith
  have h2 : I.hi ≤ 2 * Int.ediv (I.hi + 1) 2 := by
    change I.hi ≤ 2 * ((I.hi + 1) / 2)
    have he := Int.mul_ediv_add_emod (I.hi + 1) 2
    have hm := Int.emod_lt_of_pos (I.hi + 1) (by norm_num : (0 : ℤ) < 2)
    linarith
  have h1R : (2 : ℝ) * (Int.ediv I.lo 2 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast h1
  have h2R : (I.hi : ℝ) ≤ (2 : ℝ) * (Int.ediv (I.hi + 1) 2 : ℝ) := by exact_mod_cast h2
  constructor <;> linarith

lemma i8Scale_sound (k : ℤ) {I : Iv8} {x : ℝ} (hx : I.inR x) :
    (i8Scale k I).inR ((k : ℝ) * x) := by
  unfold Iv8.inR i8Scale at *
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; constructor <;> nlinarith
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
    push_cast; constructor <;> nlinarith

lemma i8Mul_sound {I J : Iv8} {x y : ℝ} (hx : I.inR x) (hy : J.inR y) :
    (i8Mul I J).inR (x * y) := by
  unfold Iv8.inR i8Mul at *
  set X := 100000000 * x
  set Y := 100000000 * y
  obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy
  set lo := min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))
  set hi := max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))
  have hlo_le : (lo : ℝ) ≤ X * Y := by
    have hlo' : (lo : ℝ) = min (min ((I.lo : ℝ) * (J.lo : ℝ)) ((I.lo : ℝ) * (J.hi : ℝ)))
        (min ((I.hi : ℝ) * (J.lo : ℝ)) ((I.hi : ℝ) * (J.hi : ℝ))) := by dsimp only [lo]; push_cast; rfl
    rw [hlo']
    by_cases hy0 : 0 ≤ Y
    · have hmin : (I.lo : ℝ) * Y ≤ X * Y := mul_le_mul_of_nonneg_right hx1 hy0
      by_cases hIlo : 0 ≤ (I.lo : ℝ)
      · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
          (le_trans (mul_le_mul_of_nonneg_left hy1 hIlo) hmin)
      · exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _))
          (le_trans (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hIlo)) hmin)
    · have hmin : (I.hi : ℝ) * Y ≤ X * Y := mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hy0)
      by_cases hIhi : 0 ≤ (I.hi : ℝ)
      · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _))
          (le_trans (mul_le_mul_of_nonneg_left hy1 hIhi) hmin)
      · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _))
          (le_trans (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hIhi)) hmin)
  have hhi_ge : X * Y ≤ (hi : ℝ) := by
    have hhi' : (hi : ℝ) = max (max ((I.lo : ℝ) * (J.lo : ℝ)) ((I.lo : ℝ) * (J.hi : ℝ)))
        (max ((I.hi : ℝ) * (J.lo : ℝ)) ((I.hi : ℝ) * (J.hi : ℝ))) := by dsimp only [hi]; push_cast; rfl
    rw [hhi']
    by_cases hy0 : 0 ≤ Y
    · have hmax : X * Y ≤ (I.hi : ℝ) * Y := mul_le_mul_of_nonneg_right hx2 hy0
      by_cases hIhi : 0 ≤ (I.hi : ℝ)
      · exact le_trans hmax (le_trans (mul_le_mul_of_nonneg_left hy2 hIhi)
          (le_trans (le_max_right _ _) (le_max_right _ _)))
      · exact le_trans hmax (le_trans (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hIhi))
          (le_trans (le_max_left _ _) (le_max_right _ _)))
    · have hmax : X * Y ≤ (I.lo : ℝ) * Y := mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hy0)
      by_cases hIlo : 0 ≤ (I.lo : ℝ)
      · exact le_trans hmax (le_trans (mul_le_mul_of_nonneg_left hy2 hIlo)
          (le_trans (le_max_right _ _) (le_max_left _ _)))
      · exact le_trans hmax (le_trans (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hIlo))
          (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hdiv1 : S8 * Int.ediv lo S8 ≤ lo := by
    change S8 * (lo / S8) ≤ lo
    have he := Int.mul_ediv_add_emod lo S8
    have hm := Int.emod_nonneg lo (b := S8) (by norm_num [S8])
    linarith
  have hdiv2 : hi ≤ S8 * (-Int.ediv (-hi) S8) := by
    change hi ≤ S8 * (-((-hi) / S8))
    have he := Int.mul_ediv_add_emod (-hi) S8
    have hm := Int.emod_nonneg (-hi) (b := S8) (by norm_num [S8])
    linarith
  have hdiv1R : (100000000 : ℝ) * (Int.ediv lo S8 : ℝ) ≤ (lo : ℝ) := by
    have h := (Int.cast_le (R := ℝ)).mpr hdiv1
    rw [Int.cast_mul, show (S8 : ℝ) = 100000000 by norm_num [S8]] at h; exact h
  have hdiv2R : (hi : ℝ) ≤ (100000000 : ℝ) * ((-Int.ediv (-hi) S8 : ℤ) : ℝ) := by
    have h := (Int.cast_le (R := ℝ)).mpr hdiv2
    rw [Int.cast_mul, show (S8 : ℝ) = 100000000 by norm_num [S8]] at h; exact h
  have hXY : X * Y = 100000000 * (100000000 * (x * y)) := by dsimp only [X, Y]; ring
  constructor <;> nlinarith

lemma i8Zero_sound : (Iv8.mk 0 0).inR 0 := by unfold Iv8.inR; norm_num
lemma i8One_sound : (Iv8.mk S8 S8).inR 1 := by unfold Iv8.inR S8; norm_num
lemma i8NegOne_sound : (Iv8.mk (-S8) (-S8)).inR (-1) := by unfold Iv8.inR S8; norm_num

lemma ivP_sound {z : ℝ} (hzLo : (zStarLo : ℝ) ≤ z) (hzHi : z ≤ (zStarHi : ℝ))
    (i : Fin 10) (a : Fin 3) : (ivP i.val a.val).inR (gsdPt z i a) := by
  have hzLo0 : (0 : ℝ) < (zStarLo : ℝ) := by exact_mod_cast zStar_bounds.1
  have hz0 : 0 < z := lt_of_lt_of_le hzLo0 hzLo
  obtain ⟨hs2l, hs2h, hs2p, hrl, hrh, hrlp, _, _, _, _, _, _, _, _, _, _, _, _⟩ := env_sq_ok
  have hs2_lo : (s2Lo : ℝ) ≤ Real.sqrt 2 := sqrt_lo_le hs2p (by exact_mod_cast hs2l)
  have hs2_hi : Real.sqrt 2 ≤ (s2Hi : ℝ) := sqrt_le_hi (by norm_num [s2Hi]) (by exact_mod_cast hs2h)
  have hrho_lo : (rhoStarLo : ℝ) ≤ Real.sqrt (1 - z ^ 2) :=
    sqrt_lo_le hrlp (le_trans (by exact_mod_cast hrl : (rhoStarLo : ℝ) ^ 2 ≤ 1 - (zStarHi : ℝ) ^ 2) (by nlinarith))
  have hrho_hi : Real.sqrt (1 - z ^ 2) ≤ (rhoStarHi : ℝ) :=
    sqrt_le_hi (by norm_num [rhoStarHi]) (le_trans (by nlinarith) (by exact_mod_cast hrh : 1 - (zStarLo : ℝ) ^ 2 ≤ (rhoStarHi : ℝ) ^ 2))
  have hsc := iv_scalars_ok
  have h_ivZ : ivZ.inR z := by
    unfold Iv8.inR
    have h1 : (ivZ.lo : ℝ) / 100000000 ≤ (zStarLo : ℝ) := by exact_mod_cast hsc.1
    have h2 : (zStarHi : ℝ) ≤ (ivZ.hi : ℝ) / 100000000 := by exact_mod_cast hsc.2.1
    constructor <;> linarith
  have h_ivRho : ivRho.inR (Real.sqrt (1 - z ^ 2)) := by
    unfold Iv8.inR
    have h1 : (ivRho.lo : ℝ) / 100000000 ≤ (rhoStarLo : ℝ) := by exact_mod_cast hsc.2.2.1
    have h2 : (rhoStarHi : ℝ) ≤ (ivRho.hi : ℝ) / 100000000 := by exact_mod_cast hsc.2.2.2.1
    constructor <;> linarith
  have h_ivS : ivS.inR (Real.sqrt (1 - z ^ 2) * Real.sqrt 2 / 2) := by
    unfold Iv8.inR
    have h1 : (ivS.lo : ℝ) / 100000000 ≤ (rhoStarLo : ℝ) / (s2Hi : ℝ) := by exact_mod_cast hsc.2.2.2.2.1
    have h2 : (rhoStarHi : ℝ) / (s2Lo : ℝ) ≤ (ivS.hi : ℝ) / 100000000 := by exact_mod_cast hsc.2.2.2.2.2.1
    have hrew : Real.sqrt (1 - z ^ 2) * Real.sqrt 2 / 2 = Real.sqrt (1 - z ^ 2) / Real.sqrt 2 := by
      rw [eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc Real.sqrt (1 - z ^ 2) * Real.sqrt 2 / 2 * Real.sqrt 2
          = Real.sqrt (1 - z ^ 2) * (Real.sqrt 2 * Real.sqrt 2) / 2 := by ring
        _ = Real.sqrt (1 - z ^ 2) := by rw [hs2]; ring
    rw [hrew]
    have hm1 : (rhoStarLo : ℝ) / (s2Hi : ℝ) ≤ Real.sqrt (1 - z ^ 2) / Real.sqrt 2 :=
      div_le_div₀ (Real.sqrt_nonneg _) hrho_lo (Real.sqrt_pos.mpr (by norm_num)) hs2_hi
    have hm2 : Real.sqrt (1 - z ^ 2) / Real.sqrt 2 ≤ (rhoStarHi : ℝ) / (s2Lo : ℝ) :=
      div_le_div₀ (by norm_num [rhoStarHi]) hrho_hi (by exact_mod_cast hs2p) hs2_lo
    constructor <;> linarith
  fin_cases i <;> fin_cases a <;>
    simp only [ivP, gsdPt]
  · exact h_ivS
  · exact h_ivS
  · exact h_ivZ
  · exact i8Neg_sound h_ivS
  · exact h_ivS
  · exact h_ivZ
  · exact i8Neg_sound h_ivS
  · exact i8Neg_sound h_ivS
  · exact h_ivZ
  · exact h_ivS
  · exact i8Neg_sound h_ivS
  · exact h_ivZ
  · exact h_ivRho
  · exact i8Zero_sound
  · exact i8Neg_sound h_ivZ
  · exact i8Zero_sound
  · exact h_ivRho
  · exact i8Neg_sound h_ivZ
  · exact i8Neg_sound h_ivRho
  · exact i8Zero_sound
  · exact i8Neg_sound h_ivZ
  · exact i8Zero_sound
  · exact i8Neg_sound h_ivRho
  · exact i8Neg_sound h_ivZ
  · exact i8Zero_sound
  · exact i8Zero_sound
  · exact i8One_sound
  · exact i8Zero_sound
  · exact i8Zero_sound
  · exact i8NegOne_sound

/-- Exact shifted Bregman curvature coefficient `(99/100) * (3/2) * phi (nuOf10 k z - 1/200)^5`. -/
noncomputable def ac5Val (z : ℝ) (k : ℕ) : ℝ :=
  (99 / 100 : ℝ) * ((3 / 2 : ℝ) * phi (nuOf10 k z - 1 / 200) ^ 5)

/-- Exact `30`-vector coordinate `d (p/3) (p%3)`. -/
def vec30 (d : Fin 10 → R3) (p : Fin 30) : ℝ :=
  d ⟨p.val / 3, by omega⟩ ⟨p.val % 3, by omega⟩

private noncomputable def rotVecReal (z : ℝ) (a b : Fin 3) (p : Fin 30) : ℝ :=
  let i : Fin 10 := ⟨p.val / 3, by omega⟩
  let c : Fin 3 := ⟨p.val % 3, by omega⟩
  if c = b then gsdPt z i a else if c = a then -gsdPt z i b else 0

/-- Exact `30 × 30` penalized Bregman-Young Hessian entry `H_true z p q`. -/
noncomputable def H_true (z : ℝ) (p q : Fin 30) : ℝ :=
  let i : Fin 10 := ⟨p.val / 3, by omega⟩
  let a : Fin 3 := ⟨p.val % 3, by omega⟩
  let j : Fin 10 := ⟨q.val / 3, by omega⟩
  let b : Fin 3 := ⟨q.val % 3, by omega⟩
  let diagLam := if p = q then -(lamOf z i / 2) else 0
  let offPhi := if i ≠ j ∧ a = b then phiVal z (nodeOf10 i.val j.val) ^ 3 / 2 else 0
  let bregDiag :=
    if i = j then
      ∑ k : Fin 10, if k = i then 0 else ac5Val z (nodeOf10 i.val k.val) * (gsdPt z k a * gsdPt z k b)
    else
      ac5Val z (nodeOf10 i.val j.val) * (gsdPt z j a * gsdPt z i b)
  let normPen := if i = j then 10 * (gsdPt z i a * gsdPt z i b) else 0
  let rot01 := 5 * (rotVecReal z 0 1 p * rotVecReal z 0 1 q)
  let rot02 := 5 * (rotVecReal z 0 2 p * rotVecReal z 0 2 q)
  let rot12 := 5 * (rotVecReal z 1 2 p * rotVecReal z 1 2 q)
  ((diagLam + offPhi) + (bregDiag + normPen)) + ((rot01 + rot02) + rot12)

/-- Exact penalized Bregman-Young quadratic form in vector form. -/
noncomputable def Q_pen (z : ℝ) (d : Fin 10 → R3) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin 10, lamOf z i * ‖d i‖ ^ 2
  + ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, phiVal z (nodeOf10 i.val j.val) ^ 3 * ⟪d i, d j⟫
  + ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, ac5Val z (nodeOf10 i.val j.val) *
      (⟪gsdPt z i, d j⟫ + ⟪d i, gsdPt z j⟫) ^ 2
  + 10 * ∑ i : Fin 10, ⟪gsdPt z i, d i⟫ ^ 2
  + 5 * ((∑ i : Fin 10, (gsdPt z i 0 * d i 1 - gsdPt z i 1 * d i 0)) ^ 2
       + (∑ i : Fin 10, (gsdPt z i 0 * d i 2 - gsdPt z i 2 * d i 0)) ^ 2
       + (∑ i : Fin 10, (gsdPt z i 1 * d i 2 - gsdPt z i 2 * d i 1)) ^ 2)

private lemma sum30_eq_sum10_3 (f : Fin 10 → Fin 3 → ℝ) :
    ∑ p : Fin 30, f ⟨p.val / 3, by omega⟩ ⟨p.val % 3, by omega⟩ = ∑ i : Fin 10, ∑ a : Fin 3, f i a := by
  let e : Fin 30 ≃ Fin 10 × Fin 3 :=
    { toFun := fun p => (⟨p.val / 3, by omega⟩, ⟨p.val % 3, by omega⟩)
      invFun := fun ia => ⟨3 * ia.1.val + ia.2.val, by omega⟩
      left_inv := fun p => Fin.ext (by dsimp; omega)
      right_inv := fun ⟨i, a⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)) }
  rw [← Finset.sum_product']
  exact Equiv.sum_comp e (fun ia : Fin 10 × Fin 3 => f ia.1 ia.2)

private lemma sum30_vec30_sq (d : Fin 10 → R3) :
    ∑ p : Fin 30, vec30 d p ^ 2 = ∑ i : Fin 10, ‖d i‖ ^ 2 := by
  have h := sum30_eq_sum10_3 (fun i a => d i a ^ 2)
  rw [show (∑ p : Fin 30, vec30 d p ^ 2) = ∑ p : Fin 30, d ⟨p.val / 3, by omega⟩ ⟨p.val % 3, by omega⟩ ^ 2 from rfl, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_sq_R3_expand, Fin.sum_univ_three]

private lemma Q_pen_eq_quad30 (z : ℝ) (d : Fin 10 → R3) :
    Q_pen z d = ∑ p : Fin 30, ∑ q : Fin 30, H_true z p q * vec30 d p * vec30 d q := by
  have hsum_split : ∀ (A B : Fin 30 → Fin 30 → ℝ),
      ∑ p : Fin 30, ∑ q : Fin 30, (A p q + B p q) * vec30 d p * vec30 d q =
        (∑ p : Fin 30, ∑ q : Fin 30, A p q * vec30 d p * vec30 d q) +
        (∑ p : Fin 30, ∑ q : Fin 30, B p q * vec30 d p * vec30 d q) := by
    intro A B; simp_rw [add_mul, Finset.sum_add_distrib]
  -- Piece 1: diagLam
  have hP1 : ∑ p : Fin 30, ∑ q : Fin 30,
      (if p = q then -(lamOf z ⟨p.val / 3, by omega⟩ / 2) else 0) * vec30 d p * vec30 d q =
      -(1 / 2 : ℝ) * ∑ i : Fin 10, lamOf z i * ‖d i‖ ^ 2 := by
    have h1 : ∀ p : Fin 30, ∑ q : Fin 30,
        (if p = q then -(lamOf z ⟨p.val / 3, by omega⟩ / 2) else 0) * vec30 d p * vec30 d q =
        -(lamOf z ⟨p.val / 3, by omega⟩ / 2) * vec30 d p ^ 2 := by
      intro p
      rw [Finset.sum_eq_single p]
      · simp [sq]; ring
      · intro q _ hqp; simp [Ne.symm hqp]
      · intro h; exact absurd (Finset.mem_univ p) h
    simp_rw [h1]
    have hstep1 := sum30_eq_sum10_3 (fun i a => -(lamOf z i / 2) * d i a ^ 2)
    rw [show (∑ p : Fin 30, -(lamOf z ⟨p.val / 3, by omega⟩ / 2) * vec30 d p ^ 2) =
        ∑ p : Fin 30, (-(lamOf z ⟨p.val / 3, by omega⟩ / 2) * d ⟨p.val / 3, by omega⟩ ⟨p.val % 3, by omega⟩ ^ 2) from rfl,
      hstep1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_sq_R3_expand, Fin.sum_univ_three]; ring
  -- Piece 2: offPhi
  have hP2 : ∑ p : Fin 30, ∑ q : Fin 30,
      (if (⟨p.val / 3, by omega⟩ : Fin 10) ≠ ⟨q.val / 3, by omega⟩ ∧
          (⟨p.val % 3, by omega⟩ : Fin 3) = ⟨q.val % 3, by omega⟩
       then phiVal z (nodeOf10 (p.val / 3) (q.val / 3)) ^ 3 / 2 else 0) * vec30 d p * vec30 d q =
      ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, phiVal z (nodeOf10 i.val j.val) ^ 3 * ⟪d i, d j⟫ := by
    have h2 : ∑ p : Fin 30, ∑ q : Fin 30,
        (if (⟨p.val / 3, by omega⟩ : Fin 10) ≠ ⟨q.val / 3, by omega⟩ ∧
            (⟨p.val % 3, by omega⟩ : Fin 3) = ⟨q.val % 3, by omega⟩
         then phiVal z (nodeOf10 (p.val / 3) (q.val / 3)) ^ 3 / 2 else 0) * vec30 d p * vec30 d q =
        ∑ i : Fin 10, ∑ a : Fin 3, ∑ j : Fin 10, ∑ b : Fin 3,
          (if i ≠ j ∧ a = b then phiVal z (nodeOf10 i.val j.val) ^ 3 / 2 else 0) * d i a * d j b := by
      have hinner : ∀ p : Fin 30, ∑ q : Fin 30,
          (if (⟨p.val / 3, by omega⟩ : Fin 10) ≠ ⟨q.val / 3, by omega⟩ ∧
              (⟨p.val % 3, by omega⟩ : Fin 3) = ⟨q.val % 3, by omega⟩
           then phiVal z (nodeOf10 (p.val / 3) (q.val / 3)) ^ 3 / 2 else 0) * vec30 d p * vec30 d q =
          ∑ j : Fin 10, ∑ b : Fin 3,
            (if (⟨p.val / 3, by omega⟩ : Fin 10) ≠ j ∧ (⟨p.val % 3, by omega⟩ : Fin 3) = b
             then phiVal z (nodeOf10 (p.val / 3) j.val) ^ 3 / 2 else 0) * vec30 d p * d j b :=
        fun p => sum30_eq_sum10_3 (fun j b =>
          (if (⟨p.val / 3, by omega⟩ : Fin 10) ≠ j ∧ (⟨p.val % 3, by omega⟩ : Fin 3) = b
           then phiVal z (nodeOf10 (p.val / 3) j.val) ^ 3 / 2 else 0) * vec30 d p * d j b)
      simp_rw [hinner]
      exact sum30_eq_sum10_3 (fun i a => ∑ j : Fin 10, ∑ b : Fin 3,
        (if i ≠ j ∧ a = b then phiVal z (nodeOf10 i.val j.val) ^ 3 / 2 else 0) * d i a * d j b)
    rw [h2]
    have hcol : ∀ i : Fin 10, ∑ a : Fin 3, ∑ j : Fin 10, ∑ b : Fin 3,
        (if i ≠ j ∧ a = b then phiVal z (nodeOf10 i.val j.val) ^ 3 / 2 else 0) * d i a * d j b =
        ∑ j : Fin 10, if i ≠ j then (phiVal z (nodeOf10 i.val j.val) ^ 3 / 2) * ⟪d i, d j⟫ else 0 := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp only [ne_eq, hij, not_false_eq_true, true_and, ↓reduceIte]
        have hb : ∀ a : Fin 3, ∑ b : Fin 3,
            (if a = b then phiVal z (nodeOf10 i.val j.val) ^ 3 / 2 else 0) * d i a * d j b =
            (phiVal z (nodeOf10 i.val j.val) ^ 3 / 2) * (d i a * d j a) := by
          intro a
          rw [Finset.sum_eq_single a]
          · simp; ring
          · intro b _ hba; simp [Ne.symm hba]
          · intro h; exact absurd (Finset.mem_univ a) h
        simp_rw [hb, ← Finset.mul_sum]
        congr 1
        rw [inner_R3_expand, Fin.sum_univ_three]
    simp_rw [hcol]
    have hsym : ∀ i j : Fin 10,
        (phiVal z (nodeOf10 i.val j.val) ^ 3 / 2) * ⟪d i, d j⟫ =
        (phiVal z (nodeOf10 j.val i.val) ^ 3 / 2) * ⟪d j, d i⟫ := fun i j => by
      rw [nodeOf10_symm_fin i j, real_inner_comm]
    have hsp : ∀ i j : Fin 10,
        (if i ≠ j then (phiVal z (nodeOf10 i.val j.val) ^ 3 / 2) * ⟪d i, d j⟫ else 0) =
        (if i < j then (phiVal z (nodeOf10 i.val j.val) ^ 3 / 2) * ⟪d i, d j⟫ else 0) +
        (if j < i then (phiVal z (nodeOf10 i.val j.val) ^ 3 / 2) * ⟪d i, d j⟫ else 0) := by
      intro i j; rcases lt_trichotomy i j with h | rfl | h
      · simp [h, ne_of_lt h, not_lt.mpr h.le]
      · simp
      · simp [h, ne_of_gt h, not_lt.mpr h.le]
    trans (∑ i : Fin 10, ∑ j : Fin 10,
      ((if i < j then (phiVal z (nodeOf10 i.val j.val) ^ 3 / 2) * ⟪d i, d j⟫ else 0) +
       (if j < i then (phiVal z (nodeOf10 i.val j.val) ^ 3 / 2) * ⟪d i, d j⟫ else 0)))
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsp i j
    · simp_rw [Finset.sum_add_distrib]
      have hU : ∑ i : Fin 10, ∑ j : Fin 10,
          (if i < j then (phiVal z (nodeOf10 i.val j.val) ^ 3 / 2) * ⟪d i, d j⟫ else 0) =
          ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, (phiVal z (nodeOf10 i.val j.val) ^ 3 / 2) * ⟪d i, d j⟫ :=
        Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter]; congr 1; ext j; simp
      have hL : ∑ i : Fin 10, ∑ j : Fin 10,
          (if j < i then (phiVal z (nodeOf10 i.val j.val) ^ 3 / 2) * ⟪d i, d j⟫ else 0) =
          ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, (phiVal z (nodeOf10 i.val j.val) ^ 3 / 2) * ⟪d i, d j⟫ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        have heq : Finset.univ.filter (fun j : Fin 10 => i < j) = Finset.Ioi i := by ext j; simp
        rw [heq]
        exact Finset.sum_congr rfl fun j _ => hsym j i
      rw [hU, hL, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
  -- Piece 3: bregDiag
  have hP3 : ∑ p : Fin 30, ∑ q : Fin 30,
      (if (⟨p.val / 3, by omega⟩ : Fin 10) = ⟨q.val / 3, by omega⟩ then
        ∑ k : Fin 10, if k = ⟨p.val / 3, by omega⟩ then 0
          else ac5Val z (nodeOf10 (p.val / 3) k.val) *
            (gsdPt z k ⟨p.val % 3, by omega⟩ * gsdPt z k ⟨q.val % 3, by omega⟩)
       else
        ac5Val z (nodeOf10 (p.val / 3) (q.val / 3)) *
          (gsdPt z ⟨q.val / 3, by omega⟩ ⟨p.val % 3, by omega⟩ *
           gsdPt z ⟨p.val / 3, by omega⟩ ⟨q.val % 3, by omega⟩)) * vec30 d p * vec30 d q =
      ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, ac5Val z (nodeOf10 i.val j.val) *
        (⟪gsdPt z i, d j⟫ + ⟪d i, gsdPt z j⟫) ^ 2 := by
    have h2 : ∑ p : Fin 30, ∑ q : Fin 30,
        (if (⟨p.val / 3, by omega⟩ : Fin 10) = ⟨q.val / 3, by omega⟩ then
          ∑ k : Fin 10, if k = ⟨p.val / 3, by omega⟩ then 0
            else ac5Val z (nodeOf10 (p.val / 3) k.val) *
              (gsdPt z k ⟨p.val % 3, by omega⟩ * gsdPt z k ⟨q.val % 3, by omega⟩)
         else
          ac5Val z (nodeOf10 (p.val / 3) (q.val / 3)) *
            (gsdPt z ⟨q.val / 3, by omega⟩ ⟨p.val % 3, by omega⟩ *
             gsdPt z ⟨p.val / 3, by omega⟩ ⟨q.val % 3, by omega⟩)) * vec30 d p * vec30 d q =
        ∑ i : Fin 10, ∑ a : Fin 3, ∑ j : Fin 10, ∑ b : Fin 3,
          (if i = j then
            ∑ k : Fin 10, if k = i then 0 else ac5Val z (nodeOf10 i.val k.val) * (gsdPt z k a * gsdPt z k b)
           else
            ac5Val z (nodeOf10 i.val j.val) * (gsdPt z j a * gsdPt z i b)) * d i a * d j b := by
      have hinner : ∀ p : Fin 30,
          ∑ q : Fin 30,
            (if (⟨p.val / 3, by omega⟩ : Fin 10) = ⟨q.val / 3, by omega⟩ then
              ∑ k : Fin 10, if k = ⟨p.val / 3, by omega⟩ then 0
                else ac5Val z (nodeOf10 (p.val / 3) k.val) *
                  (gsdPt z k ⟨p.val % 3, by omega⟩ * gsdPt z k ⟨q.val % 3, by omega⟩)
             else
              ac5Val z (nodeOf10 (p.val / 3) (q.val / 3)) *
                (gsdPt z ⟨q.val / 3, by omega⟩ ⟨p.val % 3, by omega⟩ *
                 gsdPt z ⟨p.val / 3, by omega⟩ ⟨q.val % 3, by omega⟩)) * vec30 d p * vec30 d q =
          ∑ j : Fin 10, ∑ b : Fin 3,
            (if (⟨p.val / 3, by omega⟩ : Fin 10) = j then
              ∑ k : Fin 10, if k = ⟨p.val / 3, by omega⟩ then 0
                else ac5Val z (nodeOf10 (p.val / 3) k.val) *
                  (gsdPt z k ⟨p.val % 3, by omega⟩ * gsdPt z k b)
             else
              ac5Val z (nodeOf10 (p.val / 3) j.val) *
                (gsdPt z j ⟨p.val % 3, by omega⟩ *
                 gsdPt z ⟨p.val / 3, by omega⟩ b)) * vec30 d p * d j b :=
        fun p => sum30_eq_sum10_3 (fun j b =>
          (if (⟨p.val / 3, by omega⟩ : Fin 10) = j then
            ∑ k : Fin 10, if k = ⟨p.val / 3, by omega⟩ then 0
              else ac5Val z (nodeOf10 (p.val / 3) k.val) *
                (gsdPt z k ⟨p.val % 3, by omega⟩ * gsdPt z k b)
           else
            ac5Val z (nodeOf10 (p.val / 3) j.val) *
              (gsdPt z j ⟨p.val % 3, by omega⟩ *
               gsdPt z ⟨p.val / 3, by omega⟩ b)) * vec30 d p * d j b)
      simp_rw [hinner]
      exact sum30_eq_sum10_3 (fun i a => ∑ j : Fin 10, ∑ b : Fin 3,
        (if i = j then
          ∑ k : Fin 10, if k = i then 0 else ac5Val z (nodeOf10 i.val k.val) * (gsdPt z k a * gsdPt z k b)
         else
          ac5Val z (nodeOf10 i.val j.val) * (gsdPt z j a * gsdPt z i b)) * d i a * d j b)
    rw [h2]
    have hreord : ∀ i : Fin 10, ∑ a : Fin 3, ∑ j : Fin 10, ∑ b : Fin 3,
        (if i = j then
          ∑ k : Fin 10, if k = i then 0 else ac5Val z (nodeOf10 i.val k.val) * (gsdPt z k a * gsdPt z k b)
         else
          ac5Val z (nodeOf10 i.val j.val) * (gsdPt z j a * gsdPt z i b)) * d i a * d j b =
        (∑ k : Fin 10, if k = i then 0 else ac5Val z (nodeOf10 i.val k.val) * ⟪gsdPt z k, d i⟫ ^ 2) +
        (∑ j : Fin 10, if j = i then 0 else ac5Val z (nodeOf10 i.val j.val) * (⟪gsdPt z j, d i⟫ * ⟪gsdPt z i, d j⟫)) := by
      intro i
      rw [Finset.sum_comm]
      have hpair_j : ∀ j : Fin 10, ∑ a : Fin 3, ∑ b : Fin 3,
          (if i = j then
            ∑ k : Fin 10, if k = i then 0 else ac5Val z (nodeOf10 i.val k.val) * (gsdPt z k a * gsdPt z k b)
           else
            ac5Val z (nodeOf10 i.val j.val) * (gsdPt z j a * gsdPt z i b)) * d i a * d j b =
          if j = i then
            ∑ k : Fin 10, if k = i then 0 else ac5Val z (nodeOf10 i.val k.val) * ⟪gsdPt z k, d i⟫ ^ 2
          else
            ac5Val z (nodeOf10 i.val j.val) * (⟪gsdPt z j, d i⟫ * ⟪gsdPt z i, d j⟫) := by
        intro j
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]; conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hkj : k = j
          · simp [hkj]
          · simp only [hkj, ↓reduceIte, inner_R3_expand, Fin.sum_univ_three]; ring
        · have hij : i ≠ j := Ne.symm hji
          simp only [hij, hji, ↓reduceIte, inner_R3_expand, Fin.sum_univ_three]; ring
      simp_rw [hpair_j]
      have hsplit_j : ∀ j : Fin 10,
          (if j = i then
            ∑ k : Fin 10, if k = i then 0 else ac5Val z (nodeOf10 i.val k.val) * ⟪gsdPt z k, d i⟫ ^ 2
           else ac5Val z (nodeOf10 i.val j.val) * (⟪gsdPt z j, d i⟫ * ⟪gsdPt z i, d j⟫)) =
          (if j = i then
            ∑ k : Fin 10, if k = i then 0 else ac5Val z (nodeOf10 i.val k.val) * ⟪gsdPt z k, d i⟫ ^ 2 else 0) +
          (if j = i then 0 else ac5Val z (nodeOf10 i.val j.val) * (⟪gsdPt z j, d i⟫ * ⟪gsdPt z i, d j⟫)) := by
        intro j; split_ifs <;> ring
      trans (∑ j : Fin 10,
        ((if j = i then
          ∑ k : Fin 10, if k = i then 0 else ac5Val z (nodeOf10 i.val k.val) * ⟪gsdPt z k, d i⟫ ^ 2 else 0) +
         (if j = i then 0 else ac5Val z (nodeOf10 i.val j.val) * (⟪gsdPt z j, d i⟫ * ⟪gsdPt z i, d j⟫))))
      · exact Finset.sum_congr rfl fun j _ => hsplit_j j
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    simp_rw [hreord, Finset.sum_add_distrib]
    rw [← Finset.sum_add_distrib]
    have hcomb : ∀ i : Fin 10,
        (∑ k : Fin 10, if k = i then 0 else ac5Val z (nodeOf10 i.val k.val) * ⟪gsdPt z k, d i⟫ ^ 2) +
        (∑ j : Fin 10, if j = i then 0 else ac5Val z (nodeOf10 i.val j.val) * (⟪gsdPt z j, d i⟫ * ⟪gsdPt z i, d j⟫)) =
        ∑ j : Fin 10, if i ≠ j then
          ac5Val z (nodeOf10 i.val j.val) * (⟪gsdPt z j, d i⟫ ^ 2 + ⟪gsdPt z j, d i⟫ * ⟪gsdPt z i, d j⟫) else 0 := by
      intro i
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp only [hji, hij, ne_eq, not_false_eq_true, ↓reduceIte]; ring
    simp_rw [hcomb]
    have hsp : ∀ i j : Fin 10,
        (if i ≠ j then ac5Val z (nodeOf10 i.val j.val) * (⟪gsdPt z j, d i⟫ ^ 2 + ⟪gsdPt z j, d i⟫ * ⟪gsdPt z i, d j⟫) else 0) =
        (if i < j then ac5Val z (nodeOf10 i.val j.val) * (⟪gsdPt z j, d i⟫ ^ 2 + ⟪gsdPt z j, d i⟫ * ⟪gsdPt z i, d j⟫) else 0) +
        (if j < i then ac5Val z (nodeOf10 i.val j.val) * (⟪gsdPt z j, d i⟫ ^ 2 + ⟪gsdPt z j, d i⟫ * ⟪gsdPt z i, d j⟫) else 0) := by
      intro i j; rcases lt_trichotomy i j with h | rfl | h
      · simp [h, ne_of_lt h, not_lt.mpr h.le]
      · simp
      · simp [h, ne_of_gt h, not_lt.mpr h.le]
    trans (∑ i : Fin 10, ∑ j : Fin 10,
      ((if i < j then ac5Val z (nodeOf10 i.val j.val) * (⟪gsdPt z j, d i⟫ ^ 2 + ⟪gsdPt z j, d i⟫ * ⟪gsdPt z i, d j⟫) else 0) +
       (if j < i then ac5Val z (nodeOf10 i.val j.val) * (⟪gsdPt z j, d i⟫ ^ 2 + ⟪gsdPt z j, d i⟫ * ⟪gsdPt z i, d j⟫) else 0)))
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsp i j
    · simp_rw [Finset.sum_add_distrib]
      have hU : ∑ i : Fin 10, ∑ j : Fin 10,
          (if i < j then ac5Val z (nodeOf10 i.val j.val) * (⟪gsdPt z j, d i⟫ ^ 2 + ⟪gsdPt z j, d i⟫ * ⟪gsdPt z i, d j⟫) else 0) =
          ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i,
            ac5Val z (nodeOf10 i.val j.val) * (⟪gsdPt z j, d i⟫ ^ 2 + ⟪gsdPt z j, d i⟫ * ⟪gsdPt z i, d j⟫) :=
        Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter]; congr 1; ext j; simp
      have hL : ∑ i : Fin 10, ∑ j : Fin 10,
          (if j < i then ac5Val z (nodeOf10 i.val j.val) * (⟪gsdPt z j, d i⟫ ^ 2 + ⟪gsdPt z j, d i⟫ * ⟪gsdPt z i, d j⟫) else 0) =
          ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i,
            ac5Val z (nodeOf10 i.val j.val) * (⟪gsdPt z i, d j⟫ ^ 2 + ⟪gsdPt z i, d j⟫ * ⟪gsdPt z j, d i⟫) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        have heq : Finset.univ.filter (fun j : Fin 10 => i < j) = Finset.Ioi i := by ext j; simp
        rw [heq]
        exact Finset.sum_congr rfl fun j _ => by rw [nodeOf10_symm_fin j i]
      rw [hU, hL, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (d i) (gsdPt z j)]; ring
  -- Piece 4: normPen
  have hP4 : ∑ p : Fin 30, ∑ q : Fin 30,
      (if (⟨p.val / 3, by omega⟩ : Fin 10) = ⟨q.val / 3, by omega⟩
       then 10 * (gsdPt z ⟨p.val / 3, by omega⟩ ⟨p.val % 3, by omega⟩ *
                  gsdPt z ⟨p.val / 3, by omega⟩ ⟨q.val % 3, by omega⟩) else 0) * vec30 d p * vec30 d q =
      10 * ∑ i : Fin 10, ⟪gsdPt z i, d i⟫ ^ 2 := by
    have h2 : ∑ p : Fin 30, ∑ q : Fin 30,
        (if (⟨p.val / 3, by omega⟩ : Fin 10) = ⟨q.val / 3, by omega⟩
         then 10 * (gsdPt z ⟨p.val / 3, by omega⟩ ⟨p.val % 3, by omega⟩ *
                    gsdPt z ⟨p.val / 3, by omega⟩ ⟨q.val % 3, by omega⟩) else 0) * vec30 d p * vec30 d q =
        ∑ i : Fin 10, ∑ a : Fin 3, ∑ j : Fin 10, ∑ b : Fin 3,
          (if i = j then 10 * (gsdPt z i a * gsdPt z i b) else 0) * d i a * d j b := by
      have hinner : ∀ p : Fin 30,
          ∑ q : Fin 30,
            (if (⟨p.val / 3, by omega⟩ : Fin 10) = ⟨q.val / 3, by omega⟩
             then 10 * (gsdPt z ⟨p.val / 3, by omega⟩ ⟨p.val % 3, by omega⟩ *
                        gsdPt z ⟨p.val / 3, by omega⟩ ⟨q.val % 3, by omega⟩) else 0) * vec30 d p * vec30 d q =
          ∑ j : Fin 10, ∑ b : Fin 3,
            (if (⟨p.val / 3, by omega⟩ : Fin 10) = j
             then 10 * (gsdPt z ⟨p.val / 3, by omega⟩ ⟨p.val % 3, by omega⟩ *
                        gsdPt z ⟨p.val / 3, by omega⟩ b) else 0) * vec30 d p * d j b :=
        fun p => sum30_eq_sum10_3 (fun j b =>
          (if (⟨p.val / 3, by omega⟩ : Fin 10) = j
           then 10 * (gsdPt z ⟨p.val / 3, by omega⟩ ⟨p.val % 3, by omega⟩ *
                      gsdPt z ⟨p.val / 3, by omega⟩ b) else 0) * vec30 d p * d j b)
      simp_rw [hinner]
      exact sum30_eq_sum10_3 (fun i a => ∑ j : Fin 10, ∑ b : Fin 3,
        (if i = j then 10 * (gsdPt z i a * gsdPt z i b) else 0) * d i a * d j b)
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp only [↓reduceIte, inner_R3_expand, Fin.sum_univ_three]; ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  -- Piece 5: rotPen
  have hRot : ∀ a b : Fin 3, a ≠ b →
      ∑ p : Fin 30, ∑ q : Fin 30, (5 * (rotVecReal z a b p * rotVecReal z a b q)) * vec30 d p * vec30 d q =
        5 * (∑ i : Fin 10, (gsdPt z i a * d i b - gsdPt z i b * d i a)) ^ 2 := by
    intro a b hab
    have hfac : ∑ p : Fin 30, ∑ q : Fin 30,
        (5 * (rotVecReal z a b p * rotVecReal z a b q)) * vec30 d p * vec30 d q =
        5 * (∑ p : Fin 30, rotVecReal z a b p * vec30 d p) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [hfac]; congr 2
    have hrot_sum := sum30_eq_sum10_3 (fun i c =>
      (if c = b then gsdPt z i a else if c = a then -gsdPt z i b else 0) * d i c)
    rw [show (∑ p : Fin 30, rotVecReal z a b p * vec30 d p) =
        ∑ p : Fin 30, (if (⟨p.val % 3, by omega⟩ : Fin 3) = b then gsdPt z ⟨p.val / 3, by omega⟩ a
                       else if (⟨p.val % 3, by omega⟩ : Fin 3) = a then -gsdPt z ⟨p.val / 3, by omega⟩ b
                       else 0) * d ⟨p.val / 3, by omega⟩ ⟨p.val % 3, by omega⟩ from rfl,
      hrot_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases a <;> fin_cases b <;> first | (exact absurd rfl hab) | (simp [Fin.sum_univ_three]; ring)
  unfold H_true
  simp_rw [hsum_split]
  rw [hP1, hP2, hP3, hP4, hRot 0 1 (by decide), hRot 0 2 (by decide), hRot 1 2 (by decide)]
  unfold Q_pen
  ring

private lemma ivHentry_sound {z : ℝ} (hzLo : (zStarLo : ℝ) ≤ z) (hzHi : z ≤ (zStarHi : ℝ))
    (p q : Fin 30) : (ivHentry p.val q.val).inR (H_true z p q) := by
  have hzLo0 : (0 : ℝ) < (zStarLo : ℝ) := by exact_mod_cast zStar_bounds.1
  have hz0 : 0 < z := lt_of_lt_of_le hzLo0 hzLo
  have hzlt1 : z < 1 := lt_of_le_of_lt hzHi (by exact_mod_cast zStar_bounds.2.2)
  obtain ⟨hs2l, hs2h, hs2p, hrl, hrh, hrlp, hr1l, hr1h, hr1p, hr3l, hr3h, hr3p,
          hr5l, hr5h, hr5p, hr6l, hr6h, hr6p⟩ := env_sq_ok
  obtain ⟨h0l, h0h, h0p, h1l, h1h, h1p, h2l, h2h, h2p, h3l, h3h, h3p,
          h4l, h4h, h4p, h5l, h5h, h5p, h6l, h6h, h6p⟩ := sr_sq_ok
  have hs2_lo : (s2Lo : ℝ) ≤ Real.sqrt 2 := sqrt_lo_le hs2p (by exact_mod_cast hs2l)
  have hs2_hi : Real.sqrt 2 ≤ (s2Hi : ℝ) := sqrt_le_hi (by norm_num [s2Hi]) (by exact_mod_cast hs2h)
  have hrho_lo : (rhoStarLo : ℝ) ≤ Real.sqrt (1 - z ^ 2) :=
    sqrt_lo_le hrlp (le_trans (by exact_mod_cast hrl : (rhoStarLo : ℝ) ^ 2 ≤ 1 - (zStarHi : ℝ) ^ 2) (by nlinarith))
  have hrho_hi : Real.sqrt (1 - z ^ 2) ≤ (rhoStarHi : ℝ) :=
    sqrt_le_hi (by norm_num [rhoStarHi]) (le_trans (by nlinarith) (by exact_mod_cast hrh : 1 - (zStarLo : ℝ) ^ 2 ≤ (rhoStarHi : ℝ) ^ 2))
  have h1mz_lo : (0 : ℝ) ≤ 1 - (zStarHi : ℝ) ^ 2 := by norm_num [zStarHi]
  have hprod_lo : (1 - (zStarHi : ℝ) ^ 2) * (s2Lo : ℝ) ≤ (1 - z ^ 2) * Real.sqrt 2 :=
    mul_le_mul (by nlinarith) hs2_lo (by exact_mod_cast hs2p.le) (by nlinarith)
  have hprod_hi : (1 - z ^ 2) * Real.sqrt 2 ≤ (1 - (zStarLo : ℝ) ^ 2) * (s2Hi : ℝ) :=
    mul_le_mul (by nlinarith) hs2_hi (Real.sqrt_nonneg 2) (by nlinarith)
  have hr1_lo : (r1Lo : ℝ) ≤ Real.sqrt (2 + 2 * z ^ 2 + (1 - z ^ 2) * Real.sqrt 2) :=
    sqrt_lo_le hr1p (le_trans (by exact_mod_cast hr1l : (r1Lo : ℝ) ^ 2 ≤ 2 + 2 * (zStarLo : ℝ) ^ 2 + (1 - (zStarHi : ℝ) ^ 2) * (s2Lo : ℝ)) (by nlinarith))
  have hr1_hi : Real.sqrt (2 + 2 * z ^ 2 + (1 - z ^ 2) * Real.sqrt 2) ≤ (r1Hi : ℝ) :=
    sqrt_le_hi (by norm_num [r1Hi]) (le_trans (by nlinarith) (by exact_mod_cast hr1h : 2 + 2 * (zStarHi : ℝ) ^ 2 + (1 - (zStarLo : ℝ) ^ 2) * (s2Hi : ℝ) ≤ (r1Hi : ℝ) ^ 2))
  have hr3_lo : (r3Lo : ℝ) ≤ Real.sqrt (2 + 2 * z) :=
    sqrt_lo_le hr3p (le_trans (by exact_mod_cast hr3l : (r3Lo : ℝ) ^ 2 ≤ 2 + 2 * (zStarLo : ℝ)) (by linarith))
  have hr3_hi : Real.sqrt (2 + 2 * z) ≤ (r3Hi : ℝ) :=
    sqrt_le_hi (by norm_num [r3Hi]) (le_trans (by linarith) (by exact_mod_cast hr3h : 2 + 2 * (zStarHi : ℝ) ≤ (r3Hi : ℝ) ^ 2))
  have hr5_lo : (r5Lo : ℝ) ≤ Real.sqrt (2 + 2 * z ^ 2 - (1 - z ^ 2) * Real.sqrt 2) :=
    sqrt_lo_le hr5p (le_trans (by exact_mod_cast hr5l : (r5Lo : ℝ) ^ 2 ≤ 2 + 2 * (zStarLo : ℝ) ^ 2 - (1 - (zStarLo : ℝ) ^ 2) * (s2Hi : ℝ)) (by nlinarith))
  have hr5_hi : Real.sqrt (2 + 2 * z ^ 2 - (1 - z ^ 2) * Real.sqrt 2) ≤ (r5Hi : ℝ) :=
    sqrt_le_hi (by norm_num [r5Hi]) (le_trans (by nlinarith) (by exact_mod_cast hr5h : 2 + 2 * (zStarHi : ℝ) ^ 2 - (1 - (zStarHi : ℝ) ^ 2) * (s2Lo : ℝ) ≤ (r5Hi : ℝ) ^ 2))
  have hr6_lo : (r6Lo : ℝ) ≤ Real.sqrt (2 - 2 * z) :=
    sqrt_lo_le hr6p (le_trans (by exact_mod_cast hr6l : (r6Lo : ℝ) ^ 2 ≤ 2 - 2 * (zStarHi : ℝ)) (by linarith))
  have hr6_hi : Real.sqrt (2 - 2 * z) ≤ (r6Hi : ℝ) :=
    sqrt_le_hi (by norm_num [r6Hi]) (le_trans (by linarith) (by exact_mod_cast hr6h : 2 - 2 * (zStarLo : ℝ) ≤ (r6Hi : ℝ) ^ 2))
  have h_ivP : ∀ i : Fin 10, ∀ a : Fin 3, (ivP i.val a.val).inR (gsdPt z i a) := ivP_sound hzLo hzHi
  have hsc := iv_scalars_ok
  have hscP := hsc.2.2.2.2.2.2
  have h_ivPhi3 : ∀ k < 7, (ivPhi3 k).inR (phiVal z k ^ 3) := by
    intro k hk
    interval_cases k
    · simp only [Iv8.inR, phiVal]
      have h1 := (Rat.cast_le (K := ℝ)).mpr hscP.1; push_cast at h1
      have h2 := (Rat.cast_le (K := ℝ)).mpr hscP.2.1; push_cast at h2
      norm_num; constructor <;> linarith
    · simp only [Iv8.inR, phiVal]
      have h1 : ((ivPhi3 1).lo : ℝ) / 100000000 ≤ 1 / (r1Hi : ℝ) ^ 3 := by exact_mod_cast hscP.2.2.1
      have h2 : 1 / (r1Lo : ℝ) ^ 3 ≤ ((ivPhi3 1).hi : ℝ) / 100000000 := by exact_mod_cast hscP.2.2.2.1
      have ha := inv_pow3_anti (by exact_mod_cast hr1p) hr1_lo
      have hb := inv_pow3_anti (lt_of_lt_of_le (by exact_mod_cast hr1p) hr1_lo) hr1_hi
      rw [_root_.one_div_pow]; constructor <;> linarith
    · simp only [Iv8.inR, phiVal]
      have h1 : ((ivPhi3 2).lo : ℝ) / 100000000 ≤ 1 / (2 * (rhoStarHi : ℝ)) ^ 3 := by exact_mod_cast hscP.2.2.2.2.1
      have h2 : 1 / (2 * (rhoStarLo : ℝ)) ^ 3 ≤ ((ivPhi3 2).hi : ℝ) / 100000000 := by exact_mod_cast hscP.2.2.2.2.2.1
      have hrlpR : (0 : ℝ) < (rhoStarLo : ℝ) := by exact_mod_cast hrlp
      have h2a : 2 * (rhoStarLo : ℝ) ≤ 2 * Real.sqrt (1 - z ^ 2) := by linarith
      have h2b : 2 * Real.sqrt (1 - z ^ 2) ≤ 2 * (rhoStarHi : ℝ) := by linarith
      have ha := inv_pow3_anti (by linarith : (0 : ℝ) < 2 * (rhoStarLo : ℝ)) h2a
      have hb := inv_pow3_anti (by linarith : (0 : ℝ) < 2 * Real.sqrt (1 - z ^ 2)) h2b
      rw [_root_.one_div_pow]; constructor <;> linarith
    · simp only [Iv8.inR, phiVal]
      have h1 : ((ivPhi3 3).lo : ℝ) / 100000000 ≤ 1 / (r3Hi : ℝ) ^ 3 := by exact_mod_cast hscP.2.2.2.2.2.2.1
      have h2 : 1 / (r3Lo : ℝ) ^ 3 ≤ ((ivPhi3 3).hi : ℝ) / 100000000 := by exact_mod_cast hscP.2.2.2.2.2.2.2.1
      have ha := inv_pow3_anti (by exact_mod_cast hr3p) hr3_lo
      have hb := inv_pow3_anti (lt_of_lt_of_le (by exact_mod_cast hr3p) hr3_lo) hr3_hi
      rw [_root_.one_div_pow]; constructor <;> linarith
    · simp only [Iv8.inR, phiVal]
      have h1 : ((ivPhi3 4).lo : ℝ) / 100000000 ≤ 1 / ((s2Hi : ℝ) * (rhoStarHi : ℝ)) ^ 3 := by
        exact_mod_cast hscP.2.2.2.2.2.2.2.2.1
      have h2 : 1 / ((s2Lo : ℝ) * (rhoStarLo : ℝ)) ^ 3 ≤ ((ivPhi3 4).hi : ℝ) / 100000000 := by
        exact_mod_cast hscP.2.2.2.2.2.2.2.2.2.1
      have hm1 : (s2Lo : ℝ) * (rhoStarLo : ℝ) ≤ Real.sqrt 2 * Real.sqrt (1 - z ^ 2) :=
        mul_le_mul hs2_lo hrho_lo (by exact_mod_cast hrlp.le) (Real.sqrt_nonneg _)
      have hm2 : Real.sqrt 2 * Real.sqrt (1 - z ^ 2) ≤ (s2Hi : ℝ) * (rhoStarHi : ℝ) :=
        mul_le_mul hs2_hi hrho_hi (Real.sqrt_nonneg _) (by norm_num [s2Hi])
      have ha := inv_pow3_anti (mul_pos (by exact_mod_cast hs2p) (by exact_mod_cast hrlp)) hm1
      have hb := inv_pow3_anti (mul_pos (Real.sqrt_pos.mpr (by norm_num))
        (lt_of_lt_of_le (by exact_mod_cast hrlp) hrho_lo)) hm2
      rw [_root_.one_div_pow]; constructor <;> linarith
    · simp only [Iv8.inR, phiVal]
      have h1 : ((ivPhi3 5).lo : ℝ) / 100000000 ≤ 1 / (r5Hi : ℝ) ^ 3 := by
        exact_mod_cast hscP.2.2.2.2.2.2.2.2.2.2.1
      have h2 : 1 / (r5Lo : ℝ) ^ 3 ≤ ((ivPhi3 5).hi : ℝ) / 100000000 := by
        exact_mod_cast hscP.2.2.2.2.2.2.2.2.2.2.2.1
      have ha := inv_pow3_anti (by exact_mod_cast hr5p) hr5_lo
      have hb := inv_pow3_anti (lt_of_lt_of_le (by exact_mod_cast hr5p) hr5_lo) hr5_hi
      rw [_root_.one_div_pow]; constructor <;> linarith
    · simp only [Iv8.inR, phiVal]
      have h1 : ((ivPhi3 6).lo : ℝ) / 100000000 ≤ 1 / (r6Hi : ℝ) ^ 3 := by
        exact_mod_cast hscP.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h2 : 1 / (r6Lo : ℝ) ^ 3 ≤ ((ivPhi3 6).hi : ℝ) / 100000000 := by
        exact_mod_cast hscP.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have ha := inv_pow3_anti (by exact_mod_cast hr6p) hr6_lo
      have hb := inv_pow3_anti (lt_of_lt_of_le (by exact_mod_cast hr6p) hr6_lo) hr6_hi
      rw [_root_.one_div_pow]; constructor <;> linarith
  have hscA := hscP.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h_ivAC5 : ∀ k < 7, (ivAC5 k).inR (ac5Val z k) := by
    have hstep : ∀ {k : ℕ} {srL srH : ℚ} (d2 : ℝ),
        (0 : ℚ) < srL → (0 : ℚ) < srH →
        (srL : ℝ) ≤ Real.sqrt d2 → Real.sqrt d2 ≤ (srH : ℝ) →
        2 - 2 * (nuOf10 k z - 1 / 200) = d2 →
        ((ivAC5 k).lo : ℚ) / 100000000 ≤ 99 / 100 * (3 / (2 * srH ^ 5)) →
        99 / 100 * (3 / (2 * srL ^ 5)) ≤ ((ivAC5 k).hi : ℚ) / 100000000 →
        (ivAC5 k).inR (ac5Val z k) := by
      intro k srL srH d2 hpL hpH hL hH hd2 hq1 hq2
      have hLpos : (0 : ℝ) < (srL : ℝ) := by exact_mod_cast hpL
      have hspos : 0 < Real.sqrt d2 := lt_of_lt_of_le hLpos hL
      have hphi5 : phi (nuOf10 k z - 1 / 200) ^ 5 = 1 / Real.sqrt d2 ^ 5 := by
        unfold phi; rw [hd2, inv_eq_one_div, _root_.one_div_pow]
      have hinv1 : 1 / (srH : ℝ) ^ 5 ≤ 1 / Real.sqrt d2 ^ 5 :=
        one_div_le_one_div_of_le (pow_pos hspos 5) (pow_le_pow_left₀ hspos.le hH 5)
      have hinv2 : 1 / Real.sqrt d2 ^ 5 ≤ 1 / (srL : ℝ) ^ 5 :=
        one_div_le_one_div_of_le (pow_pos hLpos 5) (pow_le_pow_left₀ hLpos.le hL 5)
      have hr1 : (((ivAC5 k).lo : ℚ) / 100000000 : ℝ) ≤ (99 / 100 * (3 / (2 * srH ^ 5)) : ℚ) := by exact_mod_cast hq1
      have hr2 : ((99 / 100 * (3 / (2 * srL ^ 5)) : ℚ) : ℝ) ≤ (((ivAC5 k).hi : ℚ) / 100000000 : ℚ) := by exact_mod_cast hq2
      push_cast at hr1 hr2
      unfold Iv8.inR ac5Val
      rw [hphi5]
      have ha : 3 / (2 * (srH : ℝ) ^ 5) = 3 / 2 * (1 / (srH : ℝ) ^ 5) := by ring
      have hb : 3 / (2 * (srL : ℝ) ^ 5) = 3 / 2 * (1 / (srL : ℝ) ^ 5) := by ring
      rw [ha] at hr1; rw [hb] at hr2
      constructor <;> linarith
    intro k hk
    interval_cases k
    · have hlR : ((srLo_0 ^ 2 : ℚ) : ℝ) ≤ ((4 + 1 / 100 : ℚ) : ℝ) := by exact_mod_cast h0l
      have hhR : ((4 + 1 / 100 : ℚ) : ℝ) ≤ ((srHi_0 ^ 2 : ℚ) : ℝ) := by exact_mod_cast h0h
      push_cast at hlR hhR
      exact hstep (4 + 1 / 100) h0p (by norm_num [srHi_0])
        (sqrt_lo_le h0p hlR) (sqrt_le_hi (by norm_num [srHi_0]) hhR)
        (by simp only [nuOf10]; ring) hscA.1 hscA.2.1
    · have hlR : ((srLo_1 ^ 2 : ℚ) : ℝ) ≤ ((2 + 2 * zStarLo ^ 2 + (1 - zStarHi ^ 2) * s2Lo + 1 / 100 : ℚ) : ℝ) := by exact_mod_cast h1l
      have hhR : ((2 + 2 * zStarHi ^ 2 + (1 - zStarLo ^ 2) * s2Hi + 1 / 100 : ℚ) : ℝ) ≤ ((srHi_1 ^ 2 : ℚ) : ℝ) := by exact_mod_cast h1h
      push_cast at hlR hhR
      exact hstep (2 + 2 * z ^ 2 + (1 - z ^ 2) * Real.sqrt 2 + 1 / 100) h1p (by norm_num [srHi_1])
        (sqrt_lo_le h1p (by nlinarith)) (sqrt_le_hi (by norm_num [srHi_1]) (by nlinarith))
        (by simp only [nuOf10]; ring) hscA.2.2.1 hscA.2.2.2.1
    · have hlR : ((srLo_2 ^ 2 : ℚ) : ℝ) ≤ ((4 * (1 - zStarHi ^ 2) + 1 / 100 : ℚ) : ℝ) := by exact_mod_cast h2l
      have hhR : ((4 * (1 - zStarLo ^ 2) + 1 / 100 : ℚ) : ℝ) ≤ ((srHi_2 ^ 2 : ℚ) : ℝ) := by exact_mod_cast h2h
      push_cast at hlR hhR
      exact hstep (4 * (1 - z ^ 2) + 1 / 100) h2p (by norm_num [srHi_2])
        (sqrt_lo_le h2p (by nlinarith)) (sqrt_le_hi (by norm_num [srHi_2]) (by nlinarith))
        (by simp only [nuOf10]; ring) hscA.2.2.2.2.1 hscA.2.2.2.2.2.1
    · have hlR : ((srLo_3 ^ 2 : ℚ) : ℝ) ≤ ((2 + 2 * zStarLo + 1 / 100 : ℚ) : ℝ) := by exact_mod_cast h3l
      have hhR : ((2 + 2 * zStarHi + 1 / 100 : ℚ) : ℝ) ≤ ((srHi_3 ^ 2 : ℚ) : ℝ) := by exact_mod_cast h3h
      push_cast at hlR hhR
      exact hstep (2 + 2 * z + 1 / 100) h3p (by norm_num [srHi_3])
        (sqrt_lo_le h3p (by linarith)) (sqrt_le_hi (by norm_num [srHi_3]) (by linarith))
        (by simp only [nuOf10]; ring) hscA.2.2.2.2.2.2.1 hscA.2.2.2.2.2.2.2.1
    · have hlR : ((srLo_4 ^ 2 : ℚ) : ℝ) ≤ ((2 * (1 - zStarHi ^ 2) + 1 / 100 : ℚ) : ℝ) := by exact_mod_cast h4l
      have hhR : ((2 * (1 - zStarLo ^ 2) + 1 / 100 : ℚ) : ℝ) ≤ ((srHi_4 ^ 2 : ℚ) : ℝ) := by exact_mod_cast h4h
      push_cast at hlR hhR
      exact hstep (2 * (1 - z ^ 2) + 1 / 100) h4p (by norm_num [srHi_4])
        (sqrt_lo_le h4p (by nlinarith)) (sqrt_le_hi (by norm_num [srHi_4]) (by nlinarith))
        (by simp only [nuOf10]; ring) hscA.2.2.2.2.2.2.2.2.1 hscA.2.2.2.2.2.2.2.2.2.1
    · have hlR : ((srLo_5 ^ 2 : ℚ) : ℝ) ≤ ((2 + 2 * zStarLo ^ 2 - (1 - zStarLo ^ 2) * s2Hi + 1 / 100 : ℚ) : ℝ) := by exact_mod_cast h5l
      have hhR : ((2 + 2 * zStarHi ^ 2 - (1 - zStarHi ^ 2) * s2Lo + 1 / 100 : ℚ) : ℝ) ≤ ((srHi_5 ^ 2 : ℚ) : ℝ) := by exact_mod_cast h5h
      push_cast at hlR hhR
      exact hstep (2 + 2 * z ^ 2 - (1 - z ^ 2) * Real.sqrt 2 + 1 / 100) h5p (by norm_num [srHi_5])
        (sqrt_lo_le h5p (by nlinarith)) (sqrt_le_hi (by norm_num [srHi_5]) (by nlinarith))
        (by simp only [nuOf10]; ring) hscA.2.2.2.2.2.2.2.2.2.2.1 hscA.2.2.2.2.2.2.2.2.2.2.2.1
    · have hlR : ((srLo_6 ^ 2 : ℚ) : ℝ) ≤ ((2 - 2 * zStarHi + 1 / 100 : ℚ) : ℝ) := by exact_mod_cast h6l
      have hhR : ((2 - 2 * zStarLo + 1 / 100 : ℚ) : ℝ) ≤ ((srHi_6 ^ 2 : ℚ) : ℝ) := by exact_mod_cast h6h
      push_cast at hlR hhR
      exact hstep (2 - 2 * z + 1 / 100) h6p (by norm_num [srHi_6])
        (sqrt_lo_le h6p (by linarith)) (sqrt_le_hi (by norm_num [srHi_6]) (by linarith))
        (by simp only [nuOf10]; ring) hscA.2.2.2.2.2.2.2.2.2.2.2.2.1 hscA.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hscL := hscA.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h_ivLamR : ivLamR.inR (lamR z) := by
    unfold Iv8.inR lamR
    have hq1 : (ivLamR.lo : ℝ) / 100000000 ≤
        (s2Lo : ℝ) / (r5Hi : ℝ) ^ 3 - (s2Hi : ℝ) / (r1Lo : ℝ) ^ 3 - 1 / (2 * (rhoStarLo : ℝ)) ^ 3 := by
      exact_mod_cast hscL.1
    have hq2 : (s2Hi : ℝ) / (r5Lo : ℝ) ^ 3 - (s2Lo : ℝ) / (r1Hi : ℝ) ^ 3 - 1 / (2 * (rhoStarHi : ℝ)) ^ 3 ≤
        (ivLamR.hi : ℝ) / 100000000 := by exact_mod_cast hscL.2.1
    have e5a := inv_pow3_anti (by exact_mod_cast hr5p) hr5_lo
    have e5b := inv_pow3_anti (lt_of_lt_of_le (by exact_mod_cast hr5p) hr5_lo) hr5_hi
    have e1a := inv_pow3_anti (by exact_mod_cast hr1p) hr1_lo
    have e1b := inv_pow3_anti (lt_of_lt_of_le (by exact_mod_cast hr1p) hr1_lo) hr1_hi
    have hrlpR : (0 : ℝ) < (rhoStarLo : ℝ) := by exact_mod_cast hrlp
    have e2a := inv_pow3_anti (by linarith : (0 : ℝ) < 2 * (rhoStarLo : ℝ))
      (by linarith : 2 * (rhoStarLo : ℝ) ≤ 2 * Real.sqrt (1 - z ^ 2))
    have e2b := inv_pow3_anti (by linarith : (0 : ℝ) < 2 * Real.sqrt (1 - z ^ 2))
      (by linarith : 2 * Real.sqrt (1 - z ^ 2) ≤ 2 * (rhoStarHi : ℝ))
    have t5a : (s2Lo : ℝ) / (r5Hi : ℝ) ^ 3 ≤ Real.sqrt 2 / Real.sqrt (2 + 2 * z ^ 2 - (1 - z ^ 2) * Real.sqrt 2) ^ 3 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul hs2_lo (by simpa only [one_div] using e5b) (by norm_num [r5Hi]) (Real.sqrt_nonneg _)
    have t5b : Real.sqrt 2 / Real.sqrt (2 + 2 * z ^ 2 - (1 - z ^ 2) * Real.sqrt 2) ^ 3 ≤ (s2Hi : ℝ) / (r5Lo : ℝ) ^ 3 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul hs2_hi (by simpa only [one_div] using e5a) (by positivity) (by norm_num [s2Hi])
    have t1a : (s2Lo : ℝ) / (r1Hi : ℝ) ^ 3 ≤ Real.sqrt 2 / Real.sqrt (2 + 2 * z ^ 2 + (1 - z ^ 2) * Real.sqrt 2) ^ 3 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul hs2_lo (by simpa only [one_div] using e1b) (by norm_num [r1Hi]) (Real.sqrt_nonneg _)
    have t1b : Real.sqrt 2 / Real.sqrt (2 + 2 * z ^ 2 + (1 - z ^ 2) * Real.sqrt 2) ^ 3 ≤ (s2Hi : ℝ) / (r1Lo : ℝ) ^ 3 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul hs2_hi (by simpa only [one_div] using e1a) (by positivity) (by norm_num [s2Hi])
    constructor <;> linarith
  have h_ivLamP : ivLamP.inR (lamP z) := by
    unfold Iv8.inR lamP
    have hq1 := (Rat.cast_le (K := ℝ)).mpr hscL.2.2.1; push_cast at hq1
    have hq2 := (Rat.cast_le (K := ℝ)).mpr hscL.2.2.2; push_cast at hq2
    have e6a := inv_pow3_anti (by exact_mod_cast hr6p) hr6_lo
    have e6b := inv_pow3_anti (lt_of_lt_of_le (by exact_mod_cast hr6p) hr6_lo) hr6_hi
    have e3a := inv_pow3_anti (by exact_mod_cast hr3p) hr3_lo
    have e3b := inv_pow3_anti (lt_of_lt_of_le (by exact_mod_cast hr3p) hr3_lo) hr3_hi
    have t6a : 4 * (zStarLo : ℝ) / (r6Hi : ℝ) ^ 3 ≤ 4 * z / Real.sqrt (2 - 2 * z) ^ 3 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul (by linarith) (by simpa only [one_div] using e6b) (by norm_num [r6Hi]) (by linarith)
    have t6b : 4 * z / Real.sqrt (2 - 2 * z) ^ 3 ≤ 4 * (zStarHi : ℝ) / (r6Lo : ℝ) ^ 3 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul (by linarith) (by simpa only [one_div] using e6a) (by positivity) (by norm_num [zStarHi])
    have t3a : 4 * (zStarLo : ℝ) / (r3Hi : ℝ) ^ 3 ≤ 4 * z / Real.sqrt (2 + 2 * z) ^ 3 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul (by linarith) (by simpa only [one_div] using e3b) (by norm_num [r3Hi]) (by linarith)
    have t3b : 4 * z / Real.sqrt (2 + 2 * z) ^ 3 ≤ 4 * (zStarHi : ℝ) / (r3Lo : ℝ) ^ 3 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul (by linarith) (by simpa only [one_div] using e3a) (by positivity) (by norm_num [zStarHi])
    constructor <;> linarith
  have h_ivRot : ∀ (a b : Fin 3) (r : Fin 30), (ivRotVec a.val b.val r.val).inR (rotVecReal z a b r) := by
    intro a b r
    unfold ivRotVec rotVecReal
    by_cases h1 : (⟨r.val % 3, by omega⟩ : Fin 3) = b
    · have h1' : (r.val % 3 == b.val) = true := by simp [← h1]
      simp only [h1, h1', ↓reduceIte]
      exact h_ivP ⟨r.val / 3, by omega⟩ a
    · have h1' : (r.val % 3 == b.val) = false := by
        simp only [beq_eq_false_iff_ne]; intro hc; exact h1 (Fin.ext hc)
      simp only [h1, h1', Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (⟨r.val % 3, by omega⟩ : Fin 3) = a
      · have h2' : (r.val % 3 == a.val) = true := by simp [← h2]
        simp only [h2, h2', ↓reduceIte]
        exact i8Neg_sound (h_ivP ⟨r.val / 3, by omega⟩ b)
      · have h2' : (r.val % 3 == a.val) = false := by
          simp only [beq_eq_false_iff_ne]; intro hc; exact h2 (Fin.ext hc)
        simp only [h2, h2', Bool.false_eq_true, ↓reduceIte]
        exact i8Zero_sound
  unfold ivHentry H_true
  set i : Fin 10 := ⟨p.val / 3, by omega⟩
  set a : Fin 3 := ⟨p.val % 3, by omega⟩
  set j : Fin 10 := ⟨q.val / 3, by omega⟩
  set b : Fin 3 := ⟨q.val % 3, by omega⟩
  have h1 : (if p.val == q.val then i8Neg (i8Div2 (if i.val < 8 then ivLamR else ivLamP)) else ⟨0, 0⟩).inR
      (if p = q then -(lamOf z i / 2) else 0) := by
    by_cases hpq : p = q
    · subst hpq; simp only [beq_self_eq_true, ↓reduceIte, lamOf]
      split_ifs
      · exact i8Neg_sound (i8Div2_sound h_ivLamR)
      · exact i8Neg_sound (i8Div2_sound h_ivLamP)
    · have hpq' : (p.val == q.val) = false := by simp [Fin.ext_iff] at hpq; simp [hpq]
      simp only [hpq, hpq', Bool.false_eq_true, ↓reduceIte]; exact i8Zero_sound
  have h2 : (if (i.val != j.val && (a.val == b.val)) = true then i8Div2 (ivPhi3 (nodeOf10 i.val j.val)) else ⟨0, 0⟩).inR
      (if i ≠ j ∧ a = b then phiVal z (nodeOf10 i.val j.val) ^ 3 / 2 else 0) := by
    by_cases hc : i ≠ j ∧ a = b
    · have hc' : (i.val != j.val && (a.val == b.val)) = true := by
        simp [Fin.ext_iff] at hc; simp [hc.1, hc.2]
      rw [ite_eq_left_iff.mpr (fun h => absurd hc' h), ite_eq_left_iff.mpr (fun h => absurd hc h)]
      exact i8Div2_sound (h_ivPhi3 _ (nodeOf10_lt7 i j hc.1))
    · have hc' : (i.val != j.val && (a.val == b.val)) = false := by
        simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]
        by_cases hne : i = j
        · left; exact congrArg Fin.val hne
        · right; intro heq; exact hc ⟨hne, Fin.ext heq⟩
      simp only [hc, hc', Bool.false_eq_true, ↓reduceIte]; exact i8Zero_sound
  have h3 : (if i.val == j.val then
        (List.range 10).foldl (fun acc k =>
          if k == i.val then acc
          else i8Add acc (i8Mul (ivAC5 (nodeOf10 i.val k)) (i8Mul (ivP k a.val) (ivP k b.val)))) ⟨0, 0⟩
      else i8Mul (ivAC5 (nodeOf10 i.val j.val)) (i8Mul (ivP j.val a.val) (ivP i.val b.val))).inR
      (if i = j then
        ∑ k : Fin 10, if k = i then 0 else ac5Val z (nodeOf10 i.val k.val) * (gsdPt z k a * gsdPt z k b)
       else ac5Val z (nodeOf10 i.val j.val) * (gsdPt z j a * gsdPt z i b)) := by
    by_cases hij : i = j
    · have hij' : (i.val == j.val) = true := by simp [hij]
      rw [ite_eq_left_iff.mpr (fun h => absurd hij' h), ite_eq_left_iff.mpr (fun h => absurd hij h)]
      have hfold : ∀ (l : List ℕ) (hl : ∀ k ∈ l, k < 10) (acc : Iv8) (s : ℝ),
          acc.inR s →
          (l.foldl (fun acc k =>
            if k == i.val then acc
            else i8Add acc (i8Mul (ivAC5 (nodeOf10 i.val k)) (i8Mul (ivP k a.val) (ivP k b.val)))) acc).inR
            (s + (l.map fun k => if hk : k < 10 then
              (if k = i.val then 0 else ac5Val z (nodeOf10 i.val k) * (gsdPt z ⟨k, hk⟩ a * gsdPt z ⟨k, hk⟩ b))
              else 0).sum) := by
        intro l
        induction l with
        | nil => intro _ acc s hs; simpa using hs
        | cons k ks ih =>
          intro hl acc s hs
          have hk10 : k < 10 := hl k List.mem_cons_self
          have hks : ∀ x ∈ ks, x < 10 := fun x hx => hl x (List.mem_cons_of_mem k hx)
          simp only [List.foldl_cons, List.map_cons, List.sum_cons, hk10, ↓reduceDIte]
          by_cases hkj : k = i.val
          · simp only [hkj, beq_self_eq_true, ↓reduceIte, zero_add]
            simpa using ih hks acc s hs
          · have hkj' : (k == i.val) = false := by simp [hkj]
            simp only [hkj, hkj', Bool.false_eq_true, ↓reduceIte]
            have hne : i ≠ ⟨k, hk10⟩ := fun h => hkj (congrArg Fin.val h).symm
            have hterm : (i8Mul (ivAC5 (nodeOf10 i.val k)) (i8Mul (ivP k a.val) (ivP k b.val))).inR
                (ac5Val z (nodeOf10 i.val k) * (gsdPt z ⟨k, hk10⟩ a * gsdPt z ⟨k, hk10⟩ b)) :=
              i8Mul_sound (h_ivAC5 _ (nodeOf10_lt7 i ⟨k, hk10⟩ hne))
                (i8Mul_sound (h_ivP ⟨k, hk10⟩ a) (h_ivP ⟨k, hk10⟩ b))
            have hnext := ih hks _ (s + ac5Val z (nodeOf10 i.val k) * (gsdPt z ⟨k, hk10⟩ a * gsdPt z ⟨k, hk10⟩ b))
              (i8Add_sound hs hterm)
            simpa [add_assoc] using hnext
      have hres := hfold (List.range 10) (fun k hk => List.mem_range.mp hk) ⟨0, 0⟩ 0 i8Zero_sound
      have heq_sum : (0 : ℝ) + ((List.range 10).map fun k => if hk : k < 10 then
          (if k = i.val then 0 else ac5Val z (nodeOf10 i.val k) * (gsdPt z ⟨k, hk⟩ a * gsdPt z ⟨k, hk⟩ b))
          else 0).sum =
          ∑ k : Fin 10, if k = i then 0 else ac5Val z (nodeOf10 i.val k.val) * (gsdPt z k a * gsdPt z k b) := by
        rw [zero_add, sum_univ_ten]
        simp [List.range_succ, Fin.ext_iff]
        ring
      rw [heq_sum] at hres
      exact hres
    · have hij' : (i.val == j.val) = false := by simp [Fin.ext_iff] at hij; simp [hij]
      simp only [hij, hij', Bool.false_eq_true, ↓reduceIte]
      exact i8Mul_sound (h_ivAC5 _ (nodeOf10_lt7 i j hij))
        (i8Mul_sound (h_ivP j a) (h_ivP i b))
  have h4 : (if i.val == j.val then i8Scale 10 (i8Mul (ivP i.val a.val) (ivP i.val b.val)) else ⟨0, 0⟩).inR
      (if i = j then 10 * (gsdPt z i a * gsdPt z i b) else 0) := by
    by_cases hij : i = j
    · simp only [hij, beq_self_eq_true, ↓reduceIte]
      simpa using i8Scale_sound 10 (i8Mul_sound (h_ivP j a) (h_ivP j b))
    · have hij' : (i.val == j.val) = false := by simp [Fin.ext_iff] at hij; simp [hij]
      simp only [hij, hij', Bool.false_eq_true, ↓reduceIte]; exact i8Zero_sound
  have h5 : (i8Scale 5 (i8Mul (ivRotVec 0 1 p.val) (ivRotVec 0 1 q.val))).inR
      (5 * (rotVecReal z 0 1 p * rotVecReal z 0 1 q)) := by
    simpa using i8Scale_sound 5 (i8Mul_sound (h_ivRot 0 1 p) (h_ivRot 0 1 q))
  have h6 : (i8Scale 5 (i8Mul (ivRotVec 0 2 p.val) (ivRotVec 0 2 q.val))).inR
      (5 * (rotVecReal z 0 2 p * rotVecReal z 0 2 q)) := by
    simpa using i8Scale_sound 5 (i8Mul_sound (h_ivRot 0 2 p) (h_ivRot 0 2 q))
  have h7 : (i8Scale 5 (i8Mul (ivRotVec 1 2 p.val) (ivRotVec 1 2 q.val))).inR
      (5 * (rotVecReal z 1 2 p * rotVecReal z 1 2 q)) := by
    simpa using i8Scale_sound 5 (i8Mul_sound (h_ivRot 1 2 p) (h_ivRot 1 2 q))
  exact i8Add_sound (i8Add_sound (i8Add_sound h1 h2) (i8Add_sound h3 h4)) (i8Add_sound (i8Add_sound h5 h6) h7)

private lemma cs_30 (v : Fin 30 → ℝ) : (∑ p : Fin 30, |v p|) ^ 2 ≤ 30 * ∑ p : Fin 30, v p ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 30))) (f := fun p => |v p|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h
  exact_mod_cast h

/-- **Strict `30 × 30` Hessian Coercivity**: for any `z ∈ [zStarLo, zStarHi]` and ANY `d : Fin 10 → R3`,
`Q_pen z d ≥ (991 / 100000) * ∑ i, ‖d i‖ ^ 2`. -/
theorem hessian_lower_bound {z : ℝ} (hzLo : (zStarLo : ℝ) ≤ z) (hzHi : z ≤ (zStarHi : ℝ))
    (d : Fin 10 → R3) :
    (991 / 100000 : ℝ) * ∑ i : Fin 10, ‖d i‖ ^ 2 ≤ Q_pen z d := by
  rw [Q_pen_eq_quad30, ← sum30_vec30_sq]
  let v : Fin 30 → ℝ := vec30 d
  let Cdot : Fin 30 → Fin 30 → ℝ := fun p q =>
    (∑ k : Fin 30, ((get30 C_30 p.val k.val : ℝ) * (get30 C_30 q.val k.val : ℝ))) / 10000000000000000
  have hchol_nn : 0 ≤ ∑ p : Fin 30, ∑ q : Fin 30, Cdot p q * v p * v q := by
    have hrew : ∑ p : Fin 30, ∑ q : Fin 30, Cdot p q * v p * v q =
        (∑ k : Fin 30, (∑ p : Fin 30, (get30 C_30 p.val k.val : ℝ) * v p) ^ 2) / 10000000000000000 := by
      dsimp only [Cdot]
      have hterm : ∀ p q : Fin 30,
          (∑ k : Fin 30, (get30 C_30 p.val k.val : ℝ) * (get30 C_30 q.val k.val : ℝ)) / 10000000000000000 * v p * v q =
          (∑ k : Fin 30, (get30 C_30 p.val k.val : ℝ) * (get30 C_30 q.val k.val : ℝ) * v p * v q) / 10000000000000000 := by
        intro p q
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        congr 1; simp_rw [Finset.sum_mul]
      simp_rw [hterm, ← Finset.sum_div]
      congr 1
      have hsq : ∀ k : Fin 30, (∑ p : Fin 30, (get30 C_30 p.val k.val : ℝ) * v p) ^ 2 =
          ∑ p : Fin 30, ∑ q : Fin 30, (get30 C_30 p.val k.val : ℝ) * (get30 C_30 q.val k.val : ℝ) * v p * v q := by
        intro k
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      simp_rw [hsq]
      calc ∑ p : Fin 30, ∑ q : Fin 30, ∑ k : Fin 30,
              (get30 C_30 p.val k.val : ℝ) * (get30 C_30 q.val k.val : ℝ) * v p * v q
          = ∑ p : Fin 30, ∑ k : Fin 30, ∑ q : Fin 30,
              (get30 C_30 p.val k.val : ℝ) * (get30 C_30 q.val k.val : ℝ) * v p * v q :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ k : Fin 30, ∑ p : Fin 30, ∑ q : Fin 30,
              (get30 C_30 p.val k.val : ℝ) * (get30 C_30 q.val k.val : ℝ) * v p * v q :=
            Finset.sum_comm
    rw [hrew]
    exact div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (by norm_num)
  have herr : ∀ p q : Fin 30,
      |H_true z p q - ((if p = q then (1 / 100 : ℝ) else 0) + Cdot p q)| ≤ 3 / 1000000 := by
    intro p q
    have hiv := ivHentry_sound hzLo hzHi p q
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp H_iv_ok p.val (List.mem_range.mpr p.isLt))
      q.val (List.mem_range.mpr q.isLt)
    simp only [decide_eq_true_eq] at h1
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp H_chol_ok p.val (List.mem_range.mpr p.isLt))
      q.val (List.mem_range.mpr q.isLt)
    simp only [decide_eq_true_eq] at h2
    have hdot_eq : (((List.range 30).foldl (fun acc k => acc + get30 C_30 p.val k * get30 C_30 q.val k) 0 : ℤ) : ℝ) =
        ∑ k : Fin 30, (get30 C_30 p.val k.val : ℝ) * (get30 C_30 q.val k.val : ℝ) := by
      have hfold : ∀ (l : List ℕ) (hl : ∀ k ∈ l, k < 30) (acc : ℤ),
          ((l.foldl (fun a k => a + get30 C_30 p.val k * get30 C_30 q.val k) acc : ℤ) : ℝ) =
            (acc : ℝ) + (l.map fun k => (get30 C_30 p.val k : ℝ) * (get30 C_30 q.val k : ℝ)).sum := by
        intro l
        induction l with
        | nil => intro _ acc; simp
        | cons k ks ih =>
          intro hl acc
          simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih (fun x hx => hl x (List.mem_cons_of_mem k hx))]
          push_cast; ring
      rw [hfold (List.range 30) (fun k hk => List.mem_range.mp hk) 0]
      simp only [Int.cast_zero, zero_add]
      symm
      rw [Fin.sum_univ_def]
      have hfin : (List.finRange 30).map (fun k : Fin 30 => (get30 C_30 p.val k.val : ℝ) * (get30 C_30 q.val k.val : ℝ)) =
          ((List.finRange 30).map Fin.val).map (fun k : ℕ => (get30 C_30 p.val k : ℝ) * (get30 C_30 q.val k : ℝ)) := by
        rw [List.map_map]; rfl
      have hfr : (List.finRange 30).map Fin.val = List.range 30 := by decide
      rw [hfin, hfr]
    have h1a : ((get30 H_rat p.val q.val : ℝ) - 200) ≤ ((ivHentry p.val q.val).lo : ℝ) := by exact_mod_cast h1.1
    have h1b : ((ivHentry p.val q.val).hi : ℝ) ≤ ((get30 H_rat p.val q.val : ℝ) + 200) := by exact_mod_cast h1.2
    have hdiag_eq : ((if p.val == q.val then (1000000 : ℤ) else 0 : ℤ) : ℝ) =
        if p = q then 1000000 else 0 := by
      by_cases hpq : p = q
      · subst hpq; simp
      · have hpq' : (p.val == q.val) = false := by simp [Fin.ext_iff] at hpq; simp [hpq]
        simp [hpq, hpq']
    have h2a : (100000000 : ℝ) * ((get30 H_rat p.val q.val : ℝ) - (if p = q then 1000000 else 0)) - 10000000000 ≤
        ∑ k : Fin 30, (get30 C_30 p.val k.val : ℝ) * (get30 C_30 q.val k.val : ℝ) := by
      have h2' : ((S8 * (get30 H_rat p.val q.val - if p.val == q.val then 1000000 else 0) - 10000000000 : ℤ) : ℝ) ≤
          (((List.range 30).foldl (fun acc k => acc + get30 C_30 p.val k * get30 C_30 q.val k) 0 : ℤ) : ℝ) := by
        exact_mod_cast h2.1
      rw [hdot_eq] at h2'
      simp only [S8, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hdiag_eq] at h2'; linarith
    have h2b : ∑ k : Fin 30, (get30 C_30 p.val k.val : ℝ) * (get30 C_30 q.val k.val : ℝ) ≤
        (100000000 : ℝ) * ((get30 H_rat p.val q.val : ℝ) - (if p = q then 1000000 else 0)) + 10000000000 := by
      have h2' : (((List.range 30).foldl (fun acc k => acc + get30 C_30 p.val k * get30 C_30 q.val k) 0 : ℤ) : ℝ) ≤
          ((S8 * (get30 H_rat p.val q.val - if p.val == q.val then 1000000 else 0) + 10000000000 : ℤ) : ℝ) := by
        exact_mod_cast h2.2
      rw [hdot_eq] at h2'
      simp only [S8, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hdiag_eq] at h2'; linarith
    unfold Iv8.inR at hiv
    dsimp only [Cdot]
    rw [abs_le]
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte] at h2a h2b ⊢; constructor <;> linarith
    · simp only [hpq, ↓reduceIte] at h2a h2b ⊢; constructor <;> linarith
  have hdiag : ∑ p : Fin 30, ∑ q : Fin 30, (if p = q then (1 / 100 : ℝ) else 0) * v p * v q =
      (1 / 100 : ℝ) * ∑ p : Fin 30, v p ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · simp [sq]; ring
    · intro q _ hqp; simp [Ne.symm hqp]
    · intro h; exact absurd (Finset.mem_univ p) h
  have hdiff_bound : -(30 * (3 / 1000000 : ℝ)) * ∑ p : Fin 30, v p ^ 2 ≤
      ∑ p : Fin 30, ∑ q : Fin 30,
        (H_true z p q - ((if p = q then (1 / 100 : ℝ) else 0) + Cdot p q)) * v p * v q := by
    have habs : |∑ p : Fin 30, ∑ q : Fin 30,
        (H_true z p q - ((if p = q then (1 / 100 : ℝ) else 0) + Cdot p q)) * v p * v q| ≤
        (3 / 1000000 : ℝ) * (∑ p : Fin 30, |v p|) ^ 2 := by
      calc |∑ p : Fin 30, ∑ q : Fin 30,
              (H_true z p q - ((if p = q then (1 / 100 : ℝ) else 0) + Cdot p q)) * v p * v q|
          ≤ ∑ p : Fin 30, |∑ q : Fin 30,
              (H_true z p q - ((if p = q then (1 / 100 : ℝ) else 0) + Cdot p q)) * v p * v q| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p : Fin 30, ∑ q : Fin 30,
              |(H_true z p q - ((if p = q then (1 / 100 : ℝ) else 0) + Cdot p q)) * v p * v q| :=
            Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p : Fin 30, ∑ q : Fin 30, (3 / 1000000 : ℝ) * |v p| * |v q| := by
            refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
            rw [abs_mul, abs_mul]
            have := herr p q
            have hnn : 0 ≤ |v p| * |v q| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
            nlinarith
        _ = (3 / 1000000 : ℝ) * (∑ p : Fin 30, |v p|) ^ 2 := by
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ => by ring
    have hcs := cs_30 v
    have h1 := (abs_le.mp habs).1
    nlinarith
  have hsplit : ∑ p : Fin 30, ∑ q : Fin 30, H_true z p q * v p * v q =
      (∑ p : Fin 30, ∑ q : Fin 30, (if p = q then (1 / 100 : ℝ) else 0) * v p * v q) +
      (∑ p : Fin 30, ∑ q : Fin 30, Cdot p q * v p * v q) +
      (∑ p : Fin 30, ∑ q : Fin 30,
        (H_true z p q - ((if p = q then (1 / 100 : ℝ) else 0) + Cdot p q)) * v p * v q) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hSnn : 0 ≤ ∑ p : Fin 30, v p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  linarith [hsplit, hdiag, hchol_nn, hdiff_bound]

/-! ## Section 7: Strict Local Minimality on the `1/500`-Ball -/

private lemma coulombEnergy10_isometry (g : R3 ≃ₗᵢ[ℝ] R3) (y : Fin 10 → R3) :
    coulombEnergy10 (fun i => g (y i)) = coulombEnergy10 y := by
  unfold coulombEnergy10
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sub, LinearIsometryEquiv.norm_map]

private lemma c5_le_bound {z : ℝ} (hzLo : (zStarLo : ℝ) ≤ z) (hzHi : z ≤ (zStarHi : ℝ))
    (k : ℕ) (hk : k < 7) : (3 / 2 : ℝ) * phi (nuOf10 k z - 1 / 200) ^ 5 ≤ 11 / 10 := by
  have hzLo0 : (0 : ℝ) < (zStarLo : ℝ) := by exact_mod_cast zStar_bounds.1
  have hz0 : 0 < z := lt_of_lt_of_le hzLo0 hzLo
  obtain ⟨hs2l, hs2h, hs2p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := env_sq_ok
  obtain ⟨h0l, _, h0p, h1l, _, h1p, h2l, _, h2p, h3l, _, h3p,
          h4l, _, h4p, h5l, _, h5p, h6l, _, h6p⟩ := sr_sq_ok
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := c5_le_bound_ok
  have hs2_lo : (s2Lo : ℝ) ≤ Real.sqrt 2 := sqrt_lo_le hs2p (by exact_mod_cast hs2l)
  have hs2_hi : Real.sqrt 2 ≤ (s2Hi : ℝ) := sqrt_le_hi (by norm_num [s2Hi]) (by exact_mod_cast hs2h)
  have h1mz_lo : (0 : ℝ) ≤ 1 - (zStarHi : ℝ) ^ 2 := by norm_num [zStarHi]
  have hprod_lo : (1 - (zStarHi : ℝ) ^ 2) * (s2Lo : ℝ) ≤ (1 - z ^ 2) * Real.sqrt 2 :=
    mul_le_mul (by nlinarith) hs2_lo (by exact_mod_cast hs2p.le) (by nlinarith)
  have hprod_hi : (1 - z ^ 2) * Real.sqrt 2 ≤ (1 - (zStarLo : ℝ) ^ 2) * (s2Hi : ℝ) :=
    mul_le_mul (by nlinarith) hs2_hi (Real.sqrt_nonneg 2) (by nlinarith)
  have hstep : ∀ {srL : ℚ} (d2 : ℝ), (0 : ℚ) < srL → (srL : ℝ) ≤ Real.sqrt d2 →
      2 - 2 * (nuOf10 k z - 1 / 200) = d2 → (3 : ℚ) / (2 * srL ^ 5) ≤ 11 / 10 →
      (3 / 2 : ℝ) * phi (nuOf10 k z - 1 / 200) ^ 5 ≤ 11 / 10 := by
    intro srL d2 hpL hL hd2 hq
    have hLpos : (0 : ℝ) < (srL : ℝ) := by exact_mod_cast hpL
    have hphi5 : phi (nuOf10 k z - 1 / 200) ^ 5 = 1 / Real.sqrt d2 ^ 5 := by
      unfold phi; rw [hd2, inv_eq_one_div, _root_.one_div_pow]
    have hinv : 1 / Real.sqrt d2 ^ 5 ≤ 1 / (srL : ℝ) ^ 5 :=
      one_div_le_one_div_of_le (pow_pos hLpos 5) (pow_le_pow_left₀ hLpos.le hL 5)
    have hqR := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hqR
    rw [hphi5]
    have ha : (3 : ℝ) / (2 * (srL : ℝ) ^ 5) = 3 / 2 * (1 / (srL : ℝ) ^ 5) := by ring
    linarith
  interval_cases k
  · have hlR : ((srLo_0 ^ 2 : ℚ) : ℝ) ≤ ((4 + 1 / 100 : ℚ) : ℝ) := by exact_mod_cast h0l
    push_cast at hlR
    exact hstep (4 + 1 / 100) h0p (sqrt_lo_le h0p hlR) (by simp only [nuOf10]; ring) c0
  · have hlR : ((srLo_1 ^ 2 : ℚ) : ℝ) ≤ ((2 + 2 * zStarLo ^ 2 + (1 - zStarHi ^ 2) * s2Lo + 1 / 100 : ℚ) : ℝ) := by exact_mod_cast h1l
    push_cast at hlR
    exact hstep (2 + 2 * z ^ 2 + (1 - z ^ 2) * Real.sqrt 2 + 1 / 100) h1p
      (sqrt_lo_le h1p (by nlinarith)) (by simp only [nuOf10]; ring) c1
  · have hlR : ((srLo_2 ^ 2 : ℚ) : ℝ) ≤ ((4 * (1 - zStarHi ^ 2) + 1 / 100 : ℚ) : ℝ) := by exact_mod_cast h2l
    push_cast at hlR
    exact hstep (4 * (1 - z ^ 2) + 1 / 100) h2p (sqrt_lo_le h2p (by nlinarith)) (by simp only [nuOf10]; ring) c2
  · have hlR : ((srLo_3 ^ 2 : ℚ) : ℝ) ≤ ((2 + 2 * zStarLo + 1 / 100 : ℚ) : ℝ) := by exact_mod_cast h3l
    push_cast at hlR
    exact hstep (2 + 2 * z + 1 / 100) h3p (sqrt_lo_le h3p (by linarith)) (by simp only [nuOf10]; ring) c3
  · have hlR : ((srLo_4 ^ 2 : ℚ) : ℝ) ≤ ((2 * (1 - zStarHi ^ 2) + 1 / 100 : ℚ) : ℝ) := by exact_mod_cast h4l
    push_cast at hlR
    exact hstep (2 * (1 - z ^ 2) + 1 / 100) h4p (sqrt_lo_le h4p (by nlinarith)) (by simp only [nuOf10]; ring) c4
  · have hlR : ((srLo_5 ^ 2 : ℚ) : ℝ) ≤ ((2 + 2 * zStarLo ^ 2 - (1 - zStarLo ^ 2) * s2Hi + 1 / 100 : ℚ) : ℝ) := by exact_mod_cast h5l
    push_cast at hlR
    exact hstep (2 + 2 * z ^ 2 - (1 - z ^ 2) * Real.sqrt 2 + 1 / 100) h5p
      (sqrt_lo_le h5p (by nlinarith)) (by simp only [nuOf10]; ring) c5
  · have hlR : ((srLo_6 ^ 2 : ℚ) : ℝ) ≤ ((2 - 2 * zStarHi + 1 / 100 : ℚ) : ℝ) := by exact_mod_cast h6l
    push_cast at hlR
    exact hstep (2 - 2 * z + 1 / 100) h6p (sqrt_lo_le h6p (by linarith)) (by simp only [nuOf10]; ring) c6

/-- **Main Stage B L6 Strict Local Minimality Theorem**:
At the exact critical parameter `zStar ∈ [zStarLo, zStarHi]`, every injective unit-sphere
configuration `y` within `∑ i, ‖y i - gsdPt zStar i‖² ≤ (1/500)²` has
`coulombEnergy10 (gsdPt zStar) ≤ coulombEnergy10 y`, with equality iff `y` is an `O(3)`-image of `gsdPt zStar`. -/
theorem local_min_ball {zStar : ℝ} (hzLo : (zStarLo : ℝ) ≤ zStar) (hzHi : zStar ≤ (zStarHi : ℝ))
    (hcrit : critGap zStar = 0)
    {y : Fin 10 → R3} (hyu : ∀ i, ‖y i‖ = 1) (hyinj : Function.Injective y)
    (hclose : ∑ i : Fin 10, ‖y i - gsdPt zStar i‖ ^ 2 ≤ (1 / 500 : ℝ) ^ 2) :
    coulombEnergy10 (gsdPt zStar) ≤ coulombEnergy10 y ∧
      (coulombEnergy10 y = coulombEnergy10 (gsdPt zStar) →
        ∃ g : R3 ≃ₗᵢ[ℝ] R3, ∀ i, y i = g (gsdPt zStar i)) := by
  have _ := hyinj
  have hz0 : 0 < zStar := lt_of_lt_of_le (by exact_mod_cast zStar_bounds.1) hzLo
  have hz1 : zStar < 1 := lt_of_le_of_lt hzHi (by exact_mod_cast zStar_bounds.2.2)
  have hzsq : zStar ^ 2 ≤ 1 := by nlinarith
  let P : Fin 10 → R3 := gsdPt zStar
  have hPu : ∀ i, ‖P i‖ = 1 := gsdPt_norm zStar hzsq
  obtain ⟨g, hgauge, hclose_g⟩ := exists_gauge P y
  let y' : Fin 10 → R3 := fun i => g (y i)
  let d : Fin 10 → R3 := fun i => y' i - P i
  have hy'u : ∀ i, ‖y' i‖ = 1 := fun i => by dsimp only [y']; rw [LinearIsometryEquiv.norm_map]; exact hyu i
  have hEy' : coulombEnergy10 y' = coulombEnergy10 y := coulombEnergy10_isometry g y
  have hS_le : ∑ i : Fin 10, ‖d i‖ ^ 2 ≤ (1 / 500 : ℝ) ^ 2 := hclose_g.trans hclose
  have hd_le : ∀ i : Fin 10, ‖d i‖ ≤ 1 / 500 := by
    intro i
    have h1 : ‖d i‖ ^ 2 ≤ ∑ j : Fin 10, ‖d j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin 10 => ‖d j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact le_of_sq_le_sq (h1.trans hS_le) (by norm_num)
  have hrad : ∀ i : Fin 10, ⟪P i, d i⟫ = -(‖d i‖ ^ 2 / 2) := by
    intro i
    have h1 : ‖P i + d i‖ ^ 2 = 1 := by
      have : P i + d i = y' i := by dsimp only [d]; abel
      rw [this, hy'u i]; norm_num
    rw [norm_add_sq_real, hPu i] at h1
    linarith
  have hrot0 : ∀ a b : Fin 3, ∑ i : Fin 10, (P i a * d i b - P i b * d i a) = 0 := by
    intro a b
    have hg := hgauge a b
    have h1 : ∑ i : Fin 10, (P i a * d i b - P i b * d i a) =
        (∑ i : Fin 10, P i a * y' i b) - (∑ i : Fin 10, P i b * y' i a) := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [d, y']; simp only [PiLp.sub_apply]; ring
    rw [h1]; linarith
  have hdot_exp : ∀ i j : Fin 10,
      ⟪y' i, y' j⟫ = ⟪P i, P j⟫ + ((⟪P i, d j⟫ + ⟪d i, P j⟫) + ⟪d i, d j⟫) := by
    intro i j
    have hyi : y' i = P i + d i := by dsimp only [d]; abel
    have hyj : y' j = P j + d j := by dsimp only [d]; abel
    rw [hyi, hyj, inner_add_left, inner_add_right, inner_add_right]; ring
  have hlin_id :
      ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, phi ⟪P i, P j⟫ ^ 3 * (⟪P i, d j⟫ + ⟪d i, P j⟫) =
        -(1 / 2 : ℝ) * ∑ i : Fin 10, lamOf zStar i * ‖d i‖ ^ 2 := by
    have hsym_f : ∀ i j : Fin 10,
        phi ⟪P i, P j⟫ ^ 3 * (⟪P i, d j⟫ + ⟪d i, P j⟫) =
        phi ⟪P j, P i⟫ ^ 3 * (⟪P j, d i⟫ + ⟪d j, P i⟫) := fun i j => by
      rw [real_inner_comm (P i) (P j), real_inner_comm (P i) (d j), real_inner_comm (d i) (P j)]; ring
    have hdouble : 2 * (∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, phi ⟪P i, P j⟫ ^ 3 * (⟪P i, d j⟫ + ⟪d i, P j⟫)) =
        ∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, phi ⟪P i, P j⟫ ^ 3 * (⟪P i, d j⟫ + ⟪d i, P j⟫) := by
      have hrow : ∀ i : Fin 10, ∑ j ∈ Finset.univ.erase i, phi ⟪P i, P j⟫ ^ 3 * (⟪P i, d j⟫ + ⟪d i, P j⟫) =
          (∑ j ∈ Finset.Ioi i, phi ⟪P i, P j⟫ ^ 3 * (⟪P i, d j⟫ + ⟪d i, P j⟫)) +
          (∑ j ∈ Finset.Iio i, phi ⟪P i, P j⟫ ^ 3 * (⟪P i, d j⟫ + ⟪d i, P j⟫)) := by
        intro i
        rw [← Finset.sum_union]
        · congr 1; ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_Ioi, Finset.mem_Iio]
          exact ⟨fun h => lt_or_gt_of_ne h.symm, fun h => h.elim ne_of_gt ne_of_lt⟩
        · rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
      simp_rw [hrow, Finset.sum_add_distrib]
      have hflip : ∑ i : Fin 10, ∑ j ∈ Finset.Iio i, phi ⟪P i, P j⟫ ^ 3 * (⟪P i, d j⟫ + ⟪d i, P j⟫) =
          ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, phi ⟪P i, P j⟫ ^ 3 * (⟪P i, d j⟫ + ⟪d i, P j⟫) := by
        have e1 : ∀ i : Fin 10, ∑ j ∈ Finset.Iio i, phi ⟪P i, P j⟫ ^ 3 * (⟪P i, d j⟫ + ⟪d i, P j⟫) =
            ∑ j : Fin 10, if j < i then phi ⟪P i, P j⟫ ^ 3 * (⟪P i, d j⟫ + ⟪d i, P j⟫) else 0 := fun i => by
          rw [← Finset.sum_filter]; congr 1; ext j; simp
        have e2 : ∀ i : Fin 10, ∑ j ∈ Finset.Ioi i, phi ⟪P i, P j⟫ ^ 3 * (⟪P i, d j⟫ + ⟪d i, P j⟫) =
            ∑ j : Fin 10, if i < j then phi ⟪P i, P j⟫ ^ 3 * (⟪P i, d j⟫ + ⟪d i, P j⟫) else 0 := fun i => by
          rw [← Finset.sum_filter]; congr 1; ext j; simp
        simp_rw [e1, e2]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
          by_cases h : j < i <;> simp [h, hsym_f i j]
      linarith
    have hsplit : ∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, phi ⟪P i, P j⟫ ^ 3 * (⟪P i, d j⟫ + ⟪d i, P j⟫) =
        2 * ∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, phi ⟪P i, P j⟫ ^ 3 * ⟪d i, P j⟫ := by
      have h1 : ∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, phi ⟪P i, P j⟫ ^ 3 * (⟪P i, d j⟫ + ⟪d i, P j⟫) =
          (∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, phi ⟪P i, P j⟫ ^ 3 * ⟪P i, d j⟫) +
          (∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, phi ⟪P i, P j⟫ ^ 3 * ⟪d i, P j⟫) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      have hswap : ∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, phi ⟪P i, P j⟫ ^ 3 * ⟪P i, d j⟫ =
          ∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, phi ⟪P i, P j⟫ ^ 3 * ⟪d i, P j⟫ := by
        have e1 : ∀ (F : Fin 10 → Fin 10 → ℝ), ∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, F i j =
            ∑ i : Fin 10, ∑ j : Fin 10, if i ≠ j then F i j else 0 := fun F =>
          Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter]; congr 1; ext j; simp [ne_comm]
        rw [e1, e1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
          by_cases h : i ≠ j
          · simp [h, h.symm, real_inner_comm (P i) (P j), real_inner_comm (P i) (d j)]
          · simp [h, show ¬ (j ≠ i) by omega]
      linarith
    have hcrit_sum : ∑ i : Fin 10, ∑ j ∈ Finset.univ.erase i, phi ⟪P i, P j⟫ ^ 3 * ⟪d i, P j⟫ =
        -(1 / 2 : ℝ) * ∑ i : Fin 10, lamOf zStar i * ‖d i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hinner : ∑ j ∈ Finset.univ.erase i, phi ⟪P i, P j⟫ ^ 3 * ⟪d i, P j⟫ =
          ⟪d i, ∑ j ∈ Finset.univ.erase i, phi ⟪P i, P j⟫ ^ 3 • P j⟫ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_right]
      rw [hinner, gsd_critical hz0 hz1 hcrit i, real_inner_smul_right, real_inner_comm, hrad i]
      ring
    linarith
  have hpair_breg : ∀ i : Fin 10, ∀ j ∈ Finset.Ioi i,
      ac5Val zStar (nodeOf10 i.val j.val) * (⟪P i, d j⟫ + ⟪d i, P j⟫) ^ 2
        - 110 * ((1 / 500 : ℝ) ^ 2 / 2 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2)) ≤
      phi ⟪y' i, y' j⟫ - phi ⟪P i, P j⟫ - phi ⟪P i, P j⟫ ^ 3 * ((⟪P i, d j⟫ + ⟪d i, P j⟫) + ⟪d i, d j⟫) := by
    intro i j hj
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    have ht0 : ⟪P i, P j⟫ = nuOf10 (nodeOf10 i.val j.val) zStar := gsdPt_inner zStar hzsq i j hij
    set L := ⟪P i, d j⟫ + ⟪d i, P j⟫
    set q := ⟪d i, d j⟫
    have hL_abs : |L| ≤ ‖d i‖ + ‖d j‖ := by
      have h1 : |⟪P i, d j⟫| ≤ ‖P i‖ * ‖d j‖ := abs_real_inner_le_norm _ _
      have h2 : |⟪d i, P j⟫| ≤ ‖d i‖ * ‖P j‖ := abs_real_inner_le_norm _ _
      rw [hPu i, one_mul] at h1; rw [hPu j, mul_one] at h2
      exact (abs_add_le _ _).trans (by linarith)
    have hq_abs : |q| ≤ ‖d i‖ * ‖d j‖ := abs_real_inner_le_norm _ _
    have htau_abs : |L + q| ≤ 1 / 200 := by
      have h1 : ‖d i‖ ≤ 1 / 500 := hd_le i
      have h2 : ‖d j‖ ≤ 1 / 500 := hd_le j
      have hprod : ‖d i‖ * ‖d j‖ ≤ (1 / 500 : ℝ) * (1 / 500) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
      exact (abs_add_le L q).trans (by linarith)
    have ht0_lt : ⟪P i, P j⟫ + 1 / 200 < 1 := by
      rw [ht0]
      have hk := nodeOf10_lt7 i j hij
      have hzlo_gt : (1 / 4 : ℝ) < zStar := lt_of_lt_of_le (by norm_num [zStarLo]) hzLo
      have hzhi_lt : zStar < 1 / 2 := lt_of_le_of_lt hzHi (by norm_num [zStarHi])
      have hs2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      generalize nodeOf10 i.val j.val = k at hk ⊢
      interval_cases k <;> simp only [nuOf10] <;> nlinarith
    have hbreg := breg_ge_quad (t0 := ⟪P i, P j⟫) (τ := L + q) (τ_max := 1 / 200) (by norm_num) htau_abs ht0_lt
    rw [← hdot_exp i j] at hbreg
    have hyoung : (99 / 100 : ℝ) * L ^ 2 - 100 * q ^ 2 ≤ (L + q) ^ 2 := by
      have hsq : 0 ≤ ((1 / 10 : ℝ) * L + 10 * q) ^ 2 + q ^ 2 := by positivity
      linarith
    have hc_nn : 0 ≤ (3 / 2 : ℝ) * phi (⟪P i, P j⟫ - 1 / 200) ^ 5 := by unfold phi; positivity
    have hc_le : (3 / 2 : ℝ) * phi (⟪P i, P j⟫ - 1 / 200) ^ 5 ≤ 11 / 10 := by
      rw [ht0]
      exact c5_le_bound hzLo hzHi _ (nodeOf10_lt7 i j hij)
    have hq2 : q ^ 2 ≤ (1 / 500 : ℝ) ^ 2 / 2 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2) := by
      have h1 : q ^ 2 ≤ (‖d i‖ * ‖d j‖) ^ 2 := by
        rw [← sq_abs q]; exact pow_le_pow_left₀ (abs_nonneg _) hq_abs 2
      have h2 : ‖d i‖ ^ 2 ≤ (1 / 500 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hd_le i) 2
      have h3 : ‖d j‖ ^ 2 ≤ (1 / 500 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hd_le j) 2
      nlinarith [sq_nonneg ‖d i‖, sq_nonneg ‖d j‖]
    have hstep1 := mul_le_mul_of_nonneg_left hyoung hc_nn
    have hstep2 : (3 / 2 : ℝ) * phi (⟪P i, P j⟫ - 1 / 200) ^ 5 * (100 * q ^ 2) ≤
        110 * ((1 / 500 : ℝ) ^ 2 / 2 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2)) := by
      nlinarith [sq_nonneg q]
    have hac : ac5Val zStar (nodeOf10 i.val j.val) * L ^ 2 =
        (3 / 2 : ℝ) * phi (⟪P i, P j⟫ - 1 / 200) ^ 5 * ((99 / 100 : ℝ) * L ^ 2) := by
      unfold ac5Val; rw [ht0]; ring
    linarith
  have hsum_d2 : ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, (‖d i‖ ^ 2 + ‖d j‖ ^ 2) = 9 * ∑ i : Fin 10, ‖d i‖ ^ 2 := by
    have h1 : ∀ f : Fin 10 → ℝ, ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, (f i + f j) = 9 * ∑ i : Fin 10, f i := by
      intro f
      have hI : ∀ i : Fin 10, ∑ j ∈ Finset.Ioi i, (f i + f j) =
          ∑ j : Fin 10, if i < j then f i + f j else 0 := fun i => by
        rw [← Finset.sum_filter]; congr 1; ext j; simp
      simp_rw [hI]
      simp only [sum_univ_ten]
      simp; ring
    exact h1 (fun i => ‖d i‖ ^ 2)
  have hnorm_pen : 10 * ∑ i : Fin 10, ⟪P i, d i⟫ ^ 2 ≤ (10 / 4 : ℝ) * (1 / 500 : ℝ) ^ 2 * ∑ i : Fin 10, ‖d i‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hrad i]
    have h1 : ‖d i‖ ^ 2 ≤ (1 / 500 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hd_le i) 2
    nlinarith [sq_nonneg ‖d i‖]
  have hE_diff : coulombEnergy10 y' - coulombEnergy10 P =
      ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, (phi ⟪y' i, y' j⟫ - phi ⟪P i, P j⟫) := by
    unfold coulombEnergy10
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [inv_norm_eq_phi (hy'u i) (hy'u j), inv_norm_eq_phi (hPu i) (hPu j)]
  have hphi_eq_val : ∀ i : Fin 10, ∀ j ∈ Finset.Ioi i,
      phi ⟪P i, P j⟫ ^ 3 = phiVal zStar (nodeOf10 i.val j.val) ^ 3 := by
    intro i j hj
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    rw [gsdPt_inner zStar hzsq i j hij, phi_nuOf10_eq_phiVal zStar hz0 hz1 _ (nodeOf10_lt7 i j hij)]
  have hsum_breg := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (hj : j ∈ Finset.Ioi i) => hpair_breg i j hj
  have hE_ge_Q : Q_pen zStar d - (10 * ∑ i : Fin 10, ⟪P i, d i⟫ ^ 2)
      - 110 * ((1 / 500 : ℝ) ^ 2 / 2 * (9 * ∑ i : Fin 10, ‖d i‖ ^ 2)) ≤
      coulombEnergy10 y' - coulombEnergy10 P := by
    rw [hE_diff]
    have hsplit : ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, (phi ⟪y' i, y' j⟫ - phi ⟪P i, P j⟫) =
        (∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, phi ⟪P i, P j⟫ ^ 3 * (⟪P i, d j⟫ + ⟪d i, P j⟫))
        + (∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, phi ⟪P i, P j⟫ ^ 3 * ⟪d i, d j⟫)
        + (∑ i : Fin 10, ∑ j ∈ Finset.Ioi i,
            (phi ⟪y' i, y' j⟫ - phi ⟪P i, P j⟫ - phi ⟪P i, P j⟫ ^ 3 * ((⟪P i, d j⟫ + ⟪d i, P j⟫) + ⟪d i, d j⟫))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hq_rew : ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, phi ⟪P i, P j⟫ ^ 3 * ⟪d i, d j⟫ =
        ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, phiVal zStar (nodeOf10 i.val j.val) ^ 3 * ⟪d i, d j⟫ :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by rw [hphi_eq_val i j hj]
    have hsub_sum : ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i,
        (ac5Val zStar (nodeOf10 i.val j.val) * (⟪P i, d j⟫ + ⟪d i, P j⟫) ^ 2
          - 110 * ((1 / 500 : ℝ) ^ 2 / 2 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2))) =
        (∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, ac5Val zStar (nodeOf10 i.val j.val) * (⟪P i, d j⟫ + ⟪d i, P j⟫) ^ 2)
        - 110 * ((1 / 500 : ℝ) ^ 2 / 2 * (9 * ∑ i : Fin 10, ‖d i‖ ^ 2)) := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_d2]
    unfold Q_pen
    rw [hrot0 0 1, hrot0 0 2, hrot0 1 2]
    rw [hsplit, hlin_id, hq_rew]
    rw [hsub_sum] at hsum_breg
    linarith
  have hH := hessian_lower_bound hzLo hzHi d
  have hSnn : 0 ≤ ∑ i : Fin 10, ‖d i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcoerc : (1 / 200 : ℝ) * ∑ i : Fin 10, ‖d i‖ ^ 2 ≤ coulombEnergy10 y - coulombEnergy10 P := by
    rw [← hEy']
    linarith [hE_ge_Q, hH, hnorm_pen, hSnn]
  refine ⟨by linarith, fun heq => ⟨g.symm, fun i => ?_⟩⟩
  have hS0 : ∑ j : Fin 10, ‖d j‖ ^ 2 = 0 := by linarith
  have hi0 : ‖d i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).1 hS0 i (Finset.mem_univ i)
  have hdi : d i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
  have hgy : g (y i) = P i := sub_eq_zero.mp hdi
  dsimp only [P] at hgy
  rw [← hgy]; simp

end ThomsonN10.StageB.LocalMinL6
