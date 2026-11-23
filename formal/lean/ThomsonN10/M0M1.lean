import Mathlib

/-!
# Thomson N = 10 — Elementary Lower Bounds `M0` (`45/2`) and `M1` (`517/16`)

Self-contained kernel-checked proofs of:
- `m0_lower_bound`: for every `x : Fin 10 → EuclideanSpace ℝ (Fin 3)` on the unit sphere with
  pairwise distinct points, `∑ i, ∑ j ∈ Ioi i, ‖x i - x j‖⁻¹ ≥ 45 / 2`.
- `m1_lower_bound`: for every such configuration, `∑ i, ∑ j ∈ Ioi i, ‖x i - x j‖⁻¹ ≥ 517 / 16`
  (in fact `≥ 162 / 5 = 32.4`), via a degree-3 Legendre polynomial minorant
  `f(t) = (4/5) P₀(t) + (23/50) P₁(t) + (1/5) P₂(t) + (3/50) P₃(t)` and explicit positive-definite
  tensor decompositions of `P₁, P₂, P₃` on `S²`.
-/

namespace ThomsonN10.M0M1

open Finset Real
open scoped RealInnerProductSpace

abbrev R3 := EuclideanSpace ℝ (Fin 3)

noncomputable def energy10 (x : Fin 10 → R3) : ℝ :=
  ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, ‖x i - x j‖⁻¹

/-! ## Milestone M0: `45 / 2` -/

theorem m0_lower_bound {x : Fin 10 → R3} (hu : ∀ i, ‖x i‖ = 1) (hinj : Function.Injective x) :
    (45 / 2 : ℝ) ≤ energy10 x := by
  unfold energy10
  have hpair : ∀ i : Fin 10, ∀ j ∈ Finset.Ioi i, (2 : ℝ)⁻¹ ≤ ‖x i - x j‖⁻¹ := by
    intro i j hj
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    have hpos : 0 < ‖x i - x j‖ := norm_sub_pos_iff.mpr (fun h => hij (hinj h))
    have hle : ‖x i - x j‖ ≤ 2 := by
      calc ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le (x i) (x j)
        _ = 1 + 1 := by rw [hu i, hu j]
        _ = 2 := by norm_num
    exact inv_anti₀ hpos hle
  have hsum : ∑ i : Fin 10, ∑ _j ∈ Finset.Ioi i, (2 : ℝ)⁻¹ ≤
      ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, ‖x i - x j‖⁻¹ :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hpair i j hj
  have hcnt : (∑ i : Fin 10, (Finset.Ioi i).card : ℕ) = 45 := by decide
  have hval : (∑ i : Fin 10, ∑ _j ∈ Finset.Ioi i, (2 : ℝ)⁻¹) = 45 / 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_mul]
    have hcnt' : (∑ i : Fin 10, ((Finset.Ioi i).card : ℝ)) = 45 := by exact_mod_cast hcnt
    rw [hcnt']
    ring
  linarith

/-! ## Milestone M1: `517 / 16` via Degree-3 Legendre Minorant -/

private noncomputable def P1 (t : ℝ) : ℝ := t
private noncomputable def P2 (t : ℝ) : ℝ := (3 * t ^ 2 - 1) / 2
private noncomputable def P3 (t : ℝ) : ℝ := (5 * t ^ 3 - 3 * t) / 2

private noncomputable def fM1 (t : ℝ) : ℝ :=
  (4 / 5 : ℝ) + (23 / 50 : ℝ) * P1 t + (1 / 5 : ℝ) * P2 t + (3 / 50 : ℝ) * P3 t

private lemma inner_R3_expand (u v : R3) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, mul_comm]

private lemma norm_sq_unit_expand {u : R3} (hu : ‖u‖ = 1) :
    u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  have h : ‖u‖ ^ 2 = ⟪u, u⟫ := (real_inner_self_eq_norm_sq u).symm
  rw [hu, inner_R3_expand] at h
  linarith

private lemma P1_sum_nonneg (x : Fin 10 → R3) :
    0 ≤ ∑ i : Fin 10, ∑ j : Fin 10, P1 ⟪x i, x j⟫ := by
  have heq : ∑ i : Fin 10, ∑ j : Fin 10, P1 ⟪x i, x j⟫ =
      ∑ a : Fin 3, (∑ i : Fin 10, x i a) ^ 2 := by
    simp only [P1, inner_R3_expand, Fin.sum_univ_three, sq, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_add_distrib]
    ac_rfl
  rw [heq]
  exact Finset.sum_nonneg fun a _ => sq_nonneg _

private lemma P2_sum_nonneg {x : Fin 10 → R3} (hu : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i : Fin 10, ∑ j : Fin 10, P2 ⟪x i, x j⟫ := by
  let S : Fin 3 → Fin 3 → R3 → ℝ := fun a b u => 3 * u a * u b - if a = b then 1 else 0
  have hker : ∀ i j : Fin 10,
      6 * P2 ⟪x i, x j⟫ = ∑ a : Fin 3, ∑ b : Fin 3, S a b (x i) * S a b (x j) := by
    intro i j
    have hi := norm_sq_unit_expand (hu i)
    have hj := norm_sq_unit_expand (hu j)
    simp only [P2, S, inner_R3_expand, Fin.sum_univ_three, Fin.isValue]
    norm_num
    linear_combination 3 * hi + 3 * hj
  have hsum : 6 * (∑ i : Fin 10, ∑ j : Fin 10, P2 ⟪x i, x j⟫) =
      ∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 10, S a b (x i)) ^ 2 := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, hker]
    have hsw : ∀ (f : Fin 10 → Fin 10 → Fin 3 → Fin 3 → ℝ),
        (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
      intro f
      calc ∑ i, ∑ j, ∑ a, ∑ b, f i j a b
          = ∑ i, ∑ a, ∑ j, ∑ b, f i j a b :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a, ∑ i, ∑ j, ∑ b, f i j a b := Finset.sum_comm
        _ = ∑ a, ∑ i, ∑ b, ∑ j, f i j a b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hnn : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 10, S a b (x i)) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  linarith

private lemma P3_sum_nonneg {x : Fin 10 → R3} (hu : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i : Fin 10, ∑ j : Fin 10, P3 ⟪x i, x j⟫ := by
  let T : Fin 3 → Fin 3 → Fin 3 → R3 → ℝ := fun a b c u =>
    5 * u a * u b * u c
      - (if b = c then u a else 0)
      - (if a = c then u b else 0)
      - (if a = b then u c else 0)
  have hker : ∀ i j : Fin 10,
      10 * P3 ⟪x i, x j⟫ =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T a b c (x i) * T a b c (x j) := by
    intro i j
    have hi := norm_sq_unit_expand (hu i)
    have hj := norm_sq_unit_expand (hu j)
    simp only [P3, T, inner_R3_expand, Fin.sum_univ_three, Fin.isValue]
    norm_num
    linear_combination
      15 * (x i 0 * x j 0 + x i 1 * x j 1 + x i 2 * x j 2) * hi
      + 15 * (x i 0 * x j 0 + x i 1 * x j 1 + x i 2 * x j 2) * hj
  have hsum : 10 * (∑ i : Fin 10, ∑ j : Fin 10, P3 ⟪x i, x j⟫) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (∑ i : Fin 10, T a b c (x i)) ^ 2 := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, hker]
    -- Swap sums cleanly using sum_comm
    have hsw : ∀ (f : Fin 10 → Fin 10 → Fin 3 → Fin 3 → Fin 3 → ℝ),
        (∑ i, ∑ j, ∑ a, ∑ b, ∑ c, f i j a b c) =
        ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, f i j a b c := by
      intro f
      calc ∑ i, ∑ j, ∑ a, ∑ b, ∑ c, f i j a b c
          = ∑ i, ∑ a, ∑ j, ∑ b, ∑ c, f i j a b c :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a, ∑ i, ∑ j, ∑ b, ∑ c, f i j a b c := Finset.sum_comm
        _ = ∑ a, ∑ i, ∑ b, ∑ j, ∑ c, f i j a b c :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ i, ∑ j, ∑ c, f i j a b c :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ i, ∑ c, ∑ j, f i j a b c :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, f i j a b c :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hnn : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (∑ i : Fin 10, T a b c (x i)) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => sq_nonneg _
  linarith

private lemma minorant_poly_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ 1 - 2 * y * fM1 (1 - 2 * y ^ 2) := by
  have h50 : 50 * (1 - 2 * y * fM1 (1 - 2 * y ^ 2)) =
      120 * (y + 3211 / 2500) *
        ((y ^ 3 - 3211 / 5000 * y ^ 2 - 4179 / 5000 * y + 13 / 25) ^ 2 +
         (-1599 / 2500 * y ^ 2 + 3993 / 5000 * y - 231 / 1000) ^ 2) +
      (-16923 / 625000 * y ^ 5 - 566397 / 62500000 * y ^ 4 + 4835477 / 156250000 * y ^ 3
       + 2109009 / 156250000 * y ^ 2 - 1923671 / 156250000 * y + 6210287 / 62500000) := by
    unfold fM1 P1 P2 P3
    ring
  have h1 : 0 ≤ 120 * (y + 3211 / 2500) *
      ((y ^ 3 - 3211 / 5000 * y ^ 2 - 4179 / 5000 * y + 13 / 25) ^ 2 +
       (-1599 / 2500 * y ^ 2 + 3993 / 5000 * y - 231 / 1000) ^ 2) := by
    positivity
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  have hy3 : y ^ 3 ≤ 1 := by nlinarith
  have hy4 : y ^ 4 ≤ 1 := by nlinarith
  have hy5 : y ^ 5 ≤ 1 := by nlinarith
  have hy2n : 0 ≤ y ^ 2 := by positivity
  have hy3n : 0 ≤ y ^ 3 := by positivity
  have hrem : 0 ≤ -16923 / 625000 * y ^ 5 - 566397 / 62500000 * y ^ 4
      + 4835477 / 156250000 * y ^ 3 + 2109009 / 156250000 * y ^ 2
      - 1923671 / 156250000 * y + 6210287 / 62500000 := by
    nlinarith
  linarith

private lemma fM1_le_inv_norm {u v : R3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) :
    fM1 ⟪u, v⟫ ≤ ‖u - v‖⁻¹ := by
  have hdist_sq : ‖u - v‖ ^ 2 = 2 - 2 * ⟪u, v⟫ := by
    rw [norm_sub_sq_real, hu, hv]; ring
  have hdist_pos : 0 < ‖u - v‖ := norm_sub_pos_iff.mpr hne
  have hdist_le : ‖u - v‖ ≤ 2 := by
    calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
      _ = 1 + 1 := by rw [hu, hv]
      _ = 2 := by norm_num
  set y : ℝ := ‖u - v‖ / 2
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by dsimp only [y]; linarith
  have ht : ⟪u, v⟫ = 1 - 2 * y ^ 2 := by
    have : 4 * y ^ 2 = 2 - 2 * ⟪u, v⟫ := by
      dsimp only [y]; linarith [hdist_sq]
    linarith
  have hpoly := minorant_poly_nonneg hy0 hy1
  rw [← ht] at hpoly
  have h2y : 2 * y = ‖u - v‖ := by dsimp only [y]; ring
  rw [h2y] at hpoly
  rw [← one_div, le_div_iff₀ hdist_pos]
  linarith

theorem m1_lower_bound {x : Fin 10 → R3} (hu : ∀ i, ‖x i‖ = 1) (hinj : Function.Injective x) :
    (517 / 16 : ℝ) ≤ energy10 x := by
  unfold energy10
  -- Step 1: pair bound
  have hE : ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, fM1 ⟪x i, x j⟫ ≤
      ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, ‖x i - x j‖⁻¹ :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
      fM1_le_inv_norm (hu i) (hu j) (fun h => ne_of_lt (Finset.mem_Ioi.mp hj) (hinj h))
  -- Step 2: double sum symmetry: 2 * ∑_{i<j} f(t_ij) + ∑_i f(1) = ∑_{i,j} f(t_ij)
  have hsym : 2 * (∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, fM1 ⟪x i, x j⟫) +
      ∑ i : Fin 10, fM1 ⟪x i, x i⟫ =
      ∑ i : Fin 10, ∑ j : Fin 10, fM1 ⟪x i, x j⟫ := by
    have hrow : ∀ i : Fin 10, ∑ j : Fin 10, fM1 ⟪x i, x j⟫ =
        fM1 ⟪x i, x i⟫ + (∑ j ∈ Finset.Ioi i, fM1 ⟪x i, x j⟫)
        + ∑ j ∈ Finset.Iio i, fM1 ⟪x i, x j⟫ := by
      intro i
      have huniv : (Finset.univ : Finset (Fin 10)) = insert i (Finset.Ioi i ∪ Finset.Iio i) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi,
          Finset.mem_Iio, true_iff]; exact eq_or_ne j i |>.imp_right lt_or_gt_of_ne |>.imp_right Or.symm
      have hnot : i ∉ Finset.Ioi i ∪ Finset.Iio i := by simp
      have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
      rw [huniv, Finset.sum_insert hnot, Finset.sum_union hdisj]; ring
    simp_rw [hrow, Finset.sum_add_distrib]
    have hflip : ∑ i : Fin 10, ∑ j ∈ Finset.Iio i, fM1 ⟪x i, x j⟫ =
        ∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, fM1 ⟪x i, x j⟫ := by
      have eIio : ∀ i : Fin 10, ∑ j ∈ Finset.Iio i, fM1 ⟪x i, x j⟫ =
          ∑ j : Fin 10, if j < i then fM1 ⟪x i, x j⟫ else 0 := by
        intro i; rw [← Finset.sum_filter]; congr 1; ext j; simp
      have eIoi : ∀ i : Fin 10, ∑ j ∈ Finset.Ioi i, fM1 ⟪x i, x j⟫ =
          ∑ j : Fin 10, if i < j then fM1 ⟪x i, x j⟫ else 0 := by
        intro i; rw [← Finset.sum_filter]; congr 1; ext j; simp
      simp_rw [eIio, eIoi]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        by_cases h : j < i <;> simp [h, real_inner_comm]
    linarith
  -- Step 3: diagonal sum = 10 * fM1 1 = 10 * (76/50) = 76/5
  have hdiag : ∑ i : Fin 10, fM1 ⟪x i, x i⟫ = 76 / 5 := by
    have h1 : ∀ i : Fin 10, fM1 ⟪x i, x i⟫ = 76 / 50 := by
      intro i
      rw [real_inner_self_eq_norm_sq, hu i]
      unfold fM1 P1 P2 P3; norm_num
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  -- Step 4: full double sum >= 100 * (4/5) = 80
  have hfull : (80 : ℝ) ≤ ∑ i : Fin 10, ∑ j : Fin 10, fM1 ⟪x i, x j⟫ := by
    have hexp : ∑ i : Fin 10, ∑ j : Fin 10, fM1 ⟪x i, x j⟫ =
        80 + (23 / 50 : ℝ) * (∑ i : Fin 10, ∑ j : Fin 10, P1 ⟪x i, x j⟫)
           + (1 / 5 : ℝ) * (∑ i : Fin 10, ∑ j : Fin 10, P2 ⟪x i, x j⟫)
           + (3 / 50 : ℝ) * (∑ i : Fin 10, ∑ j : Fin 10, P3 ⟪x i, x j⟫) := by
      simp only [fM1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hexp]
    have h1 := P1_sum_nonneg x
    have h2 := P2_sum_nonneg hu
    have h3 := P3_sum_nonneg hu
    linarith
  linarith

end ThomsonN10.M0M1
