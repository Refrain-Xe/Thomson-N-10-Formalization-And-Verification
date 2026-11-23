import ThomsonN10.StageB.RigidityL45Data
import ThomsonN10.StageB.LocalMinL6

/-!
# Thomson N = 10 Stage B — Modules 4 & 5: Elementary Gram Rigidity (`L4`) & Gram-Schmidt Alignment (`L5`)

Zero-DFS combinatorial rigidity and zero-SVD explicit `O(3)` alignment:
1. `l4_combinatorial_rigidity`: from the 7-tube forcing hypothesis and at least one near-antipodal pair
   (`⟪x i₀, x j₀⟫ < -4/5`), produces a permutation `σ : Equiv.Perm (Fin 10)` such that every pair
   `(i, j)` (`i ≠ j`) of `y := x ∘ σ` lies in `tubeIv (nodeOf10 i.val j.val)`.
2. `l5_gram_schmidt_alignment`: from `y` satisfying the `nodeOf10` tube pattern, explicitly constructs
   an orthonormal frame `(e1, e2, e3)` from `(y 8, y 4, y 5)` giving a linear isometry `g : R3 ≃ₗᵢ[ℝ] R3`
   with `∑ i : Fin 10, ‖g (y i) - gsdPt z i‖ ^ 2 ≤ (1 / 500) ^ 2`.
-/

set_option maxHeartbeats 12000000

namespace ThomsonN10.StageB.RigidityL45

open Finset Matrix ThomsonN10.StageB ThomsonN10.StageB.LocalMinL6Data ThomsonN10.StageB.LocalMinL6
open ThomsonN10.StageB.RigidityL45Data
open scoped RealInnerProductSpace Matrix

/-! ## Section 1: Soundness of `i8Sq`, `i8DivPos`, `i8SqrtPos`, `i8Det3`, `i8Det4` -/

private lemma i8Sq_sound {I : Iv8} {x : ℝ} (hx : I.inR x) : (i8Sq I).inR (x ^ 2) := by
  unfold i8Sq
  split_ifs with h0
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    set m : ℤ := max (-I.lo) I.hi
    have hm1 : -I.lo ≤ m := le_max_left _ _
    have hm2 : I.hi ≤ m := le_max_right _ _
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by
      have : (0 : ℤ) ≤ m := le_trans h0.2 hm2
      exact_mod_cast this
    unfold Iv8.inR at hx ⊢
    have hX_abs : |100000000 * x| ≤ (m : ℝ) := by
      rw [abs_le]
      have hm1R : -(I.lo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm2R : (I.hi : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      constructor <;> linarith
    have hX_sq : (100000000 * x) ^ 2 ≤ (m : ℝ) ^ 2 := by
      rw [← sq_abs (100000000 * x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hX_abs 2
    have hdiv : m * m ≤ S8 * (-Int.ediv (-(m * m)) S8) := by
      change m * m ≤ S8 * (-((-(m * m)) / S8))
      have he := Int.mul_ediv_add_emod (-(m * m)) S8
      have hm := Int.emod_nonneg (-(m * m)) (b := S8) (by norm_num [S8])
      linarith
    have hdivR : (m : ℝ) * (m : ℝ) ≤ (100000000 : ℝ) * ((-Int.ediv (-(m * m)) S8 : ℤ) : ℝ) := by
      have h := (Int.cast_le (R := ℝ)).mpr hdiv
      rw [Int.cast_mul, Int.cast_mul, show (S8 : ℝ) = 100000000 by norm_num [S8]] at h
      exact h
    constructor
    · simp only [Int.cast_zero]; positivity
    · nlinarith [sq_nonneg x]
  · rw [sq]; exact i8Mul_sound hx hx

private lemma i8DivPos_sound {I J : Iv8} {x y : ℝ} (hJpos : 0 < J.lo)
    (hx : I.inR x) (hy : J.inR y) : (i8DivPos I J).inR (x / y) := by
  unfold Iv8.inR at hx hy ⊢
  set X : ℝ := 100000000 * x
  set Y : ℝ := 100000000 * y
  have hJlo_pos : (0 : ℝ) < (J.lo : ℝ) := by exact_mod_cast hJpos
  have hY_pos : 0 < Y := lt_of_lt_of_le hJlo_pos hy.1
  have hJhi_pos : (0 : ℝ) < (J.hi : ℝ) := lt_of_lt_of_le hY_pos hy.2
  have hJhi_Z : 0 < J.hi := by
    have : (0 : ℝ) < (J.hi : ℝ) := hJhi_pos
    exact_mod_cast this
  have hxy : 100000000 * (x / y) = (X * 100000000) / Y := by
    dsimp only [X, Y]; field_simp
  have hed_lo : ∀ (a b : ℤ), 0 < b → (Int.ediv a b : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
    intro a b hb
    have h1 : b * Int.ediv a b ≤ a := by
      change b * (a / b) ≤ a
      have he := Int.mul_ediv_add_emod a b
      have hm := Int.emod_nonneg a (ne_of_gt hb)
      linarith
    have h1R := (Int.cast_le (R := ℝ)).mpr h1
    push_cast at h1R; linarith
  have hed_hi : ∀ (a b : ℤ), 0 < b → (a : ℝ) ≤ ((-Int.ediv (-a) b : ℤ) : ℝ) * (b : ℝ) := by
    intro a b hb
    have h1 : a ≤ b * (-Int.ediv (-a) b) := by
      change a ≤ b * (-((-a) / b))
      have he := Int.mul_ediv_add_emod (-a) b
      have hm := Int.emod_nonneg (-a) (ne_of_gt hb)
      linarith
    have h1R := (Int.cast_le (R := ℝ)).mpr h1
    rw [Int.cast_mul] at h1R; linarith
  unfold i8DivPos
  simp only []
  rw [hxy]
  constructor
  · rw [le_div_iff₀ hY_pos]
    by_cases hIlo : 0 ≤ (I.lo : ℝ)
    · have h1 : ((min (min (Int.ediv (I.lo * S8) J.lo) (Int.ediv (I.lo * S8) J.hi))
            (min (Int.ediv (I.hi * S8) J.lo) (Int.ediv (I.hi * S8) J.hi)) : ℤ) : ℝ) ≤
            (Int.ediv (I.lo * S8) J.hi : ℝ) := by
        exact_mod_cast le_trans (min_le_left _ _) (min_le_right _ _)
      have h2 := hed_lo (I.lo * S8) J.hi hJhi_Z
      rw [Int.cast_mul, show (S8 : ℝ) = 100000000 by norm_num [S8]] at h2
      have h3 : (Int.ediv (I.lo * S8) J.hi : ℝ) * Y ≤ (I.lo : ℝ) * 100000000 := by
        have hnn : (0 : ℝ) ≤ (Int.ediv (I.lo * S8) J.hi : ℝ) := by
          have hIloZ : 0 ≤ I.lo := by exact_mod_cast hIlo
          exact_mod_cast Int.ediv_nonneg (mul_nonneg hIloZ (by norm_num [S8])) hJhi_Z.le
        nlinarith [hy.2]
      nlinarith [hx.1]
    · push Not at hIlo
      have h1 : ((min (min (Int.ediv (I.lo * S8) J.lo) (Int.ediv (I.lo * S8) J.hi))
            (min (Int.ediv (I.hi * S8) J.lo) (Int.ediv (I.hi * S8) J.hi)) : ℤ) : ℝ) ≤
            (Int.ediv (I.lo * S8) J.lo : ℝ) := by
        exact_mod_cast le_trans (min_le_left _ _) (min_le_left _ _)
      have h2 := hed_lo (I.lo * S8) J.lo hJpos
      rw [Int.cast_mul, show (S8 : ℝ) = 100000000 by norm_num [S8]] at h2
      have hneg : (Int.ediv (I.lo * S8) J.lo : ℝ) ≤ 0 := by nlinarith
      nlinarith [hx.1, hy.1]
  · rw [div_le_iff₀ hY_pos]
    by_cases hIhi : 0 ≤ (I.hi : ℝ)
    · have h1 : ((-Int.ediv (-(I.hi * S8)) J.lo : ℤ) : ℝ) ≤
          ((max (max (-Int.ediv (-(I.lo * S8)) J.lo) (-Int.ediv (-(I.lo * S8)) J.hi))
               (max (-Int.ediv (-(I.hi * S8)) J.lo) (-Int.ediv (-(I.hi * S8)) J.hi)) : ℤ) : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
      have h2 := hed_hi (I.hi * S8) J.lo hJpos
      rw [Int.cast_mul, show (S8 : ℝ) = 100000000 by norm_num [S8]] at h2
      have hnn : 0 ≤ ((-Int.ediv (-(I.hi * S8)) J.lo : ℤ) : ℝ) := by nlinarith
      nlinarith [hx.2, hy.1]
    · push Not at hIhi
      have h1 : ((-Int.ediv (-(I.hi * S8)) J.hi : ℤ) : ℝ) ≤
          ((max (max (-Int.ediv (-(I.lo * S8)) J.lo) (-Int.ediv (-(I.lo * S8)) J.hi))
               (max (-Int.ediv (-(I.hi * S8)) J.lo) (-Int.ediv (-(I.hi * S8)) J.hi)) : ℤ) : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
      have h2 := hed_hi (I.hi * S8) J.hi hJhi_Z
      rw [Int.cast_mul, show (S8 : ℝ) = 100000000 by norm_num [S8]] at h2
      have hneg : ((-Int.ediv (-(I.hi * S8)) J.hi : ℤ) : ℝ) ≤ 0 := by
        have hIhiZ : I.hi ≤ 0 := by exact_mod_cast hIhi.le
        have hpos_neg : 0 ≤ -(I.hi * S8) := by nlinarith [show (0 : ℤ) ≤ S8 by norm_num [S8]]
        have hd_nn : 0 ≤ Int.ediv (-(I.hi * S8)) J.hi := Int.ediv_nonneg hpos_neg hJhi_Z.le
        have : -Int.ediv (-(I.hi * S8)) J.hi ≤ 0 := by omega
        exact_mod_cast this
      nlinarith [hx.2, hy.2]

private lemma i8SqrtPos_sound {I : Iv8} {x : ℝ} (hIpos : 0 < I.lo) (hx : I.inR x) :
    (i8SqrtPos I).inR (Real.sqrt x) := by
  unfold Iv8.inR at hx ⊢
  have hIloR : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hIpos
  have hx_pos : 0 < x := by linarith [hx.1]
  have hIhi_nn : 0 ≤ I.hi := by
    have : (0 : ℝ) ≤ (I.hi : ℝ) := by linarith [hx.1, hx.2]
    exact_mod_cast this
  have hsq_eq : (100000000 * Real.sqrt x) ^ 2 = (100000000 * x) * 100000000 := by
    rw [mul_pow, Real.sq_sqrt hx_pos.le]; ring
  unfold i8SqrtPos
  simp only []
  constructor
  · have hlo_sq : (Nat.sqrt (I.lo.toNat * S8.toNat)) ^ 2 ≤ I.lo.toNat * S8.toNat := by
      simpa [sq] using Nat.sqrt_le (I.lo.toNat * S8.toNat)
    have hlo_sqR : ((Nat.sqrt (I.lo.toNat * S8.toNat) : ℕ) : ℝ) ^ 2 ≤ (I.lo : ℝ) * 100000000 := by
      have h := (Nat.cast_le (α := ℝ)).mpr hlo_sq
      rw [Nat.cast_pow, Nat.cast_mul, show ((I.lo.toNat : ℕ) : ℝ) = (I.lo : ℝ) by
            exact_mod_cast Int.toNat_of_nonneg hIpos.le,
          show ((S8.toNat : ℕ) : ℝ) = 100000000 by norm_num [S8]] at h
      exact h
    simp only [Int.cast_natCast]
    nlinarith [hx.1, hsq_eq, Real.sqrt_nonneg x, Nat.cast_nonneg (α := ℝ) (Nat.sqrt (I.lo.toNat * S8.toNat))]
  · set h0 : ℕ := Nat.sqrt (I.hi.toNat * S8.toNat)
    have hhi_sq : I.hi.toNat * S8.toNat ≤
        (if h0 * h0 < I.hi.toNat * S8.toNat then h0 + 1 else h0) ^ 2 := by
      split_ifs with hlt
      · have := Nat.lt_succ_sqrt (I.hi.toNat * S8.toNat)
        change I.hi.toNat * S8.toNat < (h0 + 1) * (h0 + 1) at this
        simpa [sq] using this.le
      · push Not at hlt; simpa [sq] using hlt
    have hhi_sqR : (I.hi : ℝ) * 100000000 ≤
        (((if h0 * h0 < I.hi.toNat * S8.toNat then (h0 + 1 : ℤ) else (h0 : ℤ)) : ℤ) : ℝ) ^ 2 := by
      have h := (Nat.cast_le (α := ℝ)).mpr hhi_sq
      rw [Nat.cast_pow, Nat.cast_mul, show ((I.hi.toNat : ℕ) : ℝ) = (I.hi : ℝ) by
            exact_mod_cast Int.toNat_of_nonneg hIhi_nn,
          show ((S8.toNat : ℕ) : ℝ) = 100000000 by norm_num [S8]] at h
      split_ifs at h ⊢ <;> push_cast at h ⊢ <;> exact h
    have hhi_nn : (0 : ℝ) ≤ (((if h0 * h0 < I.hi.toNat * S8.toNat then (h0 + 1 : ℤ) else (h0 : ℤ)) : ℤ) : ℝ) := by
      split_ifs <;> positivity
    nlinarith [hx.2, hsq_eq, Real.sqrt_nonneg x]

private lemma i8Det3_sound {Ia Ib Ic : Iv8} {a b c : ℝ}
    (ha : Ia.inR a) (hb : Ib.inR b) (hc : Ic.inR c) :
    (i8Det3 Ia Ib Ic).inR (detG a b c) := by
  have h1 := i8Sub_sound
    (i8Add_sound i8One_sound (i8Scale_sound 2 (i8Mul_sound (i8Mul_sound ha hb) hc)))
    (i8Add_sound (i8Add_sound (i8Sq_sound ha) (i8Sq_sound hb)) (i8Sq_sound hc))
  unfold i8Det3 detG
  convert h1 using 1
  push_cast; ring

private lemma i8Det4_sound {I01 I02 I03 I12 I13 I23 : Iv8} {g01 g02 g03 g12 g13 g23 : ℝ}
    (h01 : I01.inR g01) (h02 : I02.inR g02) (h03 : I03.inR g03)
    (h12 : I12.inR g12) (h13 : I13.inR g13) (h23 : I23.inR g23) :
    (i8Det4 I01 I02 I03 I12 I13 I23).inR (det4 g01 g02 g03 g12 g13 g23) := by
  have hs2 := i8Add_sound (i8Add_sound (i8Sq_sound h01) (i8Sq_sound h02))
    (i8Add_sound (i8Sq_sound h03) (i8Add_sound (i8Sq_sound h12) (i8Add_sound (i8Sq_sound h13) (i8Sq_sound h23))))
  have hs3 := i8Add_sound
    (i8Add_sound (i8Mul_sound (i8Mul_sound h01 h02) h12) (i8Mul_sound (i8Mul_sound h01 h03) h13))
    (i8Add_sound (i8Mul_sound (i8Mul_sound h02 h03) h23) (i8Mul_sound (i8Mul_sound h12 h13) h23))
  have hp1 := i8Mul_sound h01 h23
  have hp2 := i8Mul_sound h02 h13
  have hp3 := i8Mul_sound h03 h12
  have hs4a := i8Add_sound (i8Sq_sound hp1) (i8Add_sound (i8Sq_sound hp2) (i8Sq_sound hp3))
  have hs4b := i8Add_sound (i8Mul_sound hp1 hp2) (i8Add_sound (i8Mul_sound hp1 hp3) (i8Mul_sound hp2 hp3))
  have hall := i8Sub_sound (i8Add_sound (i8Add_sound (i8Sub_sound i8One_sound hs2) (i8Scale_sound 2 hs3)) hs4a)
    (i8Scale_sound 2 hs4b)
  unfold i8Det4 det4
  convert hall using 1
  push_cast; ring

/-! ## Section 2: L4 Elementary Gram `det3` / `det4` Combinatorial Rigidity (Zero DFS) -/

private lemma tubeIv_mono_lo {a b : ℕ} (hab : a ≤ b) (hb : b < 7) :
    (tubeIv a).lo ≤ (tubeIv b).lo := by
  have h1 : ∀ k : ℕ, k < 6 → (tubeIv k).lo ≤ (tubeIv (k + 1)).lo := by
    intro k hk
    interval_cases k <;> decide
  induction hab with
  | refl => exact le_refl _
  | step h ih => exact le_trans (ih (by omega)) (h1 _ (by omega))

private lemma tubeIv_lt_of_lt {a b : ℕ} (hab : a < b) (hb : b < 7) :
    (tubeIv a).hi < (tubeIv b).lo := by
  have hstep := tubeIv_disjoint_ok.1 ⟨a, by omega⟩
  have hmono := tubeIv_mono_lo (show a + 1 ≤ b by omega) hb
  exact lt_of_lt_of_le hstep hmono

private lemma tubeIv_unique {a b : Fin 7} {t : ℝ}
    (ha : (tubeIv a.1).inR t) (hb : (tubeIv b.1).inR t) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · have hsep : ((tubeIv a.1).hi : ℝ) < ((tubeIv b.1).lo : ℝ) := by
      exact_mod_cast tubeIv_lt_of_lt hlt b.isLt
    unfold Iv8.inR at ha hb; linarith
  · have hsep : ((tubeIv b.1).hi : ℝ) < ((tubeIv a.1).lo : ℝ) := by
      exact_mod_cast tubeIv_lt_of_lt hgt a.isLt
    unfold Iv8.inR at ha hb; linarith

private lemma tube_in_tubeIv {z : ℝ} (hzLo : (zStarLo : ℝ) ≤ z) (hzHi : z ≤ (zStarHi : ℝ))
    {t : ℝ} (ht_lo : -1 ≤ t)
    (htube : (t ≤ -1 + 1 / 10000000) ∨ ∃ k : ℕ, 1 ≤ k ∧ k < 7 ∧ |t - nuOf10 k z| ≤ 1 / 20000) :
    ∃ k : Fin 7, (tubeIv k.1).inR t := by
  have hzLo0 : (0 : ℝ) < (zStarLo : ℝ) := by exact_mod_cast zStar_bounds.1
  have hz0 : 0 < z := lt_of_lt_of_le hzLo0 hzLo
  obtain ⟨hs2l, hs2h, hs2p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := env_sq_ok
  have hs2_lo : (s2Lo : ℝ) ≤ Real.sqrt 2 := sqrt_lo_le hs2p (by exact_mod_cast hs2l)
  have hs2_hi : Real.sqrt 2 ≤ (s2Hi : ℝ) := sqrt_le_hi (by norm_num [s2Hi]) (by exact_mod_cast hs2h)
  have h1mz_lo : (0 : ℝ) ≤ 1 - (zStarHi : ℝ) ^ 2 := by norm_num [zStarHi]
  have hprod_lo : (1 - (zStarHi : ℝ) ^ 2) * (s2Lo : ℝ) ≤ (1 - z ^ 2) * Real.sqrt 2 :=
    mul_le_mul (by nlinarith) hs2_lo (by exact_mod_cast hs2p.le) (by nlinarith)
  have hprod_hi : (1 - z ^ 2) * Real.sqrt 2 ≤ (1 - (zStarLo : ℝ) ^ 2) * (s2Hi : ℝ) :=
    mul_le_mul (by nlinarith) hs2_hi (Real.sqrt_nonneg 2) (by nlinarith)
  have hbr := tubeIv_bridge_ok
  rcases htube with h0 | ⟨k, hk1, hk7, htk⟩
  · refine ⟨⟨0, by omega⟩, ?_⟩
    unfold Iv8.inR
    have h1 := (Rat.cast_le (K := ℝ)).mpr hbr.1; push_cast at h1
    have h2 := (Rat.cast_le (K := ℝ)).mpr hbr.2.1; push_cast at h2
    constructor <;> linarith
  · refine ⟨⟨k, hk7⟩, ?_⟩
    rw [abs_le] at htk
    unfold Iv8.inR
    interval_cases k
    · have h1 := (Rat.cast_le (K := ℝ)).mpr hbr.2.2.1; push_cast at h1
      have h2 := (Rat.cast_le (K := ℝ)).mpr hbr.2.2.2.1; push_cast at h2
      simp only [nuOf10] at htk
      constructor <;> nlinarith
    · have h1 := (Rat.cast_le (K := ℝ)).mpr hbr.2.2.2.2.1; push_cast at h1
      have h2 := (Rat.cast_le (K := ℝ)).mpr hbr.2.2.2.2.2.1; push_cast at h2
      simp only [nuOf10] at htk
      constructor <;> nlinarith
    · have h1 := (Rat.cast_le (K := ℝ)).mpr hbr.2.2.2.2.2.2.1; push_cast at h1
      have h2 := (Rat.cast_le (K := ℝ)).mpr hbr.2.2.2.2.2.2.2.1; push_cast at h2
      simp only [nuOf10] at htk
      constructor <;> linarith
    · have h1 := (Rat.cast_le (K := ℝ)).mpr hbr.2.2.2.2.2.2.2.2.1; push_cast at h1
      have h2 := (Rat.cast_le (K := ℝ)).mpr hbr.2.2.2.2.2.2.2.2.2.1; push_cast at h2
      simp only [nuOf10] at htk
      constructor <;> nlinarith
    · have h1 := (Rat.cast_le (K := ℝ)).mpr hbr.2.2.2.2.2.2.2.2.2.2.1; push_cast at h1
      have h2 := (Rat.cast_le (K := ℝ)).mpr hbr.2.2.2.2.2.2.2.2.2.2.2.1; push_cast at h2
      simp only [nuOf10] at htk
      constructor <;> nlinarith
    · have h1 := (Rat.cast_le (K := ℝ)).mpr hbr.2.2.2.2.2.2.2.2.2.2.2.2.1; push_cast at h1
      have h2 := (Rat.cast_le (K := ℝ)).mpr hbr.2.2.2.2.2.2.2.2.2.2.2.2.2; push_cast at h2
      simp only [nuOf10] at htk
      constructor <;> linarith

/-- Elementary graph-theoretic helper: any finite set `S` whose every triple of distinct vertices
has edge colors in `{(2,4,4), (4,2,4), (4,4,2)}` has cardinality `≤ 4`; and when `S.card = 4`,
its elements form a unique `4`-cycle of color `4` with diagonals of color `2`. -/
private lemma ring_card_le_four (col : Fin 10 → Fin 10 → Fin 7)
    (_hsym : ∀ i j, i ≠ j → col i j = col j i)
    (S : Finset (Fin 10))
    (htri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      ((col a b).1 = 2 ∧ (col a c).1 = 4 ∧ (col b c).1 = 4) ∨
      ((col a b).1 = 4 ∧ (col a c).1 = 2 ∧ (col b c).1 = 4) ∨
      ((col a b).1 = 4 ∧ (col a c).1 = 4 ∧ (col b c).1 = 2)) :
    S.card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨s0, hs0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  set T := S.erase s0
  have hT_card : 4 ≤ T.card := by rw [Finset.card_erase_of_mem hs0]; omega
  set T2 := T.filter (fun v => (col s0 v).1 = 2)
  set T4 := T.filter (fun v => (col s0 v).1 = 4)
  have hT2_le1 : T2.card ≤ 1 := by
    by_contra h2
    push Not at h2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    simp only [T2, T, Finset.mem_filter, Finset.mem_erase] at ha hb
    have h := htri s0 hs0 a ha.1.2 b hb.1.2 ha.1.1.symm hb.1.1.symm hab
    omega
  have hT_sub : T ⊆ T2 ∪ T4 := by
    intro v hvT
    have hT_ne : (T.erase v).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvT]; omega)
    have hv := Finset.mem_erase.mp hvT
    obtain ⟨w, hw⟩ := hT_ne
    simp only [T, Finset.mem_erase] at hw
    have h := htri s0 hs0 v hv.2 w hw.2.2 hv.1.symm hw.2.1.symm hw.1.symm
    simp only [Finset.mem_union, T2, T4, T, Finset.mem_filter, Finset.mem_erase]
    rcases h with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact Or.inl ⟨hv, h1⟩
    · exact Or.inr ⟨hv, h1⟩
    · exact Or.inr ⟨hv, h1⟩
  have hT4_ge3 : 3 ≤ T4.card := by
    have hle := Finset.card_le_card hT_sub
    have hu := Finset.card_union_le T2 T4
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T4.card)
  have hc_ne : ((T4.erase a).erase b).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩), Finset.card_erase_of_mem ha]; omega)
  obtain ⟨c, hc⟩ := hc_ne
  simp only [Finset.mem_erase] at hc
  obtain ⟨hcb, hca, hc4⟩ := hc
  simp only [T4, T, Finset.mem_filter, Finset.mem_erase] at ha hb hc4
  have h_ab := htri s0 hs0 a ha.1.2 b hb.1.2 ha.1.1.symm hb.1.1.symm hab
  have h_ac := htri s0 hs0 a ha.1.2 c hc4.1.2 ha.1.1.symm hc4.1.1.symm hca.symm
  have h_bc := htri s0 hs0 b hb.1.2 c hc4.1.2 hb.1.1.symm hc4.1.1.symm hcb.symm
  have h_abc := htri a ha.1.2 b hb.1.2 c hc4.1.2 hab hca.symm hcb.symm
  omega

private lemma ring_square_of_card_four (col : Fin 10 → Fin 10 → Fin 7)
    (hsym : ∀ i j, i ≠ j → col i j = col j i)
    (S : Finset (Fin 10)) (hcard : S.card = 4)
    (htri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      ((col a b).1 = 2 ∧ (col a c).1 = 4 ∧ (col b c).1 = 4) ∨
      ((col a b).1 = 4 ∧ (col a c).1 = 2 ∧ (col b c).1 = 4) ∨
      ((col a b).1 = 4 ∧ (col a c).1 = 4 ∧ (col b c).1 = 2)) :
    ∃ s0 s1 s2 s3 : Fin 10,
      s0 ∈ S ∧ s1 ∈ S ∧ s2 ∈ S ∧ s3 ∈ S ∧
      s0 ≠ s1 ∧ s0 ≠ s2 ∧ s0 ≠ s3 ∧ s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3 ∧
      (col s0 s2).1 = 2 ∧ (col s1 s3).1 = 2 ∧
      (col s0 s1).1 = 4 ∧ (col s1 s2).1 = 4 ∧ (col s2 s3).1 = 4 ∧ (col s3 s0).1 = 4 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hS1 : (S.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hcard]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
  have hS2 : ((S.erase a).erase b).card = 2 := by rw [Finset.card_erase_of_mem hb, hS1]
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
  have hS3 : (((S.erase a).erase b).erase c).card = 1 := by rw [Finset.card_erase_of_mem hc, hS2]
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (((S.erase a).erase b).erase c).card)
  simp only [Finset.mem_erase] at hb hc hd
  obtain ⟨hba, hbS⟩ := hb
  obtain ⟨hcb, hca, hcS⟩ := hc
  obtain ⟨hdc, hdb, hda, hdS⟩ := hd
  have h_abc := htri a ha b hbS c hcS hba.symm hca.symm hcb.symm
  have h_abd := htri a ha b hbS d hdS hba.symm hda.symm hdb.symm
  have h_acd := htri a ha c hcS d hdS hca.symm hda.symm hdc.symm
  have h_bcd := htri b hbS c hcS d hdS hcb.symm hdb.symm hdc.symm
  have hsym_da : (col d a).1 = (col a d).1 := congrArg Fin.val (hsym d a hda)
  have hsym_ca : (col c a).1 = (col a c).1 := congrArg Fin.val (hsym c a hca)
  have hsym_ba : (col b a).1 = (col a b).1 := congrArg Fin.val (hsym b a hba)
  have hsym_cb : (col c b).1 = (col b c).1 := congrArg Fin.val (hsym c b hcb)
  have hsym_db : (col d b).1 = (col b d).1 := congrArg Fin.val (hsym d b hdb)
  have hsym_dc : (col d c).1 = (col c d).1 := congrArg Fin.val (hsym d c hdc)
  rcases h_abc with ⟨hab2, hac4, hbc4⟩ | ⟨hab4, hac2, hbc4⟩ | ⟨hab4, hac4, hbc2⟩
  · -- (a, b) = 2, so (c, d) = 2! Square is (a, c, b, d)
    have hcd2 : (col c d).1 = 2 ∧ (col a d).1 = 4 ∧ (col b d).1 = 4 := by omega
    exact ⟨a, c, b, d, ha, hcS, hbS, hdS,
      hca.symm, hba.symm, hda.symm, hcb, hdc.symm, hdb.symm,
      hab2, hcd2.1, hac4, by rw [hsym_cb]; exact hbc4, hcd2.2.2, by rw [hsym_da]; exact hcd2.2.1⟩
  · -- (a, c) = 2, so (b, d) = 2! Square is (a, b, c, d)
    have hbd2 : (col b d).1 = 2 ∧ (col a d).1 = 4 ∧ (col c d).1 = 4 := by omega
    exact ⟨a, b, c, d, ha, hbS, hcS, hdS,
      hba.symm, hca.symm, hda.symm, hcb.symm, hdb.symm, hdc.symm,
      hac2, hbd2.1, hab4, hbc4, hbd2.2.2, by rw [hsym_da]; exact hbd2.2.1⟩
  · -- (b, c) = 2, so (a, d) = 2! Square is (a, b, d, c)
    have had2 : (col a d).1 = 2 ∧ (col b d).1 = 4 ∧ (col c d).1 = 4 := by omega
    exact ⟨a, b, d, c, ha, hbS, hdS, hcS,
      hba.symm, hda.symm, hca.symm, hdb.symm, hcb.symm, hdc,
      had2.1, hbc2, hab4, had2.2.1, by rw [hsym_dc]; exact had2.2.2, by rw [hsym_ca]; exact hac4⟩

/-- **L4 Combinatorial Rigidity Theorem**: every 10-point unit-sphere configuration whose pairwise
inner products all lie in the 7 `gyroSqDip z` tubes and which contains at least one pair `< -4/5`
can be relabelled by `σ : Equiv.Perm (Fin 10)` so that every pair `(i, j)` (`i ≠ j`) lies in
`tubeIv (nodeOf10 i.val j.val)`. -/
theorem l4_combinatorial_rigidity (x : Fin 10 → R3) (hu : ∀ i, ‖x i‖ = 1)
    {z : ℝ} (hzLo : (zStarLo : ℝ) ≤ z) (hzHi : z ≤ (zStarHi : ℝ))
    (htube : ∀ i j : Fin 10, i ≠ j →
      (⟪x i, x j⟫ ≤ -1 + 1 / 10000000) ∨ ∃ k : ℕ, 1 ≤ k ∧ k < 7 ∧ |⟪x i, x j⟫ - nuOf10 k z| ≤ 1 / 20000)
    (hanti : ∃ i j : Fin 10, i ≠ j ∧ ⟪x i, x j⟫ < -4 / 5) :
    ∃ σ : Equiv.Perm (Fin 10), ∀ i j : Fin 10, i ≠ j →
      (tubeIv (nodeOf10 i.val j.val)).inR ⟪x (σ i), x (σ j)⟫ := by
  have hex : ∀ i j : Fin 10, i ≠ j → ∃ k : Fin 7, (tubeIv k.1).inR ⟪x i, x j⟫ := fun i j hij =>
    tube_in_tubeIv hzLo hzHi (neg_one_le_inner_unit (hu i) (hu j)) (htube i j hij)
  classical
  let col : Fin 10 → Fin 10 → Fin 7 := fun i j =>
    if h : i ≠ j then Classical.choose (hex i j h) else ⟨0, by omega⟩
  have hcol_in : ∀ i j : Fin 10, i ≠ j → (tubeIv (col i j).1).inR ⟪x i, x j⟫ := fun i j hij => by
    dsimp only [col]; split_ifs; exact Classical.choose_spec (hex i j hij)
  have hcol_sym : ∀ i j : Fin 10, i ≠ j → col i j = col j i := fun i j hij => by
    have h1 := hcol_in i j hij
    have h2 := hcol_in j i hij.symm
    rw [real_inner_comm] at h2
    exact tubeIv_unique h1 h2
  -- Gram det3 / det4 bridge lemmas
  have hdet3_hi : ∀ a b c : Fin 10, a ≠ b → a ≠ c → b ≠ c →
      0 ≤ (i8Det3 (tubeIv (col a b).1) (tubeIv (col a c).1) (tubeIv (col b c).1)).hi := by
    intro a b c hab hac hbc
    have hd := detG_nonneg_of_unit (hu a) (hu b) (hu c)
    have hiv := i8Det3_sound (hcol_in a b hab) (hcol_in a c hac) (hcol_in b c hbc)
    unfold Iv8.inR at hiv
    have : (0 : ℝ) ≤ ((i8Det3 (tubeIv (col a b).1) (tubeIv (col a c).1) (tubeIv (col b c).1)).hi : ℝ) := by
      linarith
    exact_mod_cast this
  have hdet4_zero : ∀ a b c d : Fin 10,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (i8Det4 (tubeIv (col a b).1) (tubeIv (col a c).1) (tubeIv (col a d).1)
              (tubeIv (col b c).1) (tubeIv (col b d).1) (tubeIv (col c d).1)).lo ≤ 0 ∧
      0 ≤ (i8Det4 (tubeIv (col a b).1) (tubeIv (col a c).1) (tubeIv (col a d).1)
                  (tubeIv (col b c).1) (tubeIv (col b d).1) (tubeIv (col c d).1)).hi := by
    intro a b c d hab hac had hbc hbd hcd
    have hd := det4_eq_zero_of_unit (x a) (x b) (x c) (x d) (hu a) (hu b) (hu c) (hu d)
    have hiv := i8Det4_sound (hcol_in a b hab) (hcol_in a c hac) (hcol_in a d had)
      (hcol_in b c hbc) (hcol_in b d hbd) (hcol_in c d hcd)
    unfold Iv8.inR at hiv
    rw [hd, mul_zero] at hiv
    exact ⟨by exact_mod_cast hiv.1, by exact_mod_cast hiv.2⟩
  -- Step 1: Extract color-0 pole pair (p8, p9) from hanti
  obtain ⟨p8, p9, hp89, hp89_lt⟩ := hanti
  have hcol89 : (col p8 p9).1 = 0 := by
    by_contra hne0
    have hge1 : 1 ≤ (col p8 p9).1 := by omega
    have hlo : (tubeIv 1).lo ≤ (tubeIv (col p8 p9).1).lo := tubeIv_mono_lo hge1 (col p8 p9).isLt
    have hgt : -80000000 < (tubeIv 1).lo := tubeIv_disjoint_ok.2
    have h1 : (-80000000 : ℝ) < ((tubeIv (col p8 p9).1).lo : ℝ) := by exact_mod_cast lt_of_lt_of_le hgt hlo
    have hin := hcol_in p8 p9 hp89
    unfold Iv8.inR at hin
    linarith
  -- Step 2: Partition remaining 8 vertices into U (col p8 v = 6, col p9 v = 3) and L (col p8 v = 3, col p9 v = 6)
  have hPR : ∀ v : Fin 10, v ≠ p8 → v ≠ p9 →
      ((col p8 v).1 = 3 ∧ (col p9 v).1 = 6) ∨ ((col p8 v).1 = 6 ∧ (col p9 v).1 = 3) := by
    intro v hv8 hv9
    have hd := hdet3_hi p8 p9 v hp89 hv8.symm hv9.symm
    rw [hcol89] at hd
    exact pr_pairs_ok (col p8 v) (col p9 v) hd
  set U := Finset.univ.filter (fun v : Fin 10 => v ≠ p8 ∧ v ≠ p9 ∧ (col p8 v).1 = 6)
  set L := Finset.univ.filter (fun v : Fin 10 => v ≠ p8 ∧ v ≠ p9 ∧ (col p8 v).1 = 3)
  have hU_p9 : ∀ v ∈ U, (col p9 v).1 = 3 := by
    intro v hv; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hPR v hv.1 hv.2.1 with ⟨h3, _⟩ | ⟨_, h3⟩
    · omega
    · exact h3
  have hL_p9 : ∀ v ∈ L, (col p9 v).1 = 6 := by
    intro v hv; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hPR v hv.1 hv.2.1 with ⟨_, h6⟩ | ⟨h6, _⟩
    · exact h6
    · omega
  have hU_tri : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → a ≠ c → b ≠ c →
      ((col a b).1 = 2 ∧ (col a c).1 = 4 ∧ (col b c).1 = 4) ∨
      ((col a b).1 = 4 ∧ (col a c).1 = 2 ∧ (col b c).1 = 4) ∨
      ((col a b).1 = 4 ∧ (col a c).1 = 4 ∧ (col b c).1 = 2) := by
    intro a ha b hb c hc hab hac hbc
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    have hd1 := hdet3_hi p8 a b ha.1.symm hb.1.symm hab
    have hd2 := hdet3_hi p8 a c ha.1.symm hc.1.symm hac
    have hd3 := hdet3_hi p8 b c hb.1.symm hc.1.symm hbc
    have hd4 := hdet3_hi a b c hab hac hbc
    have h4 := hdet4_zero p8 a b c ha.1.symm hb.1.symm hc.1.symm hab hac hbc
    rw [ha.2.2, hb.2.2] at hd1; rw [ha.2.2, hc.2.2] at hd2; rw [hb.2.2, hc.2.2] at hd3
    rw [ha.2.2, hb.2.2, hc.2.2] at h4
    exact uu_tri_ok (col a b) (col a c) (col b c) hd1 hd2 hd3 hd4 h4.1 h4.2
  have hL_tri : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → a ≠ c → b ≠ c →
      ((col a b).1 = 2 ∧ (col a c).1 = 4 ∧ (col b c).1 = 4) ∨
      ((col a b).1 = 4 ∧ (col a c).1 = 2 ∧ (col b c).1 = 4) ∨
      ((col a b).1 = 4 ∧ (col a c).1 = 4 ∧ (col b c).1 = 2) := by
    intro a ha b hb c hc hab hac hbc
    have ha9 := hL_p9 a ha; have hb9 := hL_p9 b hb; have hc9 := hL_p9 c hc
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    have hd1 := hdet3_hi p9 a b ha.2.1.symm hb.2.1.symm hab
    have hd2 := hdet3_hi p9 a c ha.2.1.symm hc.2.1.symm hac
    have hd3 := hdet3_hi p9 b c hb.2.1.symm hc.2.1.symm hbc
    have hd4 := hdet3_hi a b c hab hac hbc
    have h4 := hdet4_zero p9 a b c ha.2.1.symm hb.2.1.symm hc.2.1.symm hab hac hbc
    rw [ha9, hb9] at hd1; rw [ha9, hc9] at hd2; rw [hb9, hc9] at hd3
    rw [ha9, hb9, hc9] at h4
    exact uu_tri_ok (col a b) (col a c) (col b c) hd1 hd2 hd3 hd4 h4.1 h4.2
  have hU_le4 : U.card ≤ 4 := ring_card_le_four col hcol_sym U hU_tri
  have hL_le4 : L.card ≤ 4 := ring_card_le_four col hcol_sym L hL_tri
  have hUL_disj : Disjoint U L := by
    rw [Finset.disjoint_left]; intro v hvU hvL
    simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hvU hvL; omega
  have hUL_union : U ∪ L = (Finset.univ.erase p8).erase p9 := by
    ext v; simp only [Finset.mem_union, U, L, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h2, h1⟩
    · rintro ⟨hv9, hv8⟩
      rcases hPR v hv8 hv9 with ⟨h3, _⟩ | ⟨h6, _⟩
      · exact Or.inr ⟨hv8, hv9, h3⟩
      · exact Or.inl ⟨hv8, hv9, h6⟩
  have hUL_card : U.card + L.card = 8 := by
    rw [← Finset.card_union_of_disjoint hUL_disj, hUL_union,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp89.symm, Finset.mem_univ p9⟩),
      Finset.card_erase_of_mem (Finset.mem_univ p8), Finset.card_univ, Fintype.card_fin]
  have hU_card : U.card = 4 := by omega
  have hL_card : L.card = 4 := by omega
  -- Step 3: Extract the two squares U = {u0, u1, u2, u3} and L = {l0, l1, l2, l3}
  obtain ⟨u0, u1, u2, u3, hu0, hu1, hu2, hu3, hu01, hu02, hu03, hu12, hu13, hu23,
    hu_02, hu_13, hu_01, hu_12, hu_23, hu_30⟩ := ring_square_of_card_four col hcol_sym U hU_card hU_tri
  obtain ⟨l0, l1, l2, l3, hl0, hl1, hl2, hl3, hl01, hl02, hl03, hl12, hl13, hl23,
    hl_02, hl_13, hl_01, hl_12, hl_23, hl_30⟩ := ring_square_of_card_four col hcol_sym L hL_card hL_tri
  -- Helper: for ANY square (a0,a1,a2,a3) in U and ANY w ∈ L, w's color pattern to (a0,a1,a2,a3) is in the 4 patterns!
  have hPat : ∀ (a0 a1 a2 a3 w : Fin 10),
      a0 ∈ U → a1 ∈ U → a2 ∈ U → a3 ∈ U → w ∈ L →
      a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
      (col a0 a2).1 = 2 → (col a1 a3).1 = 2 →
      (col a0 a1).1 = 4 → (col a1 a2).1 = 4 → (col a2 a3).1 = 4 → (col a3 a0).1 = 4 →
      ((col a0 w).1 = 5 ∧ (col a1 w).1 = 1 ∧ (col a2 w).1 = 1 ∧ (col a3 w).1 = 5) ∨
      ((col a0 w).1 = 5 ∧ (col a1 w).1 = 5 ∧ (col a2 w).1 = 1 ∧ (col a3 w).1 = 1) ∨
      ((col a0 w).1 = 1 ∧ (col a1 w).1 = 5 ∧ (col a2 w).1 = 5 ∧ (col a3 w).1 = 1) ∨
      ((col a0 w).1 = 1 ∧ (col a1 w).1 = 1 ∧ (col a2 w).1 = 5 ∧ (col a3 w).1 = 5) := by
    intro a0 a1 a2 a3 w ha0 ha1 ha2 ha3 hw h01 h02 h03 h12 h13 h23 hc02 hc13 hc01 hc12 hc23 hc30
    have hne : ∀ u ∈ U, u ≠ w := fun u hu h => by
      subst h; exact Finset.disjoint_left.mp hUL_disj hu hw
    have ha0w := hne a0 ha0; have ha1w := hne a1 ha1; have ha2w := hne a2 ha2; have ha3w := hne a3 ha3
    simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at ha0 ha1 ha2 ha3 hw
    have hdiag : ∀ (x y : Fin 10), x ∈ U → y ∈ U → x ≠ y → (col x y).1 = 2 →
        ((col x w).1 = 1 ∧ (col y w).1 = 5) ∨ ((col x w).1 = 5 ∧ (col y w).1 = 1) ∨
        ((col x w).1 = 1 ∧ (col y w).1 = 6) ∨ ((col x w).1 = 6 ∧ (col y w).1 = 1) := by
      intro x y hx hy hxy hcxy
      have hxw := hne x hx; have hyw := hne y hy
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have hd1 := hdet3_hi p8 w x hw.1.symm hx.1.symm hxw.symm
      have hd2 := hdet3_hi p8 w y hw.1.symm hy.1.symm hyw.symm
      have hd3 := hdet3_hi x y w hxy hxw hyw
      have h4 := hdet4_zero p8 x y w hx.1.symm hy.1.symm hw.1.symm hxy hxw hyw
      rw [hcol_sym w x hxw.symm] at hd1; rw [hcol_sym w y hyw.symm] at hd2
      have hd1' : 0 ≤ (i8Det3 (tubeIv 6) (tubeIv 3) (tubeIv (col x w).1)).hi := by
        have h1 := hdet3_hi p8 x w hx.1.symm hw.1.symm hxw
        rw [hx.2.2, hw.2.2] at h1; exact h1
      have hd2' : 0 ≤ (i8Det3 (tubeIv 6) (tubeIv 3) (tubeIv (col y w).1)).hi := by
        have h2 := hdet3_hi p8 y w hy.1.symm hw.1.symm hyw
        rw [hy.2.2, hw.2.2] at h2; exact h2
      rw [hcxy] at hd3; rw [hx.2.2, hy.2.2, hw.2.2, hcxy] at h4
      exact uul_diag_ok (col x w) (col y w) hd1' hd2' hd3 h4.1 h4.2
    have hd02 := hdiag a0 a2 (by simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; exact ha0)
      (by simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; exact ha2) h02 hc02
    have hd13 := hdiag a1 a3 (by simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; exact ha1)
      (by simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; exact ha3) h13 hc13
    have h4_012 := hdet4_zero a0 a1 a2 w h01 h02 ha0w h12 ha1w ha2w
    rw [hc01, hc02, hc12] at h4_012
    have h012 := u012w_ok (col a0 w) (col a1 w) (col a2 w) hd02 (by omega) h4_012.1 h4_012.2
    have h4_123 := hdet4_zero a1 a2 a3 w h12 h13 ha1w h23 ha2w ha3w
    rw [hc12, hc13, hc23] at h4_123
    have h123 := u012w_ok (col a1 w) (col a2 w) (col a3 w) hd13 (by omega) h4_123.1 h4_123.2
    omega
  -- Twist exclusion helpers using twist_ok:
  -- (a) If a, b ∈ U with col a b = 4, and w1, w2 ∈ L with col w1 w2 = 4:
  --     can't have (col a w1, col b w1, col a w2, col b w2) = (5,5,5,5) or (5,5,1,1)!
  have hNoSameAdj : ∀ (a b w1 w2 : Fin 10),
      a ∈ U → b ∈ U → w1 ∈ L → w2 ∈ L → a ≠ b → w1 ≠ w2 →
      (col a b).1 = 4 → (col w1 w2).1 = 4 →
      (col a w1).1 = 5 → (col b w1).1 = 5 → (col a w2).1 = 5 → (col b w2).1 = 5 → False := by
    intro a b w1 w2 ha hb hw1 hw2 hab hw12 hcab hcww h1 h2 h3 h4
    have hne : ∀ u ∈ U, ∀ w ∈ L, u ≠ w := fun u hu w hw h => by subst h; exact Finset.disjoint_left.mp hUL_disj hu hw
    have hd := hdet4_zero a b w1 w2 hab (hne a ha w1 hw1) (hne a ha w2 hw2) (hne b hb w1 hw1) (hne b hb w2 hw2) hw12
    rw [hcab, h1, h3, h2, h4, hcww] at hd
    have hpos := twist_ok.1
    omega
  have hNoOppAdj : ∀ (a b w1 w2 : Fin 10),
      a ∈ U → b ∈ U → w1 ∈ L → w2 ∈ L → a ≠ b → w1 ≠ w2 →
      (col a b).1 = 4 → (col w1 w2).1 = 4 →
      (col a w1).1 = 5 → (col b w1).1 = 5 → (col a w2).1 = 1 → (col b w2).1 = 1 → False := by
    intro a b w1 w2 ha hb hw1 hw2 hab hw12 hcab hcww h1 h2 h3 h4
    have hne : ∀ u ∈ U, ∀ w ∈ L, u ≠ w := fun u hu w hw h => by subst h; exact Finset.disjoint_left.mp hUL_disj hu hw
    have hd := hdet4_zero a b w1 w2 hab (hne a ha w1 hw1) (hne a ha w2 hw2) (hne b hb w1 hw1) (hne b hb w2 hw2) hw12
    rw [hcab, h1, h3, h2, h4, hcww] at hd
    have hneg := twist_ok.2.1
    omega
  have hNoSameDiag : ∀ (a b w1 w2 : Fin 10),
      a ∈ U → b ∈ U → w1 ∈ L → w2 ∈ L → a ≠ b → w1 ≠ w2 →
      (col a b).1 = 4 → (col w1 w2).1 = 2 →
      (col a w1).1 = 5 → (col b w1).1 = 5 → (col a w2).1 = 5 → (col b w2).1 = 5 → False := by
    intro a b w1 w2 ha hb hw1 hw2 hab hw12 hcab hcww h1 h2 h3 h4
    have hne : ∀ u ∈ U, ∀ w ∈ L, u ≠ w := fun u hu w hw h => by subst h; exact Finset.disjoint_left.mp hUL_disj hu hw
    have hd := hdet4_zero a b w1 w2 hab (hne a ha w1 hw1) (hne a ha w2 hw2) (hne b hb w1 hw1) (hne b hb w2 hw2) hw12
    rw [hcab, h1, h3, h2, h4, hcww] at hd
    have hneg := twist_ok.2.2
    omega
  -- Step 4: Cyclically rotate U so l0 has pattern (5, 1, 1, 5)!
  have hexU : ∃ v0 v1 v2 v3 : Fin 10,
      v0 ∈ U ∧ v1 ∈ U ∧ v2 ∈ U ∧ v3 ∈ U ∧
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
      (col v0 v2).1 = 2 ∧ (col v1 v3).1 = 2 ∧
      (col v0 v1).1 = 4 ∧ (col v1 v2).1 = 4 ∧ (col v2 v3).1 = 4 ∧ (col v3 v0).1 = 4 ∧
      (col v0 l0).1 = 5 ∧ (col v1 l0).1 = 1 ∧ (col v2 l0).1 = 1 ∧ (col v3 l0).1 = 5 := by
    rcases hPat u0 u1 u2 u3 l0 hu0 hu1 hu2 hu3 hl0 hu01 hu02 hu03 hu12 hu13 hu23
        hu_02 hu_13 hu_01 hu_12 hu_23 hu_30 with
      ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩
    · exact ⟨u0, u1, u2, u3, hu0, hu1, hu2, hu3, hu01, hu02, hu03, hu12, hu13, hu23,
        hu_02, hu_13, hu_01, hu_12, hu_23, hu_30, p0, p1, p2, p3⟩
    · exact ⟨u1, u2, u3, u0, hu1, hu2, hu3, hu0, hu12, hu13, hu01.symm, hu23, hu02.symm, hu03.symm,
        hu_13, by rw [hcol_sym u2 u0 hu02.symm]; exact hu_02, hu_12, hu_23, hu_30, hu_01, p1, p2, p3, p0⟩
    · exact ⟨u2, u3, u0, u1, hu2, hu3, hu0, hu1, hu23, hu02.symm, hu12.symm, hu03.symm, hu13.symm, hu01,
        by rw [hcol_sym u2 u0 hu02.symm]; exact hu_02, by rw [hcol_sym u3 u1 hu13.symm]; exact hu_13,
        hu_23, hu_30, hu_01, hu_12, p2, p3, p0, p1⟩
    · exact ⟨u3, u0, u1, u2, hu3, hu0, hu1, hu2, hu03.symm, hu13.symm, hu23.symm, hu01, hu02, hu12,
        by rw [hcol_sym u3 u1 hu13.symm]; exact hu_13, hu_02, hu_30, hu_01, hu_12, hu_23, p3, p0, p1, p2⟩
  obtain ⟨v0, v1, v2, v3, hv0, hv1, hv2, hv3, hv01, hv02, hv03, hv12, hv13, hv23,
    hv_02, hv_13, hv_01, hv_12, hv_23, hv_30, hl0_0, hl0_1, hl0_2, hl0_3⟩ := hexU
  -- Step 5: Orient L (swap l1 ↔ l3 if needed) so l1 has pattern (5, 5, 1, 1)!
  have hexL : ∃ w0 w1 w2 w3 : Fin 10,
      w0 ∈ L ∧ w1 ∈ L ∧ w2 ∈ L ∧ w3 ∈ L ∧
      w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
      (col w0 w2).1 = 2 ∧ (col w1 w3).1 = 2 ∧
      (col w0 w1).1 = 4 ∧ (col w1 w2).1 = 4 ∧ (col w2 w3).1 = 4 ∧ (col w3 w0).1 = 4 ∧
      (col v0 w0).1 = 5 ∧ (col v1 w0).1 = 1 ∧ (col v2 w0).1 = 1 ∧ (col v3 w0).1 = 5 ∧
      (col v0 w1).1 = 5 ∧ (col v1 w1).1 = 5 ∧ (col v2 w1).1 = 1 ∧ (col v3 w1).1 = 1 := by
    rcases hPat v0 v1 v2 v3 l1 hv0 hv1 hv2 hv3 hl1 hv01 hv02 hv03 hv12 hv13 hv23
        hv_02 hv_13 hv_01 hv_12 hv_23 hv_30 with
      ⟨q0, q1, q2, q3⟩ | ⟨q0, q1, q2, q3⟩ | ⟨q0, q1, q2, q3⟩ | ⟨q0, q1, q2, q3⟩
    · exact False.elim (hNoSameAdj v3 v0 l0 l1 hv3 hv0 hl0 hl1 hv03.symm hl01 hv_30 hl_01 hl0_3 hl0_0 q3 q0)
    · exact ⟨l0, l1, l2, l3, hl0, hl1, hl2, hl3, hl01, hl02, hl03, hl12, hl13, hl23,
        hl_02, hl_13, hl_01, hl_12, hl_23, hl_30, hl0_0, hl0_1, hl0_2, hl0_3, q0, q1, q2, q3⟩
    · exact False.elim (hNoOppAdj v3 v0 l0 l1 hv3 hv0 hl0 hl1 hv03.symm hl01 hv_30 hl_01 hl0_3 hl0_0 q3 q0)
    · -- l1 has pattern (1, 1, 5, 5); check l3 (adj to l0, diag to l1) must have pattern (5, 5, 1, 1)!
      rcases hPat v0 v1 v2 v3 l3 hv0 hv1 hv2 hv3 hl3 hv01 hv02 hv03 hv12 hv13 hv23
          hv_02 hv_13 hv_01 hv_12 hv_23 hv_30 with
        ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩
      · exact False.elim (hNoSameAdj v3 v0 l0 l3 hv3 hv0 hl0 hl3 hv03.symm hl03 hv_30
          (by rw [hcol_sym l0 l3 hl03]; exact hl_30) hl0_3 hl0_0 r3 r0)
      · exact ⟨l0, l3, l2, l1, hl0, hl3, hl2, hl1, hl03, hl02, hl01, hl23.symm, hl13.symm, hl12.symm,
          hl_02, by rw [hcol_sym l3 l1 hl13.symm]; exact hl_13,
          by rw [hcol_sym l0 l3 hl03]; exact hl_30, by rw [hcol_sym l3 l2 hl23.symm]; exact hl_23,
          by rw [hcol_sym l2 l1 hl12.symm]; exact hl_12, by rw [hcol_sym l1 l0 hl01.symm]; exact hl_01,
          hl0_0, hl0_1, hl0_2, hl0_3, r0, r1, r2, r3⟩
      · exact False.elim (hNoOppAdj v3 v0 l0 l3 hv3 hv0 hl0 hl3 hv03.symm hl03 hv_30
          (by rw [hcol_sym l0 l3 hl03]; exact hl_30) hl0_3 hl0_0 r3 r0)
      · exact False.elim (hNoSameDiag v2 v3 l1 l3 hv2 hv3 hl1 hl3 hv23 hl13 hv_23 hl_13 q2 q3 r2 r3)
  obtain ⟨w0, w1, w2, w3, hw0, hw1, hw2, hw3, hw01, hw02, hw03, hw12, hw13, hw23,
    hw_02, hw_13, hw_01, hw_12, hw_23, hw_30,
    hw0_0, hw0_1, hw0_2, hw0_3, hw1_0, hw1_1, hw1_2, hw1_3⟩ := hexL
  -- Deduce w2 has pattern (1, 5, 5, 1) and w3 has pattern (1, 1, 5, 5)!
  have hw2_pat : (col v0 w2).1 = 1 ∧ (col v1 w2).1 = 5 ∧ (col v2 w2).1 = 5 ∧ (col v3 w2).1 = 1 := by
    rcases hPat v0 v1 v2 v3 w2 hv0 hv1 hv2 hv3 hw2 hv01 hv02 hv03 hv12 hv13 hv23
        hv_02 hv_13 hv_01 hv_12 hv_23 hv_30 with
      ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩
    · exact False.elim (hNoSameDiag v3 v0 w0 w2 hv3 hv0 hw0 hw2 hv03.symm hw02 hv_30 hw_02 hw0_3 hw0_0 r3 r0)
    · exact False.elim (hNoSameAdj v0 v1 w1 w2 hv0 hv1 hw1 hw2 hv01 hw12 hv_01 hw_12 hw1_0 hw1_1 r0 r1)
    · exact ⟨r0, r1, r2, r3⟩
    · exact False.elim (hNoOppAdj v0 v1 w1 w2 hv0 hv1 hw1 hw2 hv01 hw12 hv_01 hw_12 hw1_0 hw1_1 r0 r1)
  have hw3_pat : (col v0 w3).1 = 1 ∧ (col v1 w3).1 = 1 ∧ (col v2 w3).1 = 5 ∧ (col v3 w3).1 = 5 := by
    rcases hPat v0 v1 v2 v3 w3 hv0 hv1 hv2 hv3 hw3 hv01 hv02 hv03 hv12 hv13 hv23
        hv_02 hv_13 hv_01 hv_12 hv_23 hv_30 with
      ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩
    · exact False.elim (hNoSameAdj v3 v0 w0 w3 hv3 hv0 hw0 hw3 hv03.symm hw03 hv_30
        (by rw [hcol_sym w0 w3 hw03]; exact hw_30) hw0_3 hw0_0 r3 r0)
    · exact False.elim (hNoSameDiag v0 v1 w1 w3 hv0 hv1 hw1 hw3 hv01 hw13 hv_01 hw_13 hw1_0 hw1_1 r0 r1)
    · exact False.elim (hNoOppAdj v3 v0 w0 w3 hv3 hv0 hw0 hw3 hv03.symm hw03 hv_30
        (by rw [hcol_sym w0 w3 hw03]; exact hw_30) hw0_3 hw0_0 r3 r0)
    · exact ⟨r0, r1, r2, r3⟩
  -- Step 6: Build permutation σ : Equiv.Perm (Fin 10) from (v0,v1,v2,v3,w0,w1,w2,w3,p8,p9)
  let f : Fin 10 → Fin 10 := fun i =>
    match i.val with
    | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
    | 4 => w0 | 5 => w1 | 6 => w2 | 7 => w3
    | 8 => p8 | _ => p9
  have hne_UL : ∀ u ∈ U, ∀ w ∈ L, u ≠ w := fun u hu w hw h => by subst h; exact Finset.disjoint_left.mp hUL_disj hu hw
  have hU_p8 : ∀ u ∈ U, u ≠ p8 ∧ u ≠ p9 ∧ (col p8 u).1 = 6 ∧ (col p9 u).1 = 3 := fun u hu => by
    have h9 := hU_p9 u hu
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨hu.1, hu.2.1, hu.2.2, h9⟩
  have hL_p8 : ∀ w ∈ L, w ≠ p8 ∧ w ≠ p9 ∧ (col p8 w).1 = 3 ∧ (col p9 w).1 = 6 := fun w hw => by
    have h9 := hL_p9 w hw
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨hw.1, hw.2.1, hw.2.2, h9⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hu0' := hU_p8 v0 hv0; have hu1' := hU_p8 v1 hv1; have hu2' := hU_p8 v2 hv2; have hu3' := hU_p8 v3 hv3
    have hl0' := hL_p8 w0 hw0; have hl1' := hL_p8 w1 hw1; have hl2' := hL_p8 w2 hw2; have hl3' := hL_p8 w3 hw3
    fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢
    all_goals
      first
      | rfl | exact absurd hij hv01 | exact absurd hij hv02 | exact absurd hij hv03
      | exact absurd hij hv12 | exact absurd hij hv13 | exact absurd hij hv23
      | exact absurd hij hv01.symm | exact absurd hij hv02.symm | exact absurd hij hv03.symm
      | exact absurd hij hv12.symm | exact absurd hij hv13.symm | exact absurd hij hv23.symm
      | exact absurd hij hw01 | exact absurd hij hw02 | exact absurd hij hw03
      | exact absurd hij hw12 | exact absurd hij hw13 | exact absurd hij hw23
      | exact absurd hij hw01.symm | exact absurd hij hw02.symm | exact absurd hij hw03.symm
      | exact absurd hij hw12.symm | exact absurd hij hw13.symm | exact absurd hij hw23.symm
      | exact absurd hij hp89 | exact absurd hij hp89.symm
      | exact absurd hij hu0'.1 | exact absurd hij hu0'.2.1 | exact absurd hij hu0'.1.symm | exact absurd hij hu0'.2.1.symm
      | exact absurd hij hu1'.1 | exact absurd hij hu1'.2.1 | exact absurd hij hu1'.1.symm | exact absurd hij hu1'.2.1.symm
      | exact absurd hij hu2'.1 | exact absurd hij hu2'.2.1 | exact absurd hij hu2'.1.symm | exact absurd hij hu2'.2.1.symm
      | exact absurd hij hu3'.1 | exact absurd hij hu3'.2.1 | exact absurd hij hu3'.1.symm | exact absurd hij hu3'.2.1.symm
      | exact absurd hij hl0'.1 | exact absurd hij hl0'.2.1 | exact absurd hij hl0'.1.symm | exact absurd hij hl0'.2.1.symm
      | exact absurd hij hl1'.1 | exact absurd hij hl1'.2.1 | exact absurd hij hl1'.1.symm | exact absurd hij hl1'.2.1.symm
      | exact absurd hij hl2'.1 | exact absurd hij hl2'.2.1 | exact absurd hij hl2'.1.symm | exact absurd hij hl2'.2.1.symm
      | exact absurd hij hl3'.1 | exact absurd hij hl3'.2.1 | exact absurd hij hl3'.1.symm | exact absurd hij hl3'.2.1.symm
      | exact absurd hij (hne_UL _ hv0 _ hw0) | exact absurd hij (hne_UL _ hv0 _ hw1)
      | exact absurd hij (hne_UL _ hv0 _ hw2) | exact absurd hij (hne_UL _ hv0 _ hw3)
      | exact absurd hij (hne_UL _ hv1 _ hw0) | exact absurd hij (hne_UL _ hv1 _ hw1)
      | exact absurd hij (hne_UL _ hv1 _ hw2) | exact absurd hij (hne_UL _ hv1 _ hw3)
      | exact absurd hij (hne_UL _ hv2 _ hw0) | exact absurd hij (hne_UL _ hv2 _ hw1)
      | exact absurd hij (hne_UL _ hv2 _ hw2) | exact absurd hij (hne_UL _ hv2 _ hw3)
      | exact absurd hij (hne_UL _ hv3 _ hw0) | exact absurd hij (hne_UL _ hv3 _ hw1)
      | exact absurd hij (hne_UL _ hv3 _ hw2) | exact absurd hij (hne_UL _ hv3 _ hw3)
      | exact absurd hij.symm (hne_UL _ hv0 _ hw0) | exact absurd hij.symm (hne_UL _ hv0 _ hw1)
      | exact absurd hij.symm (hne_UL _ hv0 _ hw2) | exact absurd hij.symm (hne_UL _ hv0 _ hw3)
      | exact absurd hij.symm (hne_UL _ hv1 _ hw0) | exact absurd hij.symm (hne_UL _ hv1 _ hw1)
      | exact absurd hij.symm (hne_UL _ hv1 _ hw2) | exact absurd hij.symm (hne_UL _ hv1 _ hw3)
      | exact absurd hij.symm (hne_UL _ hv2 _ hw0) | exact absurd hij.symm (hne_UL _ hv2 _ hw1)
      | exact absurd hij.symm (hne_UL _ hv2 _ hw2) | exact absurd hij.symm (hne_UL _ hv2 _ hw3)
      | exact absurd hij.symm (hne_UL _ hv3 _ hw0) | exact absurd hij.symm (hne_UL _ hv3 _ hw1)
      | exact absurd hij.symm (hne_UL _ hv3 _ hw2) | exact absurd hij.symm (hne_UL _ hv3 _ hw3)
  let σ : Equiv.Perm (Fin 10) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, fun i j hij => ?_⟩
  have hne_f : f i ≠ f j := fun h => hij (hf_inj h)
  have hcol_eq : (col (f i) (f j)).1 = nodeOf10 i.val j.val := by
    have hu0' := hU_p8 v0 hv0; have hu1' := hU_p8 v1 hv1; have hu2' := hU_p8 v2 hv2; have hu3' := hU_p8 v3 hv3
    have hl0' := hL_p8 w0 hw0; have hl1' := hL_p8 w1 hw1; have hl2' := hL_p8 w2 hw2; have hl3' := hL_p8 w3 hw3
    have hsym_v : ∀ a b : Fin 10, a ≠ b → (col a b).1 = (col b a).1 := fun a b h => congrArg Fin.val (hcol_sym a b h)
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp [f, nodeOf10]; simp [f] at hne_f;
         first | omega | (rw [hsym_v _ _ hne_f]; omega) | exact Fin.ext hcol89 | (rw [hcol_sym _ _ hne_f]; exact Fin.ext hcol89))
  have hin := hcol_in (f i) (f j) hne_f
  rw [hcol_eq] at hin
  exact hin

/-! ## Section 3: L5 Explicit Gram-Schmidt `O(3)` Alignment into `‖g(y) - gsdPt z‖_F ≤ 1/500` -/

private noncomputable def cross3 (a b : R3) : R3 :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private lemma cross3_orth_left (a b : R3) : ⟪cross3 a b, a⟫ = 0 := by
  rw [inner_R3_expand]; simp [cross3]; ring

private lemma cross3_orth_right (a b : R3) : ⟪cross3 a b, b⟫ = 0 := by
  rw [inner_R3_expand]; simp [cross3]; ring

private lemma cross3_norm_sq (a b : R3) :
    ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  rw [norm_sq_R3_expand, norm_sq_R3_expand, norm_sq_R3_expand, inner_R3_expand]
  simp [cross3]; ring

/-- Linear isometry `g : R3 ≃ₗᵢ[ℝ] R3` mapping `v ↦ !₂[⟪v, e1⟫, ⟪v, e2⟫, ⟪v, e3⟫]`
for any orthonormal triple `(e1, e2, e3)` in `R3`. -/
private noncomputable def frameIso (e1 e2 e3 : R3)
    (h1 : ‖e1‖ = 1) (h2 : ‖e2‖ = 1) (h3 : ‖e3‖ = 1)
    (h12 : ⟪e1, e2⟫ = 0) (h13 : ⟪e1, e3⟫ = 0) (h23 : ⟪e2, e3⟫ = 0) : R3 ≃ₗᵢ[ℝ] R3 := by
  have h11 : ⟪e1, e1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have h22 : ⟪e2, e2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have h33 : ⟪e3, e3⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h3]; norm_num
  have h21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact h12
  have h31 : ⟪e3, e1⟫ = 0 := by rw [real_inner_comm]; exact h13
  have h32 : ⟪e3, e2⟫ = 0 := by rw [real_inner_comm]; exact h23
  let rm : R3 →ₗ[ℝ] R3 :=
    { toFun := fun w => w 0 • e1 + w 1 • e2 + w 2 • e3
      map_add' := fun u v => by
        simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun c v => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hnorm : ∀ w : R3, ‖rm w‖ = ‖w‖ := by
    intro w
    have hsq : ‖rm w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (rm w), norm_sq_R3_expand]
      have hrm : rm w = w 0 • e1 + w 1 • e2 + w 2 • e3 := rfl
      rw [hrm]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h11, h22, h33, h12, h13, h23, h21, h31, h32]
      ring
    rw [← Real.sqrt_sq (norm_nonneg (rm w)), hsq, Real.sqrt_sq (norm_nonneg w)]
  exact (LinearIsometry.toLinearIsometryEquiv { toLinearMap := rm, norm_map' := hnorm } rfl).symm

private lemma frameIso_apply (e1 e2 e3 : R3) (h1 h2 h3 h12 h13 h23) (v : R3) :
    frameIso e1 e2 e3 h1 h2 h3 h12 h13 h23 v = !₂[⟪v, e1⟫, ⟪v, e2⟫, ⟪v, e3⟫] := by
  have h11 : ⟪e1, e1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have h22 : ⟪e2, e2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have h33 : ⟪e3, e3⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h3]; norm_num
  have h21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact h12
  have h31 : ⟪e3, e1⟫ = 0 := by rw [real_inner_comm]; exact h13
  have h32 : ⟪e3, e2⟫ = 0 := by rw [real_inner_comm]; exact h23
  set g := frameIso e1 e2 e3 h1 h2 h3 h12 h13 h23
  have hinv : (g v 0) • e1 + (g v 1) • e2 + (g v 2) • e3 = v := g.symm_apply_apply v
  ext a
  fin_cases a
  · calc (g v) 0 = ⟪(g v 0) • e1 + (g v 1) • e2 + (g v 2) • e3, e1⟫ := by
          simp only [inner_add_left, real_inner_smul_left, h11, h21, h31]; ring
      _ = ⟪v, e1⟫ := by rw [hinv]
      _ = !₂[⟪v, e1⟫, ⟪v, e2⟫, ⟪v, e3⟫] 0 := rfl
  · calc (g v) 1 = ⟪(g v 0) • e1 + (g v 1) • e2 + (g v 2) • e3, e2⟫ := by
          simp only [inner_add_left, real_inner_smul_left, h12, h22, h32]; ring
      _ = ⟪v, e2⟫ := by rw [hinv]
      _ = !₂[⟪v, e1⟫, ⟪v, e2⟫, ⟪v, e3⟫] 1 := rfl
  · calc (g v) 2 = ⟪(g v 0) • e1 + (g v 1) • e2 + (g v 2) • e3, e3⟫ := by
          simp only [inner_add_left, real_inner_smul_left, h13, h23, h33]; ring
      _ = ⟪v, e3⟫ := by rw [hinv]
      _ = !₂[⟪v, e1⟫, ⟪v, e2⟫, ⟪v, e3⟫] 2 := rfl

/-- **L5 Explicit Gram-Schmidt Alignment Theorem**: given unit vectors `y : Fin 10 → R3` whose
pairwise inner products lie in `tubeIv (nodeOf10 i.val j.val)`, constructs a linear isometry
`g : R3 ≃ₗᵢ[ℝ] R3` with `∑ i, ‖g (y i) - gsdPt z i‖² ≤ (1 / 500)²`. -/
theorem l5_gram_schmidt_alignment (y : Fin 10 → R3) (hu : ∀ i, ‖y i‖ = 1)
    {z : ℝ} (hzLo : (zStarLo : ℝ) ≤ z) (hzHi : z ≤ (zStarHi : ℝ))
    (hpat : ∀ i j : Fin 10, i ≠ j → (tubeIv (nodeOf10 i.val j.val)).inR ⟪y i, y j⟫) :
    ∃ g : R3 ≃ₗᵢ[ℝ] R3, ∑ i : Fin 10, ‖g (y i) - gsdPt z i‖ ^ 2 ≤ (1 / 500 : ℝ) ^ 2 := by
  have htIv : ∀ i j : Fin 10, (l5_tIv i.val j.val).inR ⟪y i, y j⟫ := by
    intro i j
    unfold l5_tIv
    by_cases hij : i = j
    · subst hij
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [real_inner_self_eq_norm_sq, hu i, one_pow]
      exact i8One_sound
    · have hij' : (i.val == j.val) = false := by simp [Fin.ext_iff] at hij; simp [hij]
      simp only [hij', Bool.false_eq_true, ↓reduceIte]
      exact hpat i j hij
  obtain ⟨hu1Sq_pos, hnormU1_pos, hbetaSq_pos, hbeta_pos, hfrob_le⟩ := l5_gs_ok
  -- Orthonormal frame (e1, e2, e3) from (y 8, y 4, y 5)
  let e3 : R3 := y 8
  have he3_norm : ‖e3‖ = 1 := hu 8
  let t48 : ℝ := ⟪y 4, y 8⟫
  let t58 : ℝ := ⟪y 5, y 8⟫
  let t45 : ℝ := ⟪y 4, y 5⟫
  have ht48 : l5_t48.inR t48 := htIv 4 8
  have ht58 : l5_t58.inR t58 := htIv 5 8
  have ht45 : l5_t45.inR t45 := htIv 4 5
  let u1 : R3 := y 4 - t48 • e3
  have hu1_sq : ‖u1‖ ^ 2 = 1 - t48 ^ 2 := by
    dsimp only [u1, t48, e3]
    rw [norm_sub_sq_real, hu 4, real_inner_smul_right, norm_smul, hu 8, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hu1Sq_in : l5_u1Sq.inR (1 - t48 ^ 2) := i8Sub_sound i8One_sound (i8Sq_sound ht48)
  have hu1_sq_pos : 0 < 1 - t48 ^ 2 := by
    unfold Iv8.inR at hu1Sq_in
    have h0 : (0 : ℝ) < (l5_u1Sq.lo : ℝ) := by exact_mod_cast hu1Sq_pos
    linarith
  have hnormU1_eq : ‖u1‖ = Real.sqrt (1 - t48 ^ 2) := by
    rw [← hu1_sq, Real.sqrt_sq (norm_nonneg u1)]
  have hnormU1_in : l5_normU1.inR ‖u1‖ := by
    rw [hnormU1_eq]; exact i8SqrtPos_sound hu1Sq_pos hu1Sq_in
  have hnormU1_Rpos : 0 < ‖u1‖ := by rw [hnormU1_eq]; exact Real.sqrt_pos.mpr hu1_sq_pos
  let e1 : R3 := ‖u1‖⁻¹ • u1
  have he1_norm : ‖e1‖ = 1 := by
    dsimp only [e1]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnormU1_Rpos)]
    exact inv_mul_cancel₀ (ne_of_gt hnormU1_Rpos)
  have he13 : ⟪e1, e3⟫ = 0 := by
    dsimp only [e1, u1, t48, e3]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu 8]
    ring
  let c0 : R3 := cross3 e3 e1
  have hc0_norm : ‖c0‖ = 1 := by
    have hsq : ‖c0‖ ^ 2 = 1 := by
      dsimp only [c0]
      rw [cross3_norm_sq, he3_norm, he1_norm, real_inner_comm, he13]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg c0), hsq, Real.sqrt_one]
  let sgn : ℝ := if 0 ≤ ⟪y 5, c0⟫ then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  let e2 : R3 := sgn • c0
  have he2_norm : ‖e2‖ = 1 := by
    dsimp only [e2]; rw [norm_smul, Real.norm_eq_abs, hsgn_abs, hc0_norm, mul_one]
  have he12 : ⟪e1, e2⟫ = 0 := by
    dsimp only [e2, c0]; rw [real_inner_smul_right, real_inner_comm, cross3_orth_right, mul_zero]
  have he23 : ⟪e2, e3⟫ = 0 := by
    dsimp only [e2, c0]; rw [real_inner_smul_left, cross3_orth_left, mul_zero]
  let g : R3 ≃ₗᵢ[ℝ] R3 := frameIso e1 e2 e3 he1_norm he2_norm he3_norm he12 he13 he23
  refine ⟨g, ?_⟩
  -- Explicit coordinate formulas for g (y i)
  have hc1_form : ∀ i : Fin 10, g (y i) 0 = (⟪y i, y 4⟫ - t48 * ⟪y i, y 8⟫) / ‖u1‖ := by
    intro i
    simp only [g, frameIso_apply, Matrix.cons_val_zero, e1, u1, e3]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right]
    ring
  have hc3_form : ∀ i : Fin 10, g (y i) 2 = ⟪y i, y 8⟫ := by
    intro i; simp [g, frameIso_apply, e3]
  have hy4_c1 : g (y 4) 0 = ‖u1‖ := by
    rw [hc1_form 4, real_inner_self_eq_norm_sq, hu 4, one_pow]
    have hne : ‖u1‖ ≠ 0 := ne_of_gt hnormU1_Rpos
    change (1 - t48 * t48) / ‖u1‖ = ‖u1‖
    rw [div_eq_iff hne, ← sq t48, ← sq ‖u1‖, hu1_sq]
  have hy4_c2 : g (y 4) 1 = 0 := by
    simp only [g, frameIso_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hy4_eq : y 4 = ‖u1‖ • e1 + t48 • e3 := by
      dsimp only [e1, u1]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnormU1_Rpos), one_smul]; abel
    rw [hy4_eq, inner_add_left, real_inner_smul_left, he12, real_inner_smul_left, real_inner_comm e2 e3, he23]
    ring
  let α : ℝ := g (y 5) 0
  let β : ℝ := g (y 5) 1
  have hα_eq : α = (t45 - t48 * t58) / ‖u1‖ := by
    dsimp only [α]; rw [hc1_form 5, real_inner_comm (y 4) (y 5)]
  have hα_in : l5_alpha.inR α := by
    rw [hα_eq]; exact i8DivPos_sound hnormU1_pos (i8Sub_sound ht45 (i8Mul_sound ht48 ht58)) hnormU1_in
  have hβ_nn : 0 ≤ β := by
    dsimp only [β, g]
    rw [frameIso_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, e2, sgn, real_inner_smul_right]
    split_ifs with h
    · simpa using h
    · have hlt := le_of_not_ge h
      simp only [neg_mul, one_mul, Left.nonneg_neg_iff]
      exact hlt
  have hβ_sq : β ^ 2 = 1 - t58 ^ 2 - α ^ 2 := by
    have hng : ‖g (y 5)‖ ^ 2 = 1 := by rw [LinearIsometryEquiv.norm_map, hu 5, one_pow]
    rw [norm_sq_R3_expand] at hng
    have h2 : g (y 5) 2 = t58 := hc3_form 5
    rw [h2] at hng
    dsimp only [α, β]; linarith
  have hβSq_in : l5_betaSq.inR (1 - t58 ^ 2 - α ^ 2) :=
    i8Sub_sound (i8Sub_sound i8One_sound (i8Sq_sound ht58)) (i8Sq_sound hα_in)
  have hβ_eq : β = Real.sqrt (1 - t58 ^ 2 - α ^ 2) := by
    rw [← hβ_sq, Real.sqrt_sq hβ_nn]
  have hβ_in : l5_beta.inR β := by
    rw [hβ_eq]; exact i8SqrtPos_sound hbetaSq_pos hβSq_in
  have hβ_pos : 0 < β := by
    unfold Iv8.inR at hβ_in
    have h0 : (0 : ℝ) < (l5_beta.lo : ℝ) := by exact_mod_cast hbeta_pos
    linarith
  have hc2_form : ∀ i : Fin 10, g (y i) 1 = (⟪y i, y 5⟫ - α * g (y i) 0 - t58 * g (y i) 2) / β := by
    intro i
    have hdot : ⟪g (y i), g (y 5)⟫ = ⟪y i, y 5⟫ := LinearIsometryEquiv.inner_map_map g (y i) (y 5)
    rw [inner_R3_expand] at hdot
    have h52 : g (y 5) 2 = t58 := hc3_form 5
    rw [h52] at hdot
    dsimp only [α, β] at hdot ⊢
    rw [eq_div_iff (ne_of_gt hβ_pos)]
    linear_combination hdot
  -- Show (l5_c1 i).inR (g (y i) 0), (l5_c2 i).inR (g (y i) 1), (l5_c3 i).inR (g (y i) 2)
  have hc1_in : ∀ i : Fin 10, (l5_c1 i.val).inR (g (y i) 0) := by
    intro i
    unfold l5_c1
    by_cases h4 : i.val = 4
    · have hi4 : i = 4 := Fin.ext h4
      subst hi4; change l5_normU1.inR (g (y 4) 0); rw [hy4_c1]; exact hnormU1_in
    · have h4' : (i.val == 4) = false := by simp [h4]
      simp only [h4', Bool.false_eq_true, ↓reduceIte]
      by_cases h5 : i.val = 5
      · have hi5 : i = 5 := Fin.ext h5
        subst hi5; change l5_alpha.inR (g (y 5) 0); exact hα_in
      · have h5' : (i.val == 5) = false := by simp [h5]
        simp only [h5', Bool.false_eq_true, ↓reduceIte]
        rw [hc1_form i]
        exact i8DivPos_sound hnormU1_pos (i8Sub_sound (htIv i 4) (i8Mul_sound ht48 (htIv i 8))) hnormU1_in
  have hc3_in : ∀ i : Fin 10, (l5_c3 i.val).inR (g (y i) 2) := fun i => by
    unfold l5_c3; rw [hc3_form i]; exact htIv i 8
  have hc2_in : ∀ i : Fin 10, (l5_c2 i.val).inR (g (y i) 1) := by
    intro i
    unfold l5_c2
    by_cases h4 : i.val = 4
    · have hi4 : i = 4 := Fin.ext h4
      subst hi4; change (⟨0, 0⟩ : Iv8).inR (g (y 4) 1); rw [hy4_c2]; exact i8Zero_sound
    · have h4' : (i.val == 4) = false := by simp [h4]
      simp only [h4', Bool.false_eq_true, ↓reduceIte]
      by_cases h5 : i.val = 5
      · have hi5 : i = 5 := Fin.ext h5
        subst hi5; change l5_beta.inR (g (y 5) 1); exact hβ_in
      · have h5' : (i.val == 5) = false := by simp [h5]
        simp only [h5', Bool.false_eq_true, ↓reduceIte]
        rw [hc2_form i]
        exact i8DivPos_sound hbeta_pos
          (i8Sub_sound (i8Sub_sound (htIv i 5) (i8Mul_sound hα_in (hc1_in i)))
            (i8Mul_sound ht58 (hc3_in i))) hβ_in
  have hd2_in : ∀ i : Fin 10, (l5_d2 i.val).inR (‖g (y i) - gsdPt z i‖ ^ 2) := by
    intro i
    unfold l5_d2
    by_cases h8 : i.val = 8
    · have hi8 : i = 8 := Fin.ext h8
      subst hi8; change (⟨0, 0⟩ : Iv8).inR (‖g (y 8) - gsdPt z 8‖ ^ 2)
      have hg8 : g (y 8) = gsdPt z 8 := by
        ext a; fin_cases a
        · simp [g, frameIso_apply, gsdPt]; rw [real_inner_comm]; exact he13
        · simp [g, frameIso_apply, gsdPt]; rw [real_inner_comm]; exact he23
        · simp [g, frameIso_apply, gsdPt, e3, hu 8]
      rw [hg8, sub_self, norm_zero, zero_pow (by norm_num)]
      exact i8Zero_sound
    · have h8' : (i.val == 8) = false := by simp [h8]
      simp only [h8', Bool.false_eq_true, ↓reduceIte]
      by_cases h9 : i.val = 9
      · have hi9 : i = 9 := Fin.ext h9
        subst hi9; change (⟨0, 20⟩ : Iv8).inR (‖g (y 9) - gsdPt z 9‖ ^ 2)
        have hg8 : g (y 8) = !₂[0, 0, 1] := by
          ext a; fin_cases a
          · simp [g, frameIso_apply]; rw [real_inner_comm]; exact he13
          · simp [g, frameIso_apply]; rw [real_inner_comm]; exact he23
          · simp [g, frameIso_apply, e3, hu 8]
        have hP9 : gsdPt z 9 = -g (y 8) := by
          rw [hg8]; ext a; fin_cases a <;> simp [gsdPt]
        have hdist : ‖g (y 9) - gsdPt z 9‖ ^ 2 = 2 + 2 * ⟪y 8, y 9⟫ := by
          rw [hP9, sub_neg_eq_add, ← map_add, LinearIsometryEquiv.norm_map, norm_add_sq_real,
            hu 9, hu 8, real_inner_comm (y 9) (y 8)]
          ring
        have h89 := hpat 8 9 (by decide)
        change (tubeIv (nodeOf10 8 9)).inR ⟪y 8, y 9⟫ at h89
        unfold Iv8.inR at h89 ⊢
        have h89_hi : ((tubeIv (nodeOf10 8 9)).hi : ℝ) = -99999990 := by
          norm_num [nodeOf10, tubeIv]
        rw [h89_hi] at h89
        rw [hdist]
        constructor
        · have := neg_one_le_inner_unit (hu 8) (hu 9); norm_num; linarith
        · norm_num; linarith [h89.2]
      · have h9' : (i.val == 9) = false := by simp [h9]
        simp only [h9', Bool.false_eq_true, ↓reduceIte]
        rw [norm_sq_R3_expand]
        simp only [PiLp.sub_apply]
        exact i8Add_sound
          (i8Add_sound (i8Sq_sound (i8Sub_sound (hc1_in i) (ivP_sound hzLo hzHi i 0)))
            (i8Sq_sound (i8Sub_sound (hc2_in i) (ivP_sound hzLo hzHi i 1))))
          (i8Sq_sound (i8Sub_sound (hc3_in i) (ivP_sound hzLo hzHi i 2)))
  -- Foldl soundness over List.range 10 -> l5_frobSq.inR (∑ i, ‖g (y i) - gsdPt z i‖^2)
  have hfold : ∀ (l : List ℕ) (hl : ∀ k ∈ l, k < 10) (acc : Iv8) (s : ℝ),
      acc.inR s →
      (l.foldl (fun a k => i8Add a (l5_d2 k)) acc).inR
        (s + (l.map fun k => if hk : k < 10 then ‖g (y ⟨k, hk⟩) - gsdPt z ⟨k, hk⟩‖ ^ 2 else 0).sum) := by
    intro l
    induction l with
    | nil => intro _ acc s hs; simpa using hs
    | cons k ks ih =>
      intro hl acc s hs
      have hk10 : k < 10 := hl k List.mem_cons_self
      have hks : ∀ m ∈ ks, m < 10 := fun m hm => hl m (List.mem_cons_of_mem k hm)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, hk10, ↓reduceDIte]
      have hnext := ih hks (i8Add acc (l5_d2 k)) (s + ‖g (y ⟨k, hk10⟩) - gsdPt z ⟨k, hk10⟩‖ ^ 2)
        (i8Add_sound hs (hd2_in ⟨k, hk10⟩))
      simpa [add_assoc] using hnext
  have hsum_in := hfold (List.range 10) (fun k hk => List.mem_range.mp hk) ⟨0, 0⟩ 0 i8Zero_sound
  have hsum_eq : (0 : ℝ) + ((List.range 10).map fun k =>
      if hk : k < 10 then ‖g (y ⟨k, hk⟩) - gsdPt z ⟨k, hk⟩‖ ^ 2 else 0).sum =
      ∑ i : Fin 10, ‖g (y i) - gsdPt z i‖ ^ 2 := by
    rw [zero_add, Fin.sum_univ_def]
    have hfr : (List.finRange 10).map (fun i : Fin 10 => ‖g (y i) - gsdPt z i‖ ^ 2) =
        (List.range 10).map (fun k => if hk : k < 10 then ‖g (y ⟨k, hk⟩) - gsdPt z ⟨k, hk⟩‖ ^ 2 else 0) := by
      simp [List.finRange, List.range_succ]
    rw [hfr]
  rw [hsum_eq] at hsum_in
  change l5_frobSq.inR (∑ i : Fin 10, ‖g (y i) - gsdPt z i‖ ^ 2) at hsum_in
  unfold Iv8.inR at hsum_in
  have h400 : (l5_frobSq.hi : ℝ) ≤ 400 := by exact_mod_cast hfrob_le
  linarith

end ThomsonN10.StageB.RigidityL45
