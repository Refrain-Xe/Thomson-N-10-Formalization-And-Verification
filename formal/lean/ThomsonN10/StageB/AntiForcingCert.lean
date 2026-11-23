import ThomsonN10.StageB.PolyKronFast
import ThomsonN10.StageB.AntiForcingData

/-!
# Thomson N = 10 Stage B — Antipodal-Forcing Certificate (`[-4/5, 1]`, `M=6, K=6`)

Proves `antiforcing_exclusion`: every 10-point injective unit-sphere configuration `x`
satisfying `⟪x i, x j⟫ ≥ -4/5` for all `i ≠ j` has `E_gsd_hi < coulombEnergy10 x`.
Equivalently (`exists_near_antipodal`), every low-energy configuration `coulombEnergy10 x ≤ E_gsd_hi`
must contain at least one pair with `⟪x i, x j⟫ < -4/5`.
-/

set_option maxHeartbeats 8000000

namespace ThomsonN10.StageB.AntiForcingCert

open Finset ThomsonN10.StageB ThomsonN10.StageB.PolyKron ThomsonN10.StageB.PolyKronFast ThomsonN10.StageB.AntiForcingData
open scoped RealInnerProductSpace

/-- Canonical rational upper bound `E_gsd_hi = 32.7169494601475882 > E(gyroSqDip z*)`. -/
noncomputable def E_gsd_hi : ℝ := (E_gsd_hi_num : ℝ) / (E_gsd_hi_den : ℝ)

private lemma peval_eq_sum_zipIdx (h : List ℤ) (x : ℝ) :
    peval h x = (h.zipIdx.map fun p => (p.1 : ℝ) * x ^ p.2).sum := by
  have hgen : ∀ (l : List ℤ) (k : ℕ),
      x ^ k * peval l x = ((l.zipIdx k).map fun p => (p.1 : ℝ) * x ^ p.2).sum := by
    intro l
    induction l with
    | nil => intro k; simp [peval]
    | cons a as ih =>
      intro k
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, peval]
      have h1 := ih (k + 1)
      rw [pow_succ] at h1
      linarith
  simpa using hgen h 0

private lemma peval_twoYH_aux (l : List (ℤ × ℕ)) (acc : List ℤ) (y : ℝ) :
    peval (l.foldl (fun a p => padd a (pscale (2 * p.1) (pmul [0, 1] (ppow [1, 0, -2] p.2)))) acc) y =
      peval acc y + (l.map fun p => (2 : ℝ) * y * ((p.1 : ℝ) * (1 - 2 * y ^ 2) ^ p.2)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, peval_padd, peval_pscale,
      peval_pmul, peval_ppow]
    have h01 : peval [0, 1] y = y := by simp [peval]
    have h12 : peval [1, 0, -2] y = 1 - 2 * y ^ 2 := by simp [peval]; ring
    rw [h01, h12]
    push_cast
    ring

lemma peval_twoYH (h : List ℤ) (y : ℝ) :
    peval (twoYH h) y = 2 * y * peval h (1 - 2 * y ^ 2) := by
  unfold twoYH
  rw [peval_twoYH_aux, peval_eq_sum_zipIdx h, show peval [] y = 0 from rfl, zero_add]
  have hpull : ∀ (l : List (ℤ × ℕ)),
      (l.map fun p => (2 : ℝ) * y * ((p.1 : ℝ) * (1 - 2 * y ^ 2) ^ p.2)).sum =
      2 * y * (l.map fun p => (p.1 : ℝ) * (1 - 2 * y ^ 2) ^ p.2).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  exact hpull _

private lemma HasPolyRep3.of_plain_deg10 {blk : CholPlainBlk} {dmp db : ℕ}
    (hok : plainDegOk blk dmp db = true) (hD : dmp + (db + db) ≤ 10) :
    HasPolyRep3 10 10 10 (cholPlainL1 blk) (cholPlainEv blk) := by
  simp only [plainDegOk, Bool.and_eq_true] at hok
  exact (HasPolyRep3.of_cholPlain blk hok.1 hok.2).widen hD hD hD (le_refl _)

private lemma HasPolyRep3.of_std_deg10 {blk : CholStdBlk} {dmp db : ℕ}
    (hok : stdDegOk blk dmp db = true) (hD : dmp + (db + db) ≤ 10) :
    HasPolyRep3 10 10 10 (cholStdL1 blk) (cholStdEv blk) := by
  simp only [stdDegOk, Bool.and_eq_true] at hok
  exact (HasPolyRep3.of_cholStd blk hok.1.1 hok.1.2 hok.2).widen hD hD hD (le_refl _)

private lemma harm_rep : HasPolyRep3 5 5 5 (harmListL1 harmBlks) (harmListEv harmBlks) :=
  HasPolyRep3.of_harmList harmBlks harm_deg_ok

private def g_int_ev (x : ℝ) : ℝ :=
  harmListEv harmBlks 1 x x + harmListEv harmBlks x 1 x + harmListEv harmBlks x x 1

private lemma g_rep_u : HasPolyRep3 10 10 10 (3 * harmListL1 harmBlks) (fun u _ _ => g_int_ev u) := by
  have h1 := harm_rep.diag_1uu
  have h2 := harm_rep.diag_u1u
  have h3 := harm_rep.diag_uu1
  have hsum := ((h1.add h2).add h3).widen (da' := 10) (db' := 10) (dc' := 10)
    (L' := 3 * harmListL1 harmBlks) (by omega) (by omega) (by omega) (by omega)
  exact hsum.congr (g := fun u _ _ => g_int_ev u) fun u _ _ => by unfold g_int_ev; ring

private def sosAF_ev (u v t : ℝ) : ℝ :=
  (sos_plain_s3.map fun b => cholPlainEv b u v t).sum +
  (sos_std_s3.map fun b => cholStdEv b u v t).sum +
  (sos_ulo.map fun b => cholPlainEv b u v t + cholPlainEv b v u t + cholPlainEv b t u v).sum +
  (sos_uhi.map fun b => cholPlainEv b u v t + cholPlainEv b v u t + cholPlainEv b t u v).sum

private lemma cast_foldl_plain (eu ev et : ℕ) (blks : List CholPlainBlk) :
    ((blks.foldl (fun a b => a + cholPlainKevShift eu ev et b) 0 : ℤ) : ℝ) =
      (blks.map fun b => cholPlainEv b ((2 : ℝ) ^ eu) ((2 : ℝ) ^ ev) ((2 : ℝ) ^ et)).sum := by
  have haux : ∀ (l : List CholPlainBlk) (acc : ℤ),
      ((l.foldl (fun a b => a + cholPlainKevShift eu ev et b) acc : ℤ) : ℝ) =
        (acc : ℝ) + (l.map fun b => cholPlainEv b ((2 : ℝ) ^ eu) ((2 : ℝ) ^ ev) ((2 : ℝ) ^ et)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b bs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      push_cast; rw [cast_cholPlainKevShift]; ring
  rw [haux blks 0]; simp

private lemma cast_foldl_plain3 (eu ev et : ℕ) (blks : List CholPlainBlk) :
    ((blks.foldl (fun a b => a + cholPlainKevShift eu ev et b + cholPlainKevShift ev eu et b
        + cholPlainKevShift et eu ev b) 0 : ℤ) : ℝ) =
      (blks.map fun b =>
        cholPlainEv b ((2 : ℝ) ^ eu) ((2 : ℝ) ^ ev) ((2 : ℝ) ^ et) +
        cholPlainEv b ((2 : ℝ) ^ ev) ((2 : ℝ) ^ eu) ((2 : ℝ) ^ et) +
        cholPlainEv b ((2 : ℝ) ^ et) ((2 : ℝ) ^ eu) ((2 : ℝ) ^ ev)).sum := by
  have haux : ∀ (l : List CholPlainBlk) (acc : ℤ),
      ((l.foldl (fun a b => a + cholPlainKevShift eu ev et b + cholPlainKevShift ev eu et b
          + cholPlainKevShift et eu ev b) acc : ℤ) : ℝ) =
        (acc : ℝ) + (l.map fun b =>
          cholPlainEv b ((2 : ℝ) ^ eu) ((2 : ℝ) ^ ev) ((2 : ℝ) ^ et) +
          cholPlainEv b ((2 : ℝ) ^ ev) ((2 : ℝ) ^ eu) ((2 : ℝ) ^ et) +
          cholPlainEv b ((2 : ℝ) ^ et) ((2 : ℝ) ^ eu) ((2 : ℝ) ^ ev)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b bs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      push_cast
      rw [cast_cholPlainKevShift, cast_cholPlainKevShift, cast_cholPlainKevShift]; ring
  rw [haux blks 0]; simp

private lemma cast_foldl_std (w D : ℕ) (blks : List CholStdBlk) :
    ((blks.foldl (fun a b => a + cholStdKev w D b) 0 : ℤ) : ℝ) =
      (blks.map fun b => cholStdEv b ((2 : ℝ) ^ w) ((2 : ℝ) ^ (w * D)) ((2 : ℝ) ^ (w * D * D))).sum := by
  have haux : ∀ (l : List CholStdBlk) (acc : ℤ),
      ((l.foldl (fun a b => a + cholStdKev w D b) acc : ℤ) : ℝ) =
        (acc : ℝ) + (l.map fun b => cholStdEv b ((2 : ℝ) ^ w) ((2 : ℝ) ^ (w * D)) ((2 : ℝ) ^ (w * D * D))).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b bs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      push_cast; rw [cast_cholStdKev]; ring
  rw [haux blks 0]; simp

private lemma id_slack (u v t : ℝ) :
    60 * (peval H_int u + peval H_int v + peval H_int t)
      - 4 * (e_int : ℝ) - 20 * harmListEv harmBlks 1 1 1
      - 60 * (g_int_ev u + g_int_ev v + g_int_ev t)
      - 480 * (harmListEv harmBlks u v t + harmListEv harmBlks u t v + harmListEv harmBlks v t u) =
    sosAF_ev u v t + ev3 res_slack_int u v t := by
  let f : ℝ → ℝ → ℝ → ℝ := fun u v t =>
    (60 * (peval H_int u + peval H_int v + peval H_int t)
      - 4 * (e_int : ℝ) - 20 * harmListEv harmBlks 1 1 1
      - 60 * (g_int_ev u + g_int_ev v + g_int_ev t)
      - 480 * (harmListEv harmBlks u v t + harmListEv harmBlks u t v + harmListEv harmBlks v t u))
    - (sosAF_ev u v t + ev3 res_slack_int u v t)
  suffices h0 : f u v t = 0 by dsimp only [f] at h0; linarith
  have hd := sos_exact_deg_ok
  have hH_u := (HasPolyRep3.of_peval_u_tight H_int).widen (da' := 10) (db' := 10) (dc' := 10)
    (by decide) (by omega) (by omega) (le_refl _)
  have hH3 : HasPolyRep3 10 10 10 (60 * (l1List H_int + l1List H_int + l1List H_int))
      (fun u v t => 60 * (peval H_int u + peval H_int v + peval H_int t)) := by
    have h := (hH_u.add hH_u.perm_vut).add hH_u.perm_tuv
    simpa [Int.natAbs_natCast] using h.smul_int 60
  have he : HasPolyRep3 10 10 10 (4 * e_int.natAbs) (fun _ _ _ => 4 * (e_int : ℝ)) := by
    have h := (HasPolyRep3.const (4 * e_int)).widen (da' := 10) (db' := 10) (dc' := 10)
      (by omega) (by omega) (by omega) (by rw [Int.natAbs_mul])
    exact h.congr fun _ _ _ => by push_cast; ring
  have hs111 : HasPolyRep3 10 10 10 (20 * (harmListKevShift 0 0 0 harmBlks).natAbs)
      (fun _ _ _ => 20 * harmListEv harmBlks 1 1 1) := by
    have h := (HasPolyRep3.const (20 * harmListKevShift 0 0 0 harmBlks)).widen (da' := 10) (db' := 10) (dc' := 10)
      (by omega) (by omega) (by omega) (by rw [Int.natAbs_mul])
    refine h.congr fun _ _ _ => ?_
    push_cast; rw [cast_harmListKevShift]; simp only [pow_zero]
  have hg3 : HasPolyRep3 10 10 10
      (60 * (3 * harmListL1 harmBlks + 3 * harmListL1 harmBlks + 3 * harmListL1 harmBlks))
      (fun u v t => 60 * (g_int_ev u + g_int_ev v + g_int_ev t)) := by
    have h := (g_rep_u.add g_rep_u.perm_vut).add g_rep_u.perm_tuv
    simpa [Int.natAbs_natCast] using h.smul_int 60
  have hs3 : HasPolyRep3 10 10 10 (480 * (3 * harmListL1 harmBlks))
      (fun u v t => 480 * (harmListEv harmBlks u v t + harmListEv harmBlks u t v + harmListEv harmBlks v t u)) := by
    have h1 := harm_rep.widen (da' := 10) (db' := 10) (dc' := 10) (by omega) (by omega) (by omega) (le_refl _)
    have h2 := h1.perm_utv
    have h3 := h1.perm_vtu
    have h123 := ((h1.add h2).add h3).widen (L' := 3 * harmListL1 harmBlks)
      (le_refl _) (le_refl _) (le_refl _) (by omega)
    simpa [Int.natAbs_natCast] using h123.smul_int 480
  have hrep_p : HasPolyRep3 10 10 10 (sos_plain_s3.foldl (fun a b => a + cholPlainL1 b) 0)
      (fun u v t => (sos_plain_s3.map fun b => cholPlainEv b u v t).sum) := by
    have b1 := HasPolyRep3.of_plain_deg10 hd.1 (by omega)
    have b2 := HasPolyRep3.of_plain_deg10 hd.2.1 (by omega)
    have b3 := HasPolyRep3.of_plain_deg10 hd.2.2.1 (by omega)
    have b4 := HasPolyRep3.of_plain_deg10 hd.2.2.2.1 (by omega)
    refine (((b1.add b2).add b3).add b4).widen (le_refl _) (le_refl _) (le_refl _)
      (by simp only [sos_plain_s3, List.foldl_cons, List.foldl_nil, zero_add]; omega) |>.congr fun u v t => ?_
    simp only [sos_plain_s3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
  have hrep_std : HasPolyRep3 10 10 10 (sos_std_s3.foldl (fun a b => a + cholStdL1 b) 0)
      (fun u v t => (sos_std_s3.map fun b => cholStdEv b u v t).sum) := by
    have b1 := HasPolyRep3.of_std_deg10 hd.2.2.2.2.1 (by omega)
    have b2 := HasPolyRep3.of_std_deg10 hd.2.2.2.2.2.1 (by omega)
    refine (b1.add b2).widen (le_refl _) (le_refl _) (le_refl _)
      (by simp only [sos_std_s3, List.foldl_cons, List.foldl_nil, zero_add]; omega) |>.congr fun u v t => ?_
    simp only [sos_std_s3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hrep_ulo : HasPolyRep3 10 10 10 (3 * sos_ulo.foldl (fun a b => a + cholPlainL1 b) 0)
      (fun u v t => (sos_ulo.map fun b => cholPlainEv b u v t + cholPlainEv b v u t + cholPlainEv b t u v).sum) := by
    have b1 := HasPolyRep3.of_plain_deg10 hd.2.2.2.2.2.2.1 (by omega)
    have b2 := HasPolyRep3.of_plain_deg10 hd.2.2.2.2.2.2.2.1 (by omega)
    have c1 := (b1.add b1.perm_vut).add b1.perm_tuv
    have c2 := (b2.add b2.perm_vut).add b2.perm_tuv
    refine (c1.add c2).widen (le_refl _) (le_refl _) (le_refl _)
      (by simp only [sos_ulo, List.foldl_cons, List.foldl_nil, zero_add]; omega) |>.congr fun u v t => ?_
    simp only [sos_ulo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hrep_uhi : HasPolyRep3 10 10 10 (3 * sos_uhi.foldl (fun a b => a + cholPlainL1 b) 0)
      (fun u v t => (sos_uhi.map fun b => cholPlainEv b u v t + cholPlainEv b v u t + cholPlainEv b t u v).sum) := by
    have b1 := HasPolyRep3.of_plain_deg10 hd.2.2.2.2.2.2.2.2.1 (by omega)
    have b2 := HasPolyRep3.of_plain_deg10 hd.2.2.2.2.2.2.2.2.2 (by omega)
    have c1 := (b1.add b1.perm_vut).add b1.perm_tuv
    have c2 := (b2.add b2.perm_vut).add b2.perm_tuv
    refine (c1.add c2).widen (le_refl _) (le_refl _) (le_refl _)
      (by simp only [sos_uhi, List.foldl_cons, List.foldl_nil, zero_add]; omega) |>.congr fun u v t => ?_
    simp only [sos_uhi, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hrep_res : HasPolyRep3 10 10 10 (l1Poly3 res_slack_int) (ev3 res_slack_int) :=
    HasPolyRep3.of_poly3 res_slack_int res_deg_ok
  have hrep_f : HasPolyRep3 10 10 10 l1AF f := by
    have hall := ((((hH3.sub he).sub hs111).sub hg3).sub hs3).sub
      ((((hrep_p.add hrep_std).add hrep_ulo).add hrep_uhi).add hrep_res)
    refine hall.widen (le_refl _) (le_refl _) (le_refl _) (by unfold l1AF; omega) |>.congr fun a b c => ?_
    dsimp only [f, sosAF_ev]
  have hzero : f ((2 : ℝ) ^ w_kron) ((2 : ℝ) ^ (w_kron * D_kron)) ((2 : ℝ) ^ (w_kron * D_kron * D_kron)) = 0 := by
    have hk := kron_ok
    unfold checkKronAF at hk
    simp only [beq_iff_eq] at hk
    set eu := w_kron
    set ev := w_kron * D_kron
    set et := w_kron * D_kron * D_kron
    have hcast :
      (((60 * (pevalZ H_int ((Nat.shiftLeft 1 eu : ℕ) : ℤ)
          + pevalZ H_int ((Nat.shiftLeft 1 ev : ℕ) : ℤ)
          + pevalZ H_int ((Nat.shiftLeft 1 et : ℕ) : ℤ))
        - 4 * e_int - 20 * harmListKevShift 0 0 0 harmBlks
        - 60 * ((harmListKevShift 0 eu eu harmBlks + harmListKevShift eu 0 eu harmBlks + harmListKevShift eu eu 0 harmBlks)
          + (harmListKevShift 0 ev ev harmBlks + harmListKevShift ev 0 ev harmBlks + harmListKevShift ev ev 0 harmBlks)
          + (harmListKevShift 0 et et harmBlks + harmListKevShift et 0 et harmBlks + harmListKevShift et et 0 harmBlks))
        - 480 * (harmListKevShift eu ev et harmBlks + harmListKevShift eu et ev harmBlks + harmListKevShift ev et eu harmBlks) : ℤ) : ℝ)) =
      (((sos_plain_s3.foldl (fun a b => a + cholPlainKevShift eu ev et b) 0
        + sos_std_s3.foldl (fun a b => a + cholStdKev w_kron D_kron b) 0
        + sos_ulo.foldl (fun a b => a + cholPlainKevShift eu ev et b + cholPlainKevShift ev eu et b + cholPlainKevShift et eu ev b) 0
        + sos_uhi.foldl (fun a b => a + cholPlainKevShift eu ev et b + cholPlainKevShift ev eu et b + cholPlainKevShift et eu ev b) 0
        + kev3Shift eu ev et res_slack_int : ℤ) : ℝ)) := by exact_mod_cast hk
    push_cast at hcast
    rw [cast_pevalZ, cast_pevalZ, cast_pevalZ,
      cast_harmListKevShift, cast_harmListKevShift, cast_harmListKevShift,
      cast_harmListKevShift, cast_harmListKevShift, cast_harmListKevShift,
      cast_harmListKevShift, cast_harmListKevShift, cast_harmListKevShift,
      cast_harmListKevShift, cast_harmListKevShift, cast_harmListKevShift,
      cast_harmListKevShift,
      cast_foldl_plain, cast_foldl_std, cast_foldl_plain3, cast_foldl_plain3,
      cast_kev3Shift] at hcast
    push_cast at hcast
    simp only [nat_shiftLeft_one_cast_real, pow_zero] at hcast
    dsimp only [f, sosAF_ev, g_int_ev, eu, ev, et] at hcast ⊢
    linarith
  exact eq_zero_of_kev3_zero (da := 10) (db := 10) (dc := 10) (D := D_kron) (w := w_kron)
    (by decide) (by decide) (by decide) (by decide) hrep_f l1_ok hzero u v t

private lemma sosAF_ev_nonneg {u v t : ℝ} (hu_lo : -4 / 5 ≤ u) (hu_hi : u ≤ 1)
    (hv_lo : -4 / 5 ≤ v) (hv_hi : v ≤ 1) (ht_lo : -4 / 5 ≤ t) (ht_hi : t ≤ 1)
    (hd : 0 ≤ detG u v t) : 0 ≤ sosAF_ev u v t := by
  have h1 : 0 ≤ ev3 blk_SOS_1_triv.mp u v t := by simp [blk_SOS_1_triv, ev3]
  have h2 : 0 ≤ ev3 blk_SOS_1_sign.mp u v t := by simp [blk_SOS_1_sign, ev3]
  have h3 : 0 ≤ ev3 blk_SOS_detG_triv.mp u v t := by simp [blk_SOS_detG_triv, ev3]; unfold detG at hd; linarith
  have h4 : 0 ≤ ev3 blk_SOS_detG_sign.mp u v t := by simp [blk_SOS_detG_sign, ev3]; unfold detG at hd; linarith
  have h5 : 0 ≤ ev3 blk_SOS_1_std.mp u v t := by simp [blk_SOS_1_std, ev3]
  have h6 : 0 ≤ ev3 blk_SOS_detG_std.mp u v t := by simp [blk_SOS_detG_std, ev3]; unfold detG at hd; linarith
  have h7a : 0 ≤ ev3 blk_SOS_ulo_even.mp u v t := by simp [blk_SOS_ulo_even, ev3]; linarith
  have h7b : 0 ≤ ev3 blk_SOS_ulo_even.mp v u t := by simp [blk_SOS_ulo_even, ev3]; linarith
  have h7c : 0 ≤ ev3 blk_SOS_ulo_even.mp t u v := by simp [blk_SOS_ulo_even, ev3]; linarith
  have h8a : 0 ≤ ev3 blk_SOS_ulo_odd.mp u v t := by simp [blk_SOS_ulo_odd, ev3]; linarith
  have h8b : 0 ≤ ev3 blk_SOS_ulo_odd.mp v u t := by simp [blk_SOS_ulo_odd, ev3]; linarith
  have h8c : 0 ≤ ev3 blk_SOS_ulo_odd.mp t u v := by simp [blk_SOS_ulo_odd, ev3]; linarith
  have h9a : 0 ≤ ev3 blk_SOS_uhi_even.mp u v t := by simp [blk_SOS_uhi_even, ev3]; linarith
  have h9b : 0 ≤ ev3 blk_SOS_uhi_even.mp v u t := by simp [blk_SOS_uhi_even, ev3]; linarith
  have h9c : 0 ≤ ev3 blk_SOS_uhi_even.mp t u v := by simp [blk_SOS_uhi_even, ev3]; linarith
  have h10a : 0 ≤ ev3 blk_SOS_uhi_odd.mp u v t := by simp [blk_SOS_uhi_odd, ev3]; linarith
  have h10b : 0 ≤ ev3 blk_SOS_uhi_odd.mp v u t := by simp [blk_SOS_uhi_odd, ev3]; linarith
  have h10c : 0 ≤ ev3 blk_SOS_uhi_odd.mp t u v := by simp [blk_SOS_uhi_odd, ev3]; linarith
  unfold sosAF_ev
  simp only [sos_plain_s3, sos_std_s3, sos_ulo, sos_uhi, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  linarith [cholPlainEv_nonneg blk_SOS_1_triv h1, cholPlainEv_nonneg blk_SOS_1_sign h2,
    cholPlainEv_nonneg blk_SOS_detG_triv h3, cholPlainEv_nonneg blk_SOS_detG_sign h4,
    cholStdEv_nonneg blk_SOS_1_std h5, cholStdEv_nonneg blk_SOS_detG_std h6,
    cholPlainEv_nonneg blk_SOS_ulo_even h7a, cholPlainEv_nonneg blk_SOS_ulo_even h7b,
    cholPlainEv_nonneg blk_SOS_ulo_even h7c, cholPlainEv_nonneg blk_SOS_ulo_odd h8a,
    cholPlainEv_nonneg blk_SOS_ulo_odd h8b, cholPlainEv_nonneg blk_SOS_ulo_odd h8c,
    cholPlainEv_nonneg blk_SOS_uhi_even h9a, cholPlainEv_nonneg blk_SOS_uhi_even h9b,
    cholPlainEv_nonneg blk_SOS_uhi_even h9c, cholPlainEv_nonneg blk_SOS_uhi_odd h10a,
    cholPlainEv_nonneg blk_SOS_uhi_odd h10b, cholPlainEv_nonneg blk_SOS_uhi_odd h10c]

private lemma S2_pos : (0 : ℝ) < (S2 : ℝ) := by norm_num [S2]

private lemma minorAF_bound {t : ℝ} (ht_lo : -4 / 5 ≤ t) (ht_lt : t < 1) :
    peval H_int t / (S2 : ℝ) ≤ (1 + (l1List res_y_int : ℝ) / (10 * (S2 : ℝ))) * phi t := by
  set y : ℝ := Real.sqrt ((1 - t) / 2)
  have hy_sq : y ^ 2 = (1 - t) / 2 := Real.sq_sqrt (by linarith)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hy_le1 : y ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have h1m2y : 1 - 2 * y ^ 2 = t := by linarith
  have hphi : phi t = (2 * y)⁻¹ := by
    unfold phi
    have h2 : 2 - 2 * t = (2 * y) ^ 2 := by linarith
    rw [h2, Real.sqrt_sq (by linarith)]
  have hid := peval_eq_zero_of_all _ minor_ok y
  simp only [peval_padd, peval_pscale, peval_pmul, peval_pneg, peval_chol1DPoly, peval_twoYH] at hid
  rw [h1m2y] at hid
  have h01 : peval [0, 10] y = 10 * y := by simp only [peval]; push_cast; ring
  have h02 : peval [9, 0, -10] y = 9 - 10 * y ^ 2 := by simp only [peval]; push_cast; ring
  have h03 : peval [0, 9, 0, -10] y = y * (9 - 10 * y ^ 2) := by simp only [peval]; push_cast; ring
  have hS : peval [-S2] y = -(S2 : ℝ) := by simp only [peval]; push_cast; ring
  rw [h01, h02, h03, hS] at hid
  have hnn0 : 0 ≤ chol1DEv sig_0 y := chol1DEv_nonneg _ _
  have hnn1 : 0 ≤ 10 * y * chol1DEv sig_1 y := mul_nonneg (by linarith) (chol1DEv_nonneg _ _)
  have hnn2 : 0 ≤ (9 - 10 * y ^ 2) * chol1DEv sig_2 y := mul_nonneg (by linarith) (chol1DEv_nonneg _ _)
  have hnn3 : 0 ≤ y * (9 - 10 * y ^ 2) * chol1DEv sig_3 y :=
    mul_nonneg (mul_nonneg hy_pos.le (by linarith)) (chol1DEv_nonneg _ _)
  have hres : peval res_y_int y ≤ (l1List res_y_int : ℝ) :=
    (le_abs_self _).trans (abs_peval_le_l1List res_y_int hy_pos.le hy_le1)
  have hkey : 10 * (2 * y * peval H_int t - (S2 : ℝ)) ≤ (l1List res_y_int : ℝ) := by
    push_cast at hid; linarith
  have hS2 : (0 : ℝ) < (S2 : ℝ) := S2_pos
  rw [hphi, div_le_iff₀ hS2]
  have h2y_pos : (0 : ℝ) < 2 * y := by linarith
  have hmul : peval H_int t * (2 * y) ≤ (1 + (l1List res_y_int : ℝ) / (10 * (S2 : ℝ))) * (S2 : ℝ) := by
    have hdiv : (l1List res_y_int : ℝ) / (10 * (S2 : ℝ)) * (S2 : ℝ) = (l1List res_y_int : ℝ) / 10 := by
      field_simp
    linarith
  have := (le_mul_inv_iff₀ h2y_pos).mpr hmul
  linarith

/-- **Antipodal-forcing exclusion (`[-4/5, 1]`)**: if all pairwise inner products of a 10-point
unit-sphere configuration are `≥ -4/5`, its Coulomb energy strictly exceeds `E_gsd_hi`. -/
theorem antiforcing_exclusion (x : Fin 10 → R3) (hu : ∀ i, ‖x i‖ = 1) (hinj : Function.Injective x)
    (hcap : ∀ i j : Fin 10, i ≠ j → -4 / 5 ≤ ⟪x i, x j⟫) :
    E_gsd_hi < coulombEnergy10 x := by
  let t : Fin 10 → Fin 10 → ℝ := fun i j => ⟪x i, x j⟫
  have ht_diag : ∀ i, t i i = 1 := fun i => by
    dsimp only [t]; rw [real_inner_self_eq_norm_sq, hu i]; norm_num
  have ht_sym : ∀ i j, t i j = t j i := fun i j => real_inner_comm (x j) (x i)
  have ht_hi : ∀ i j, t i j ≤ 1 := fun i j => inner_le_one_unit (hu i) (hu j)
  have ht_lt : ∀ i j, i ≠ j → t i j < 1 := fun i j hij =>
    inner_lt_one_of_ne_unit (hu i) (hu j) (fun h => hij (hinj h))
  have ht_abs : ∀ i j, |t i j| ≤ 1 := fun i j =>
    abs_le.mpr ⟨neg_one_le_inner_unit (hu i) (hu j), ht_hi i j⟩
  have hS2 : (0 : ℝ) < (S2 : ℝ) := S2_pos
  let H : ℝ → ℝ := fun u => peval H_int u / (S2 : ℝ)
  let s : ℝ → ℝ → ℝ → ℝ := fun u v w => harmListEv harmBlks u v w / (S2 : ℝ)
  let R1 : ℝ := (l1Poly3 res_slack_int : ℝ) / (180 * (S2 : ℝ))
  let R2 : ℝ := (l1List res_y_int : ℝ) / (10 * (S2 : ℝ))
  have hasm := cap_assembly_10 t ht_diag ht_sym H ((e_int : ℝ) / (S2 : ℝ)) s
  have hslack : ∀ i : Fin 10, ∀ j ∈ Finset.Ioi i, ∀ l ∈ Finset.Ioi j,
      -R1 ≤ (H (t i j) + H (t i l) + H (t j l)) / 3
        - (e_int : ℝ) / (S2 : ℝ) / 45
        - 8 * sym3 s (t i j) (t i l) (t j l)
        - ((s 1 (t i j) (t i j) + s (t i j) 1 (t i j) + s (t i j) (t i j) 1)
          + (s 1 (t i l) (t i l) + s (t i l) 1 (t i l) + s (t i l) (t i l) 1)
          + (s 1 (t j l) (t j l) + s (t j l) 1 (t j l) + s (t j l) (t j l) 1)) / 3
        - s 1 1 1 / 9 := by
    intro i j hj l hl
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hjl : j < l := Finset.mem_Ioi.mp hl
    have hil : i < l := lt_trans hij hjl
    have hid := id_slack (t i j) (t i l) (t j l)
    have hsos := sosAF_ev_nonneg
      (hcap i j (ne_of_lt hij)) (ht_hi i j)
      (hcap i l (ne_of_lt hil)) (ht_hi i l)
      (hcap j l (ne_of_lt hjl)) (ht_hi j l)
      (detG_nonneg_of_unit (hu i) (hu j) (hu l))
    have hres := (abs_le.mp (abs_ev3_le_l1Poly3 res_slack_int (ht_abs i j) (ht_abs i l) (ht_abs j l))).1
    have hge : -(l1Poly3 res_slack_int : ℝ) ≤
        60 * (peval H_int (t i j) + peval H_int (t i l) + peval H_int (t j l))
        - 4 * (e_int : ℝ) - 20 * harmListEv harmBlks 1 1 1
        - 60 * (g_int_ev (t i j) + g_int_ev (t i l) + g_int_ev (t j l))
        - 480 * (harmListEv harmBlks (t i j) (t i l) (t j l)
          + harmListEv harmBlks (t i j) (t j l) (t i l)
          + harmListEv harmBlks (t i l) (t j l) (t i j)) := by linarith
    have h180 : (0 : ℝ) < 180 * (S2 : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right hge h180.le
    have hsym3 : sym3 s (t i j) (t i l) (t j l) =
        (harmListEv harmBlks (t i j) (t i l) (t j l)
          + harmListEv harmBlks (t i j) (t j l) (t i l)
          + harmListEv harmBlks (t i l) (t j l) (t i j)) / (3 * (S2 : ℝ)) := by
      unfold sym3
      dsimp only [s]
      rw [harmListEv_symm harmBlks (t i l) (t i j) (t j l),
          harmListEv_symm harmBlks (t j l) (t i j) (t i l),
          harmListEv_symm harmBlks (t j l) (t i l) (t i j)]
      ring
    dsimp only [R1]
    rw [← neg_div]
    refine le_trans hdiv (le_of_eq ?_)
    rw [hsym3]
    dsimp only [H, s, g_int_ev]
    field_simp
    ring
  have hSumTriples : -120 * R1 ≤
      sumTriples10 (fun i j l =>
        (H (t i j) + H (t i l) + H (t j l)) / 3
        - (e_int : ℝ) / (S2 : ℝ) / 45
        - 8 * sym3 s (t i j) (t i l) (t j l)
        - ((s 1 (t i j) (t i j) + s (t i j) 1 (t i j) + s (t i j) (t i j) 1)
          + (s 1 (t i l) (t i l) + s (t i l) 1 (t i l) + s (t i l) (t i l) 1)
          + (s 1 (t j l) (t j l) + s (t j l) 1 (t j l) + s (t j l) (t j l) 1)) / 3
        - s 1 1 1 / 9) := by
    have hc : (∑ i : Fin 10, ∑ j ∈ Finset.Ioi i, (Finset.Ioi j).card : ℕ) = 120 := by decide
    have hcR : sumTriples10 (fun _ _ _ => (1 : ℝ)) = 120 := by
      unfold sumTriples10
      simpa [Finset.sum_const] using congrArg (Nat.cast (R := ℝ)) hc
    calc -120 * R1 = sumTriples10 (fun _ _ _ => -R1) := by
          unfold sumTriples10 at hcR ⊢
          have hmul : sumTriples10 (fun _ _ _ => -R1) = (-R1) * sumTriples10 (fun _ _ _ => (1 : ℝ)) := by
            unfold sumTriples10; simp only [Finset.mul_sum, mul_one]
          unfold sumTriples10 at hmul
          rw [hmul, hcR]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
          Finset.sum_le_sum fun l hl => hslack i j hj l hl
  have hHarm : 0 ≤ ∑ i : Fin 10, ∑ j : Fin 10, ∑ l : Fin 10, s (t i j) (t i l) (t j l) := by
    dsimp only [s, t]
    simp_rw [← Finset.sum_div]
    exact div_nonneg (sum_harmListEv_nonneg harmBlks Finset.univ x hu) hS2.le
  have hsumH_ge : (e_int : ℝ) / (S2 : ℝ) - 45 * R1 ≤ sumPairs10 (fun i j => H (t i j)) := by
    linarith [hasm, hSumTriples, hHarm]
  have hE_eq : coulombEnergy10 x = sumPairs10 (fun i j => phi (t i j)) := by
    unfold coulombEnergy10 sumPairs10
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact inv_norm_eq_phi (hu i) (hu j)
  have hsumH_le : sumPairs10 (fun i j => H (t i j)) ≤ (1 + R2) * coulombEnergy10 x := by
    rw [hE_eq]
    unfold sumPairs10
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    exact minorAF_bound (hcap i j hij) (ht_lt i j hij)
  have hbd : ((E_gsd_hi_num * 2 * (10 * S2 + (l1List res_y_int : ℤ)) : ℤ) : ℝ) <
      ((E_gsd_hi_den * (20 * e_int - 5 * (l1Poly3 res_slack_int : ℤ)) : ℤ) : ℝ) := by
    exact_mod_cast bound_ok
  push_cast at hbd
  have hdenE : (0 : ℝ) < (E_gsd_hi_den : ℝ) := by norm_num [E_gsd_hi_den]
  have h1R2_pos : 0 < 1 + R2 := by
    dsimp only [R2]
    have : (0 : ℝ) ≤ (l1List res_y_int : ℝ) / (10 * (S2 : ℝ)) := by positivity
    linarith
  have hstrict : (1 + R2) * E_gsd_hi < (e_int : ℝ) / (S2 : ℝ) - 45 * R1 := by
    dsimp only [R1, R2, E_gsd_hi]
    have hL : (1 + (l1List res_y_int : ℝ) / (10 * (S2 : ℝ))) * ((E_gsd_hi_num : ℝ) / (E_gsd_hi_den : ℝ)) =
        ((E_gsd_hi_num : ℝ) * 2 * (10 * (S2 : ℝ) + (l1List res_y_int : ℝ))) / (20 * (S2 : ℝ) * (E_gsd_hi_den : ℝ)) := by
      field_simp; ring
    have hR : (e_int : ℝ) / (S2 : ℝ) - 45 * ((l1Poly3 res_slack_int : ℝ) / (180 * (S2 : ℝ))) =
        ((E_gsd_hi_den : ℝ) * (20 * (e_int : ℝ) - 5 * (l1Poly3 res_slack_int : ℝ))) / (20 * (S2 : ℝ) * (E_gsd_hi_den : ℝ)) := by
      field_simp; ring
    rw [hL, hR]
    exact div_lt_div_of_pos_right hbd (by positivity)
  nlinarith

/-- Contrapositive: any low-energy 10-point configuration contains a near-antipodal pair `< -4/5`. -/
theorem exists_near_antipodal (x : Fin 10 → R3) (hu : ∀ i, ‖x i‖ = 1) (hinj : Function.Injective x)
    (hE : coulombEnergy10 x ≤ E_gsd_hi) :
    ∃ i j : Fin 10, i ≠ j ∧ ⟪x i, x j⟫ < -4 / 5 := by
  by_contra hno
  push Not at hno
  have hgt := antiforcing_exclusion x hu hinj hno
  linarith

end ThomsonN10.StageB.AntiForcingCert
