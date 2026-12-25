/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.FourWords

/-!
# `app:edits`: the terminal products

The terminal identity `eq:loss-product` and the edited determinants: an input entry, or an output
entry, of a prefix diagram times its proper determinant is, up to sign, the skew Schur function
of the edited diagram.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Matrix

private theorem sum_mul_heat_comm (u v : ℕ → HField) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), u i * heat v (N - i)
      = ∑ i ∈ Finset.range (N + 1), heat u i * v (N - i) := by
  have h : ∀ w : ℕ → HField, PowerSeries.mk (heat w) = PowerSeries.mk w * PowerSeries.mk hK := by
    intro w
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, heat]
    exact Finset.sum_congr rfl fun j _ => by
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_comm]
  have c : ∀ a b : ℕ → HField, PowerSeries.coeff N (PowerSeries.mk a * PowerSeries.mk b)
      = ∑ i ∈ Finset.range (N + 1), a i * b (N - i) := by
    intro a b
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun j _ => by rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rw [← c, ← c, h, h]
  congr 1
  ring

/-- **The terminal identity `eq:loss-product`**: for coequal diagrams the sum over the losses of
the products of complementary entries vanishes, with a sign for the label. -/
theorem loss_product {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (h : cellSchur F = cellSchur G) :
    ∑ v ∈ losses F G, (if v.1 = .Y
        then uA hF v.2 * vA (isConnectedSkew_rotate hG) (span F - v.2)
        else -(vA hF v.2 * uA (isConnectedSkew_rotate hG) (span F - v.2))) = 0 := by
  obtain ⟨hs, -, -, -⟩ := coequal_invariants hF hG h
  set N := span F with hN
  have hG' := isConnectedSkew_rotate hG
  have hsG' : span (rotate G) = N := by rw [span_rotate, hs]
  have cF := closedWord_wordX_wordY hF
  have cG : ClosedWord N (wordX G) (wordY G) := hs ▸ closedWord_wordX_wordY hG
  have hchi : chi hG' = chi hF := by
    have : lastLetter hG' = lastLetter hF := Subtype.ext hsG'
    simp only [chi, this, cellSchur_rotate, h]
  have hN0 : 0 < N := cF.pos
  set T : ℕ → HField := fun i => uA hF i * vA hG' (N - i) - vA hF i * uA hG' (N - i) with hT
  set S : ℕ → HField := fun i =>
    (if (Label.Y, i) ∈ losses F G then uA hF i * vA hG' (N - i) else 0)
      - (if (Label.X, i) ∈ losses F G then vA hF i * uA hG' (N - i) else 0) with hS
  have total : ∑ i ∈ Finset.range (N + 1), T i = 0 := by
    rw [hT, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (sum_mul_heat_comm _ _ _)
  have noloss : ∀ (l : Label) (i : ℕ), i = 0 ∨ i = N → (l, i) ∉ losses F G := by
    intro l i hi hm
    rw [mem_losses] at hm
    obtain ⟨-, h1, h0⟩ := hm
    have key : support (wordX F) (wordY F) l i = support (wordX G) (wordY G) l i := by
      have a := cF.cap_span
      have b := cG.cap_span
      rw [← hN] at a
      rcases hi with e | e
      · cases l <;> simp only [e, support, wordX_zero, wordY_zero]
      · cases l <;> simp only [e, support, a.1, a.2, b.1, b.2]
    omega
  have mid : ∀ i, 0 < i → i < N → T i = S i := by
    intro i hi0 hiN
    have bF := cF.binary_le hiN.le
    have bG := cG.binary_le hiN.le
    have hm : N - i < N := by omega
    have e1 : vA hG' (N - i) = 0 ↔ wordY G i = 1 := by
      rw [vA_eq_zero_iff hG' (hsG'.symm ▸ hm), mem_boundaryX_rotate hG,
        show span G - (N - i) = i by omega]
      simp only [boundaryY, Finset.mem_filter, Finset.mem_range, ← hs]
      omega
    have e2 : uA hG' (N - i) ≠ 0 ↔ wordX G i = 1 := by
      rw [uA_ne_zero_iff hG', mem_boundaryY_rotate hG, show span G - (N - i) = i by omega]
      simp only [boundaryX, Finset.mem_filter, Finset.mem_range, ← hs]
      omega
    have e3 : uA hF i ≠ 0 ↔ wordY F i = 1 := by
      rw [uA_ne_zero_iff hF]
      simp only [boundaryY, Finset.mem_filter, Finset.mem_range, ← hN]
      omega
    have e4 : vA hF i = 0 ↔ wordX F i = 1 := by
      rw [vA_eq_zero_iff hF (hN ▸ hiN)]
      simp only [boundaryX, Finset.mem_filter, Finset.mem_range, ← hN]
      omega
    have lY : (Label.Y, i) ∈ losses F G ↔ wordY F i = 1 ∧ wordY G i = 0 := by
      rw [mem_losses]; simp only [support, ← hN]; exact and_iff_right (by omega)
    have lX : (Label.X, i) ∈ losses F G ↔ wordX F i = 0 ∧ wordX G i = 1 := by
      rw [mem_losses]; simp only [support, ← hN]
      have : i < N + 1 := by omega
      omega
    have p1 : uA hF i * vA hG' (N - i)
        = if (Label.Y, i) ∈ losses F G then uA hF i * vA hG' (N - i) else 0 := by
      split
      next => rfl
      next hn =>
        rw [lY, not_and] at hn
        by_cases hy : wordY F i = 1
        · have : wordY G i = 1 := by have := hn hy; have := bG.2; omega
          rw [e1.mpr this, mul_zero]
        · rw [not_not.mp (mt e3.mp hy), zero_mul]
    have p2 : vA hF i * uA hG' (N - i)
        = if (Label.X, i) ∈ losses F G then vA hF i * uA hG' (N - i) else 0 := by
      split
      next => rfl
      next hn =>
        rw [lX, not_and] at hn
        by_cases hx : wordX F i = 1
        · rw [e4.mpr hx, zero_mul]
        · have h0 : wordX F i = 0 := by have := bF.1; omega
          rw [not_not.mp (mt e2.mp (hn h0)), mul_zero]
    simp only [hT, hS]
    rw [← p1, ← p2]
  have ends : T 0 + T N = 0 := by
    have v0 : vA hG' N = chi hF := by rw [← hsG', vA_span, hchi]
    have vN : vA hF N = chi hF := by rw [hN, vA_span]
    have u0 : uA hF N = 0 := uA_of_le hF le_rfl
    have u1 : uA hG' N = 0 := uA_of_le hG' hsG'.le
    simp only [hT, Nat.sub_zero, Nat.sub_self, uA_zero, vA_zero, u0, u1, v0, vN]
    ring
  have S0 : S 0 = 0 := by
    simp only [hS, ite_eq_right (noloss _ 0 (Or.inl rfl)), sub_self]
  have SN : S N = 0 := by
    simp only [hS, ite_eq_right (noloss _ N (Or.inr rfl)), sub_self]
  have sumS : ∑ i ∈ Finset.range (N + 1), S i = 0 := by
    have split : ∀ f : ℕ → HField, ∑ i ∈ Finset.range (N + 1), f i
        = f 0 + (∑ i ∈ Finset.Ico 1 N, f i) + f N := by
      intro f
      rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN0]
    rw [split, S0, SN, zero_add, add_zero,
      ← Finset.sum_congr rfl fun i hi => mid i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2]
    rw [split] at total
    linear_combination total - ends
  have grid : losses F G = (({.X, .Y} : Finset Label) ×ˢ Finset.range (N + 1)).filter
      (· ∈ losses F G) := by
    ext ⟨l, i⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨fun hm => ⟨⟨by cases l <;> simp, (mem_losses.mp hm).1⟩, hm⟩, fun h => h.2⟩
  conv_lhs => rw [grid]
  rw [Finset.sum_filter, Finset.sum_product_right]
  refine Eq.trans ?_ sumS
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_pair (by decide)]
  simp only [hS, reduceCtorEq, ite_false, ite_true]
  split_ifs <;> ring

/-! ## The edited determinants -/

/-- The Jacobi--Trudi determinant may be read on any increasing listing of the two supports. -/
theorem cellSchur_eq_jtDet_of_image {C : Diagram} (hC : IsConnectedSkew C) {m : ℕ}
    {x y : Fin m → ℕ} (hx : StrictMono x) (hy : StrictMono y)
    (ix : Finset.univ.image x = boundaryX C) (iy : Finset.univ.image y = boundaryY C) :
    cellSchur C = jtDet x y := by
  obtain ⟨S⟩ := nonempty_seats hC
  have hm : m = S.rows + 1 := by
    have h1 := congrArg Finset.card (ix.trans S.image_x.symm)
    rw [Finset.card_image_of_injective _ hx.injective,
      Finset.card_image_of_injective _ S.x_mono.injective] at h1
    simpa using h1
  subst hm
  have ex : x = S.x := by
    refine (hx.range_inj_of_wellFoundedLT S.x_mono).mp ?_
    have := congrArg (fun s : Finset ℕ => (s : Set ℕ)) (ix.trans S.image_x.symm)
    simpa using this
  have ey : y = S.y := by
    refine (hy.range_inj_of_wellFoundedLT S.y_mono).mp ?_
    have := congrArg (fun s : Finset ℕ => (s : Set ℕ)) (iy.trans S.image_y.symm)
    simpa using this
  rw [ex, ey]
  exact S.schur_eq

/-- Replacing column `j` of the proper square by the forcing moves column zero of the whole
square into its sorted place, with sign `(-1)^j`. -/
private theorem det_updateCol_forcing {n : ℕ} (X : Fin n → ℕ) (Y : Fin (n + 1) → ℕ) (h0 : Y 0 = 0)
    (j : Fin n) :
    ((Matrix.of fun a b : Fin n => hh ((X a : ℤ) - Y b.succ)).updateCol j
        (fun a => hh (X a : ℤ))).det
      = (-1) ^ (j : ℕ) *
        (Matrix.of fun a b : Fin n => hh ((X a : ℤ) - Y (j.succ.succAbove b))).det := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.pos; omega⟩
  set M := (Matrix.of fun a b : Fin (m + 1) => hh ((X a : ℤ) - Y b.succ)).updateCol j
    (fun a => hh (X a : ℤ)) with hM
  have e : M.submatrix id (Fin.cycleRange j).symm
      = Matrix.of fun a b : Fin (m + 1) => hh ((X a : ℤ) - Y (j.succ.succAbove b)) := by
    ext a b
    rw [submatrix_apply, id, of_apply, hM]
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · rw [Fin.cycleRange_symm_zero, updateCol_self, Fin.succ_succAbove_zero, h0, Nat.cast_zero,
        sub_zero]
    · rw [Fin.cycleRange_symm_succ, updateCol_ne (Fin.succAbove_ne j b'), of_apply,
        Fin.succ_succAbove_succ]
  have := congrArg Matrix.det e
  rw [det_permute', Equiv.Perm.sign_symm, Fin.sign_cycleRange] at this
  rw [← this]
  push_cast
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-- **The edited determinant for an input entry** (`S_{F,1}[i] = +- s_{C_F(r)} / K_F(i)`): `C` is
the prefix diagram `P` without its terminal cap and without the support date `i` of `Y`. -/
theorem uA_mul_properDet {P C : Diagram} (hP : IsConnectedSkew P) (hC : IsConnectedSkew C)
    (S : Seats P) {i : ℕ} (hi : i ∈ boundaryY P) (hi0 : 0 < i)
    (hx : boundaryX C = boundaryX P \ {span P}) (hy : boundaryY C = boundaryY P \ {i}) :
    ∃ ε : HField, (ε = 1 ∨ ε = -1) ∧
      uA hP i * algebraMap Lambda HField S.properDet
        = ε * algebraMap Lambda HField (cellSchur C) := by
  obtain ⟨j0, hj0⟩ := S.mem_boundaryY.mp hi
  obtain ⟨j, rfl⟩ : ∃ j : Fin S.rows, j0 = j.succ := by
    rcases Fin.eq_zero_or_eq_succ j0 with rfl | h
    · rw [S.y_zero] at hj0; omega
    · exact h
  set y' : Fin S.rows → ℕ := fun k => S.y (j.succ.succAbove k) with hy'
  have mx : StrictMono S.properX := fun a b hab => S.x_mono (Fin.castSucc_lt_castSucc_iff.mpr hab)
  have my : StrictMono y' := S.y_mono.comp (Fin.strictMono_succAbove _)
  have ix : Finset.univ.image S.properX = boundaryX C := by
    rw [hx]
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton, S.mem_boundaryX]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨⟨a.castSucc, rfl⟩, fun e => ?_⟩
      exact (Fin.castSucc_lt_last a).ne (S.x_mono.injective (e.trans S.x_last.symm))
    · rintro ⟨⟨a, rfl⟩, hne⟩
      obtain ⟨b, rfl⟩ : ∃ b : Fin S.rows, a = b.castSucc := by
        rcases Fin.eq_castSucc_or_eq_last a with h | rfl
        · exact h
        · exact absurd S.x_last hne
      exact ⟨b, rfl⟩
  have iy : Finset.univ.image y' = boundaryY C := by
    rw [hy]
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton, S.mem_boundaryY]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨⟨_, rfl⟩, fun e => ?_⟩
      exact Fin.succAbove_ne j.succ a (S.y_mono.injective (e.trans hj0.symm))
    · rintro ⟨⟨a, rfl⟩, hne⟩
      have : a ≠ j.succ := fun e => hne (e ▸ hj0)
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq this
      exact ⟨b, by rw [hy']; exact congrArg S.y hb⟩
  have hdet : (S.properMatrix.updateCol j S.forcing).det
      = (-1) ^ (j : ℕ) * cellSchur C := by
    rw [cellSchur_eq_jtDet_of_image hC mx my ix iy]
    have ef : S.forcing = fun a => hh (S.properX a : ℤ) := by
      funext a
      rw [hh_natCast]
      rfl
    rw [ef]
    exact det_updateCol_forcing S.properX S.y S.y_zero j
  have hnum : S.numer j = (-1) ^ ((j : ℕ) + 1) * cellSchur C := by
    have : S.numer j = -(S.properMatrix.updateCol j S.forcing).det := by
      unfold Seats.numer
      rw [Pi.neg_apply, ← cramer_eq_adjugate_mulVec, cramer_apply]
    rw [this, hdet, pow_succ]
    ring
  refine ⟨(-1) ^ ((j : ℕ) + 1), neg_one_pow_eq_or _ _, ?_⟩
  rw [uA_eq_input hP S, ← hj0, S.input_succ, div_mul_cancel₀ _ S.properDet_map_ne_zero, hnum,
    map_mul, map_pow, map_neg, map_one]

/-- **The edited determinant for an output entry** (`S_{F,2}[i] = +- s_{C_F(r)} / K_F(i)`): `C`
is the prefix diagram `P` without its terminal cap and with the missing test date `i` added to
`X`. -/
theorem vA_mul_properDet {P C : Diagram} (hP : IsConnectedSkew P) (hC : IsConnectedSkew C)
    (S : Seats P) {i : ℕ} (hi : i ∉ boundaryX P)
    (hx : boundaryX C = insert i (boundaryX P \ {span P}))
    (hy : boundaryY C = boundaryY P) :
    ∃ ε : HField, (ε = 1 ∨ ε = -1) ∧
      vA hP i * algebraMap Lambda HField S.properDet
        = ε * algebraMap Lambda HField (cellSchur C) := by
  have mx : StrictMono S.properX := fun a b hab => S.x_mono (Fin.castSucc_lt_castSucc_iff.mpr hab)
  have ix : Finset.univ.image S.properX = boundaryX P \ {span P} := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton, S.mem_boundaryX]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨⟨a.castSucc, rfl⟩, fun e => ?_⟩
      exact (Fin.castSucc_lt_last a).ne (S.x_mono.injective (e.trans S.x_last.symm))
    · rintro ⟨⟨a, rfl⟩, hne⟩
      obtain ⟨b, rfl⟩ : ∃ b : Fin S.rows, a = b.castSucc := by
        rcases Fin.eq_castSucc_or_eq_last a with h | rfl
        · exact h
        · exact absurd S.x_last hne
      exact ⟨b, rfl⟩
  have hiX : i ∉ Finset.univ.image S.properX := by
    rw [ix]
    exact fun h => hi (Finset.mem_sdiff.mp h).1
  have hcard : (insert i (Finset.univ.image S.properX)).card = S.rows + 1 := by
    rw [Finset.card_insert_of_notMem hiX, Finset.card_image_of_injective _ mx.injective]
    simp
  set x' := (insert i (Finset.univ.image S.properX)).orderEmbOfFin hcard with hx'
  have ix' : Finset.univ.image x' = insert i (Finset.univ.image S.properX) :=
    Finset.image_orderEmbOfFin_univ _ _
  obtain ⟨r, hr⟩ : ∃ r, x' r = i := by
    have : i ∈ Finset.univ.image x' := ix' ▸ Finset.mem_insert_self _ _
    simpa using this
  have hrows : (fun a => x' (r.succAbove a)) = S.properX := by
    have m : StrictMono fun a => x' (r.succAbove a) :=
      x'.strictMono.comp (Fin.strictMono_succAbove r)
    have himg : Finset.univ.image (fun a => x' (r.succAbove a))
        = Finset.univ.image S.properX := by
      refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hk
        have : x' (r.succAbove a) ∈ insert i (Finset.univ.image S.properX) :=
          ix' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
        refine (Finset.mem_insert.mp this).resolve_left fun e => ?_
        exact Fin.succAbove_ne r a (x'.injective (e.trans hr.symm))
      · rw [Finset.card_image_of_injective _ m.injective,
          Finset.card_image_of_injective _ mx.injective]
    refine (m.range_inj_of_wellFoundedLT mx).mp ?_
    have := congrArg (fun s : Finset ℕ => (s : Set ℕ)) himg
    simpa using this
  set M : Matrix (Fin (S.rows + 1)) (Fin (S.rows + 1)) HField :=
    (Matrix.of fun a b => hh ((x' a : ℤ) - S.y b)).map (algebraMap Lambda HField) with hM
  have hdet : M.det = algebraMap Lambda HField (cellSchur C) := by
    rw [cellSchur_eq_jtDet_of_image hC x'.strictMono S.y_mono (by rw [hx, ← ix]; exact ix')
      (by rw [hy]; exact S.image_y), hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  set w : Fin (S.rows + 1) → HField := fun b => uA hP (S.y b) with hw
  have hMw : M *ᵥ w = Pi.single r (vA hP i) := by
    funext a
    have e : (M *ᵥ w) a = vA hP (x' a) := (S.heat_eq_sum (isInput_uA hP).support (x' a)).symm
    rw [e]
    rcases eq_or_ne a r with rfl | ha
    · rw [Pi.single_eq_same, hr]
    · rw [Pi.single_eq_of_ne ha]
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
      rw [congrFun hrows b]
      refine vA_test hP (S.mem_boundaryX.mpr ⟨_, rfl⟩) fun h => ?_
      exact (Fin.castSucc_lt_last b).ne (S.x_mono.injective (h.trans S.x_last.symm))
  have hadj := congrFun (congrArg (M.adjugate *ᵥ ·) hMw) 0
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    mulVec_single, col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at hadj
  have hw0 : w 0 = 1 := by simp only [hw, S.y_zero, uA_zero]
  have hcof : M.adjugate 0 r
      = (-1) ^ (r : ℕ) * algebraMap Lambda HField S.properDet := by
    rw [adjugate_fin_succ_eq_det_submatrix, Fin.val_zero, add_zero]
    congr 1
    have e : M.submatrix r.succAbove (0 : Fin (S.rows + 1)).succAbove
        = (algebraMap Lambda HField).mapMatrix S.properMatrix := by
      ext a b
      simp only [hM, submatrix_apply, map_apply, of_apply, RingHom.mapMatrix_apply,
        Seats.properMatrix, Fin.zero_succAbove, congrFun hrows a]
      rfl
    rw [e, ← RingHom.map_det, S.det_properMatrix]
  rw [hw0, mul_one, hdet, hcof] at hadj
  refine ⟨(-1) ^ (r : ℕ), neg_one_pow_eq_or _ _, ?_⟩
  rw [hadj]
  rw [show (-1 : HField) ^ (r : ℕ) * ((-1) ^ (r : ℕ) * algebraMap Lambda HField S.properDet
      * vA hP i) = ((-1) ^ (r : ℕ) * (-1) ^ (r : ℕ)) *
        (vA hP i * algebraMap Lambda HField S.properDet) by ring, ← mul_pow]
  norm_num

end SkewExistenceAyb.Induction
