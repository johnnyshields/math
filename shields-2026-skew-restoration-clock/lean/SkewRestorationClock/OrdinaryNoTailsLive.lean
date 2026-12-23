/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.OrdinaryNoTails

/-!
# The true cap and exact pole lift in the live no-tail comparison

The two earlier cap windows are paid by original vacancy transport. Their
complete affine solves have zero top-raw slope even when there are live
interior panels. Once a true panel is known to have a lower-field proper
part plus its actual simple pole, the paired residue determines that entire
pole tensor in the original field, not only its specialized value.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock

open SkewGluing MarkedInner SkewAreaInduction Polynomial
open SkewCoframeRigidity.Coframe (rowPos)

/-- At a true cap with vacant input `w`, the affine slope of the actual
complete creation solve vanishes. No specialization is used. -/
theorem ordinary_no_tail_vacant_cap_slope {D : Diagram} {w : ℕ} (h : NoTailVacant D w) :
    directedMarkedCapSlope D w = 0 := by
  apply directed_marked_cap_slope_zero_of_absent_row
  intro i hi
  change rowPos (profileBetaDiagram (cellProfile D).2) i.val = w at hi
  exact h.1 (Finset.mem_image.mpr ⟨i.val, Finset.mem_univ _, hi⟩)

/-- Both actual true coframes of an ordinary no-tail HH mate lie in the
lower field before specialization at its marked pole. The actual cap cuts
and zero slopes are produced from complete original Schur equality. -/
theorem ordinary_no_tail_actual_caps_lower {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (α : markedCapLowerField ω.width) :
    directedMarkedCap H ω.width = (directedMarkedCapCenter H ω.width α).map
      (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField) ∧
    directedMarkedCap (rotate H) ω.width = (directedMarkedCapCenter (rotate H) ω.width α).map
      (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField) := by
  obtain ⟨h, h'⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hH hwhole
  have hc (A : Diagram) (hv : NoTailVacant A ω.width) :
      directedMarkedCap A ω.width = (directedMarkedCapCenter A ω.width α).map
        (algebraMap (markedCapLowerField ω.width) PhysicalCoframeField) := by
    have he := directed_marked_cap_affine A ω.width α
    rw [ordinary_no_tail_vacant_cap_slope hv] at he
    have hconst : (markedCapRawEval ω.width).comp Polynomial.C =
        algebraMap (markedCapLowerField ω.width) PhysicalCoframeField := by
      ext x
      exact Polynomial.aeval_C (physicalCoframeLetters ω.width) x
    simpa only [ordinaryRawCoframe, sub_zero, Polynomial.map_zero, mul_zero, add_zero,
      Polynomial.map_map, hconst] using he.symm
  exact ⟨hc H h.1, hc (rotate H) h'.1⟩

private theorem no_tail_native_coframe_cutoff {U : Diagram} (hU : IsConnectedSkew U)
    {k : ℕ} (hk : span U ≤ k) : (cellPhysicalCoframe U).coeff k = 0 := by
  classical
  let B := profileBetaDiagram (cellProfile U).2
  have hB : SkewCoframeRigidity.Coframe.span B = span U := native_profile_span hU
  have hk₀ : 0 < k := by have := span_pos hU; omega
  have hcol (i : Fin (cellProfile U).1) :
      k ≠ SkewCoframeRigidity.Coframe.colPos B i := by
    have h := SkewCoframeRigidity.Coframe.colPos_lt_span B i
    rw [hB] at h
    omega
  change (physicalCoframe B).coeff k = _
  unfold physicalCoframe SkewCoframeRigidity.Coframe.coframeOf
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, hk₀.ne', ite_false, zero_add,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  exact Finset.sum_eq_zero fun i _ => by simp [hcol i]

private theorem no_tail_cut_pred_height {D : Diagram} (hD : IsConnectedSkew D)
    {w : ℕ} (hw : 0 < w) (hb : w ≤ span D) (hc : HasPhysicalSquareCutBefore D w) :
    hwd D ((w : ℤ) - 1) = 1 := by
  have hn : w - 1 < span D := by omega
  have h := (physical_square_cut_after_iff_word_height hD hn).mp
    (by rw [show w - 1 + 1 = w by omega]; exact hc)
  rwa [Nat.cast_sub (show 1 ≤ w by omega), Nat.cast_one] at h

private theorem no_tail_span_cut (U : Diagram) (hU : IsConnectedSkew U) :
    HasPhysicalSquareCutBefore U (span U) := by
  intro i
  have h := physical_exterior_flags_absent U hU
  exact ⟨fun _ => (h i).2.2.2, fun _ => (h i).2.2.1⟩

/-- Two literal cap words through the proper mark, together with the absent
last output flag, identify the full directed cap with the mark's intrinsic
coframe. This is an equality of polynomials, not merely a residue. -/
theorem ordinary_no_tail_cap_of_proper_words {D U : Diagram}
    (hD : IsConnectedSkew D) (hU : IsConnectedSkew U) (hw : span U < span D)
    (c₀ : HasPhysicalSquareCutBefore D (span U))
    (c₁ : HasPhysicalSquareCutBefore D (span U + 1))
    (hY : Yw D (span U : ℤ) = 0)
    (hword : ∀ k : ℕ, k < span U → Xw D k = Xw U k ∧ Yw D k = Yw U k) :
    directedMarkedCap D (span U) = cellPhysicalCoframe U := by
  have hw₀ : 0 < span U := by have := span_pos hU; omega
  ext k
  by_cases hk : k < span U
  · have hC := physical_coframe_coeff_eq_before_cut
      (profileBetaDiagram_connected (cellProfile D).2) c₁ (show k < span U + 1 by omega)
    exact hC.symm.trans (cell_coframe_window_of_words hD hU hw₀ hw.le le_rfl
      (no_tail_cut_pred_height hD hw₀ hw.le c₀)
      (no_tail_cut_pred_height hU hw₀ le_rfl (no_tail_span_cut U hU)) hword hk)
  · have hU0 := no_tail_native_coframe_cutoff hU (Nat.le_of_not_gt hk)
    rw [hU0]
    rcases lt_or_eq_of_le (Nat.le_of_not_gt hk) with h | h
    · exact directed_marked_cap_coeff_zero_above hD hw
        ((physical_square_cut_after_iff_word_height hD hw).mp c₁) h
    · subst k
      exact directed_marked_cap_coeff_zero_of_closed_word hD hw₀ hw.le hY

/-- In the original ordinary no-tail source the complete true cap coframes
are the two intrinsic coframes of the marked diagram in its actual directions. -/
theorem ordinary_no_tail_source_cap_pair {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) :
    directedMarkedCap (ω.compose D) ω.width = cellPhysicalCoframe ω.W ∧
      directedMarkedCap (rotate (ω.compose D)) ω.width = cellPhysicalCoframe (rotate ω.W) := by
  let F := ω.compose D
  let w := ω.width
  have hF := hω.1.isConnectedSkew_compose hD
  have hW := hω.nonemptyMark.2.1
  have hWw : span ω.W = w := rfl
  have hwZ : (w : ℤ) = ω.widthZ := rfl
  have hw : (0 : ℤ) < w := by rw [hwZ]; have := hω.width_pos; omega
  obtain ⟨hN, _, _⟩ := ordinary_source_marked_square_cuts hω hp hD
  obtain ⟨hL, hR⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hF rfl
  have hY : Yw F (w : ℤ) = 0 := by
    have he := (ordinary_first_mark_closed_words hω ha hp hph hD
      (k := (w : ℤ)) hw.le hwZ.le).2
    rw [he, ← show (span ω.W : ℤ) = w from rfl]
    exact Yw_span (span_pos hW)
  have hYr : Yw (rotate F) (w : ℤ) = 0 := by
    have he := (ordinary_turned_first_mark_closed_words hω ha hp hph hD
      (k := 0) le_rfl (by omega)).2
    simpa only [sub_zero, ← hwZ, Xw_zero] using he
  change directedMarkedCap F w = cellPhysicalCoframe ω.W ∧
    directedMarkedCap (rotate F) w = cellPhysicalCoframe (rotate ω.W)
  constructor
  · rw [← hWw]
    apply ordinary_no_tail_cap_of_proper_words hF hW hN hL.2.1 hL.2.2 hY
    intro k hk
    have hkZ : (k : ℤ) < ω.widthZ := by
      rw [← hwZ, ← hWw]
      exact_mod_cast hk
    have he := ordinary_first_mark_closed_words hω ha hp hph hD
      (k := (k : ℤ)) (by positivity) hkZ.le
    rw [ite_eq_right hkZ.ne, sub_zero] at he
    exact he
  · have hwr : span (rotate ω.W) = w := span_rotate.trans hWw
    rw [← hwr]
    have hr₀ : HasPhysicalSquareCutBefore (rotate F) (span (rotate ω.W)) := by
      rw [hwr]
      exact hR.2.1
    have hr₁ : HasPhysicalSquareCutBefore (rotate F) (span (rotate ω.W) + 1) := by
      rw [hwr]
      exact hR.2.2
    have hrY : Yw (rotate F) (span (rotate ω.W) : ℤ) = 0 := by
      rw [hwr]
      exact hYr
    apply ordinary_no_tail_cap_of_proper_words (isConnectedSkew_rotate hF)
      (isConnectedSkew_rotate hW) (by rw [hwr, span_rotate]; exact hN) hr₀ hr₁ hrY
    intro k hk
    by_cases h0 : k = 0
    · simp [h0, Xw_zero, Yw_zero]
    have hkZ : (k : ℤ) < w := by rw [hwr] at hk; exact_mod_cast hk
    have hk₀ : (0 : ℤ) < k := by exact_mod_cast Nat.pos_of_ne_zero h0
    have he := ordinary_turned_first_mark_closed_words hω ha hp hph hD
      (k := (w : ℤ) - k) (by omega) (by omega)
    rw [← hwZ, sub_sub_cancel, ite_eq_right (show (w : ℤ) - k ≠ 0 by omega), sub_zero] at he
    have hf : (span (rotate ω.W) : ℤ) = w := by exact_mod_cast hwr
    have hwrd : Xw (rotate ω.W) (k : ℤ) = Yw ω.W ((w : ℤ) - k) ∧
        Yw (rotate ω.W) (k : ℤ) = Xw ω.W ((w : ℤ) - k) := by
      rw [Xw_of_mem (P := rotate ω.W) (by omega) (by omega),
        Yw_of_mem (P := rotate ω.W) (by omega) (by omega), wordB_rotate hW, wordA_rotate hW,
        show (span ω.W : ℤ) = w from rfl,
        Xw_of_mem (P := ω.W) (by omega) (by omega),
        Yw_of_mem (P := ω.W) (by omega) (by omega)]
      exact ⟨rfl, rfl⟩
    exact ⟨he.1.trans hwrd.1.symm, he.2.trans hwrd.2.symm⟩

/-- The actual mate cap product is the intrinsic product of the positive mark
through its inclusive width, prior to any live selection. -/
theorem ordinary_no_tail_original_cap_product {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H) :
    ∀ k ≤ ω.width, (directedMarkedCap H ω.width * directedMarkedCap (rotate H) ω.width).coeff k =
      (cellPhysicalCoframe ω.W * cellPhysicalCoframe (rotate ω.W)).coeff k := by
  have hF := hω.1.isConnectedSkew_compose hD
  have hs := span_eq_of_cellSchur_eq hF hH hwhole
  obtain ⟨hw, _, _⟩ := ordinary_source_marked_square_cuts hω hp hD
  obtain ⟨h, h'⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hH hwhole
  have h1 := (physical_square_cut_after_iff_word_height hH (by omega : ω.width < span H)).mp h.2.2
  have h2 := (physical_square_cut_after_iff_word_height (isConnectedSkew_rotate hH)
    (by rw [span_rotate]; omega : ω.width < span (rotate H))).mp h'.2.2
  have he := inclusive_directed_cap_product_of_compose hω hp hD hH hwhole h1 h2
  obtain ⟨hF₀, hF₁⟩ := ordinary_no_tail_source_cap_pair hω ha hp hph hD
  rw [hF₀, hF₁] at he
  exact fun k hk => (he k hk).symm

section Lift

variable {L K : Type*} [Field L] [Field K] {w : ℕ}
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1))

private theorem no_tail_pole_nonzero (e : L[X] →+* K) (he : Function.Injective e) (α : L) :
    e (X - C α) ≠ 0 := by
  intro h
  have heq : (X - C α : L[X]) = 0 := he (h.trans (map_zero e).symm)
  have hc := congrArg (fun f : L[X] => f.coeff 1) heq
  simp at hc

/-- Lift the full observed residue back to the original raw field. The two
matrices `P` and `U` here are over the lower field, supplied respectively by
the actual proper inverse and the normalized border tensor. An equality of
corners or an unevaluated regular-gauge hypothesis is not enough for this step. -/
theorem ordinary_no_tail_lift_exact_residue (e : L[X] →+* K) (he : Function.Injective e)
    (α : L) (Q : Mat K) (P U V : Mat L)
    (hsplit : Q = P.map (e.comp Polynomial.C) - (e (X - C α))⁻¹ • U.map (e.comp Polynomial.C))
    (hres : HasClearedLiveMatrix e α Q V) :
    U = -V ∧ Q = P.map (e.comp Polynomial.C) + (e (X - C α))⁻¹ • V.map (e.comp Polynomial.C) := by
  let χ : L[X] := X - C α
  let N : Mat (L[X]) := χ • P.map (Polynomial.C : L →+* L[X]) - U.map (Polynomial.C : L →+* L[X])
  have hχ : e χ ≠ 0 := no_tail_pole_nonzero e he α
  have hEval : N.map e = e χ • Q := by
    apply Matrix.ext
    intro i j
    have hs := congrArg (fun A : Mat K => A i j) hsplit
    change Q i j = e (C (P i j)) - (e χ)⁻¹ * e (C (U i j)) at hs
    change e (χ * C (P i j) - C (U i j)) = e χ * Q i j
    rw [map_sub, map_mul, hs, mul_sub, ← mul_assoc, mul_inv_cancel₀ hχ, one_mul]
  have hAt : N.map (evalRingHom α) = -U := by
    apply Matrix.ext
    intro i j
    change (χ * C (P i j) - C (U i j)).eval α = -U i j
    simp [χ]
  have hNew := hasClearedLiveMatrix_of_exact e α N hEval hAt
  have hZero : HasClearedLiveMatrix e α (0 : Mat K) (0 : Mat L) :=
    hasClearedLiveMatrix_of_exact e α 0 (by ext i j; simp) (by ext i j; simp)
  have h := paired_live_matrix_specialize e he α hNew hZero hres hZero rfl
  simp only [add_zero] at h
  have hU : U = -V := by rw [← h, neg_neg]
  constructor
  · exact hU
  · apply Matrix.ext
    intro i j
    have hs := congrArg (fun A : Mat K => A i j) hsplit
    rw [hU] at hs
    simpa only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, Matrix.neg_apply, map_neg, mul_neg, sub_neg_eq_add] using hs

end Lift

end SkewRestorationClock
