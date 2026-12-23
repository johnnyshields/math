/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedShapeBalanced
import SkewRestorationBash.Exit.MixedCapReaderStart
import SkewRestorationBash.Exit.MixedPrivateExcludedCovered
import SkewRestorationBash.Exit.MixedT0aUnitEnd

/-!
# The owner chain of the all-east mixed (c) source at \(t=0\)

The forward first cap carries the only reader start \(c_f\); the turned first cap ends in a unit
(`UnitEnd`).  The source first rows (`mixed_source_owner_data_t0a`), the turned corner, the window
increments with cuts at \(c_f\) and at the unit, the stationarity of the mate above the offset
\(d=w-c_f\), the owner data (`mixed_owner_spec_t0a`), the cap bit sum and the owner package are the
steps of the covered chain with the turned reader start replaced by the unit end; the proofs are
those of the covered chain with \(c_t\) formally equal to \(w\).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

local notation "inc" => positiveRawEmbedding

/-- `mixed_c_forward_cut_of_cap` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_c_forward_cut_of_cap_t0a {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (_ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    {c : Fin (χ.ω.width + 1)}
    (hcR : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) c)
    (htc : t < (c.val : ℤ)) :
    (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < c.val ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < c.val ∧ Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, -, cF, -⟩ := ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hwN : χ.ω.width < N + 1 := by
    have : χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨-, B, hB, -⟩ := tts_read_band_board hF hFTop hN hwp cF (j := 1) (by omega) (by omega)
  have htot : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card := by
    have e1 : B.rows = Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hB x).1]
    have e2 : B.cols = Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hB x).2]
    rw [← e1, ← e2]; exact B.card_rows_eq_card_cols
  have hcap := cap_suffix_counts_of_readerStart hF hFTop hwN hcut hcR
  refine prefix_counts_of_suffix _ _ c.val htot ?_
  have hD := hχ.1.1
  have hflags : ∀ x : Fin (χ.ω.width + 1), c.val ≤ x.val →
      ((Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1 ↔
          Xw (χ.ω.compose χ.D) (x.val : ℤ) = 1) ∧
        (Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1 ↔
          Yw (χ.ω.compose χ.D) (x.val : ℤ) = 1)) := by
    intro x hx
    have hxw : x.val ≤ χ.ω.width := Nat.lt_succ_iff.mp x.isLt
    have hp1 := mixed_c_source_pin_flags hχ hW hc hI hph (j := 1) (by omega) (by omega)
      (hAE 1 (by omega) (by omega)) hxw
    have hp0 := mixed_c_source_pin_words hχ hW hc hph (j := 0) (Nat.zero_le _) hxw
    simp only [Nat.zero_mul, Nat.zero_add] at hp0
    have hxt : ¬ ((x.val : ℕ) : ℤ) = t := by omega
    have hX0 : Xw χ.D ((0 : ℕ) : ℤ) = 0 := Xw_zero _
    refine ⟨?_, ?_⟩
    · rw [hp1.1, hp0.1, hX0]
      by_cases hs : ((x.val : ℕ) : ℤ) = s
      · rw [ite_eq_left hs]; simp [hs]
      · rw [ite_eq_right hs, ite_eq_right hxt]
        simp [hs, hxt]
    · rw [hp1.2, hp0.2]
  have e1 : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => c.val ≤ x.val ∧
        Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        c.val ≤ x.val ∧ Xw (χ.ω.compose χ.D) (x.val : ℤ) = 1)) := by
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, ((hflags x h1).1.mp h2)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, ((hflags x h1).1.mpr h2)⟩
  have e2 : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => c.val ≤ x.val ∧
        Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        c.val ≤ x.val ∧ Yw (χ.ω.compose χ.D) (x.val : ℤ) = 1)) := by
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, ((hflags x h1).2.mp h2)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, ((hflags x h1).2.mpr h2)⟩
  rw [e1, e2]; exact hcap

/-- `mixed_turned_corner` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_turned_corner_t0a {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (_ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (r : Fin (χ.ω.width + 1) → CohField)
    (hrS : padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) r)
    (hrsupp : ∀ b : Fin (χ.ω.width + 1), χ.ω.width - cf.val < b.val → r b = 0) :
    ∀ j a : Fin (χ.ω.width + 1), j.val = χ.ω.width - cf.val → a = cf →
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (1 * χ.ω.period.toNat) χ.ω.width 0 j =
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (0 * χ.ω.period.toNat) χ.ω.width a (Fin.last χ.ω.width) := by
  classical
  revert hcut hcutr cf hcf r hrS hrsupp
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hcut hcutr cf hcf r hrS hrsupp
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, -, -⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hfit : ∀ i, i ≤ M → i * p + (w + 1) ≤ N + 1 + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p hi
    omega
  have hfitN : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hcf1 := cf.isLt
  have hcf0 := hcf.pos
  let G := (cellProfile F₀).2
  have hGr' : G.rotate.xi 0 = ((N + 1 : ℕ) : ℤ) := (profile_rotate_top G).trans hFTop
  let Qf := padSource G hFTop false
  let Qt := padSource G hFTop true
  let g := gridCoframeUnit (paddedWholeCoframeCap G hFTop)
  let g' := gridCoframeUnit (paddedWholeCoframeCap G.rotate hGr')
  let X (j : ℕ) := padWin Qf (j * p) w
  let Y (j : ℕ) := padWin Qt (j * p) w
  have hdual : ∀ j, j ≤ M → ordinaryCapFrameTurn g' g (X j) = Y (M - j) := by
    intro j hj
    have h := grid_window_duality hF hN hj hFTop cF cFr (hfit j hj) (hfit (M - j) (Nat.sub_le _ _))
    change ordinaryCapFrameTurn g' g (padWin Qf (j * p) w) = padWin Qt ((M - j) * p) w
    rw [padWin_eq _ (hfit j hj), padWin_eq _ (hfit (M - j) (Nat.sub_le _ _))]
    exact h
  have hbitC : ordinarySourceLiveBit χ.D ((M - 1 : ℕ) : ℤ) = ordinarySourceLiveBit χ.D ((1 : ℕ) : ℤ) := by
    rw [hAE (M - 1) (by omega) (by omega), hAE 1 (by omega) (by omega)]
  have hread : (oneTailOriginalRead F₀ hF hNF false) = (⟨F₀, hFTop⟩ : NoTailRead N) := rfl
  have hXband : ∀ j, j < M → X j = oneTailBand (⟨F₀, hFTop⟩ : NoTailRead N) p w j := by
    intro j hj
    have := padWin_eq_band_false hF hNF hFTop (hfitN j hj)
    rw [hread] at this
    exact this
  have hX1 : X (M - 1) = X 1 := by
    rw [hXband (M - 1) (by omega), hXband 1 (by omega)]
    have := mixed_c_source_band_eq_of_bits hχ hW hc hI hph hF hNF hN cF (j := M - 1) (j' := 1)
      (by omega) (by omega) (by omega) (by omega) hbitC
    rw [hread] at this
    exact this
  have hY1 : ordinaryCapFrameTurn g' g (X 1) = Y 1 := by
    have h := hdual (M - 1) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self (by omega : 1 ≤ M), hX1] at h
    exact h
  -- the last column of the cap window vanishes below the start
  have hXc : ∀ a : Fin (w + 1), a.val < cf.val → X 0 a (Fin.last w) = 0 := by
    intro a ha
    have e := ordinary_one_tail_actual_cap_window_map (oneTailOriginalRead F₀ hF hNF false) hN
      hwp hM cF (OneTailActualCap.ofCut F₀ w hcut)
    have h1 := congrFun (congrFun e a) (Fin.last w)
    have e2 : X 0 = oneTailBand (oneTailOriginalRead F₀ hF hNF false) p w 0 := by
      have := padWin_eq_band_false hF hNF hFTop (hfitN 0 (by omega))
      exact this
    change X 0 a (Fin.last w) = 0
    rw [e2, ← h1]
    exact (congrArg positiveRawEmbedding ((hcf.column hw).1 a ha)).trans (map_zero _)
  have hX10 : X 1 - X 0 = Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) r := hrS
  have hrow : ∀ a b : Fin (w + 1), X 1 a b = X 0 a b + (Pi.single (0 : Fin (w + 1)) (1 : CohField) : Fin (w + 1) → CohField) a * r b := by
    intro a b
    have h1 := congrFun (congrFun hX10 a) b
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply] at h1
    linear_combination h1
  have hX1c : ∀ a : Fin (w + 1), a.val < cf.val → X 1 a (Fin.last w) = 0 := by
    intro a ha
    rw [hrow a (Fin.last w), hXc a ha]
    by_cases ha0 : a = 0
    · subst ha0
      have : r (Fin.last w) = 0 := hrsupp _ (by change w - cf.val < w; omega)
      rw [this]; ring
    · have e : (Pi.single (0 : Fin (w + 1)) (1 : CohField) : Fin (w + 1) → CohField) a = 0 := by
        simp only [Pi.single_apply, ha0, ite_false]
      rw [e]; ring
  intro j a hj ha
  have hcorner := frame_turn_first_row_corner g' g (grid_unit_coeff_zero _) (grid_unit_coeff_zero _)
    (X 1) cf.val hX1c j a hj (by rw [ha])
  change Y 1 0 j = X 0 a (Fin.last w)
  rw [← hY1, hcorner]
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at ha; have := hcf.pos; rw [← ha] at this; simp at this
  have e : (Pi.single (0 : Fin (w + 1)) (1 : CohField) : Fin (w + 1) → CohField) a = 0 := by
    simp only [Pi.single_apply, ha0, ite_false]
  rw [hrow a (Fin.last w), e]; ring

/-- `mixed_source_owner_data` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_source_owner_data_t0a {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)) :
    ∃ r y : Fin (χ.ω.width + 1) → CohField,
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) r) ∧
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y) ∧
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) ∧
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) ∧
      (∀ b : Fin (χ.ω.width + 1), χ.ω.width - cf.val < b.val → r b = 0) ∧
      (∀ b : Fin (χ.ω.width + 1), χ.ω.width - cf.val < b.val → y b = 0) ∧
      (∀ b : Fin (χ.ω.width + 1), b.val = χ.ω.width - cf.val → r b = 0) := by
  classical
  revert hcut hcutr cf hcf hunit
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hcut hcutr cf hcf hunit
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, -, -⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hfitN : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hct1 := ct.isLt
  have hcf1 := cf.isLt
  have hcf0 := hcf.pos
  have hct0 := (show 0 < ct.val by omega)
  -- the cuts
  have h1 := mixed_c_unit_cut hχ hW hc hI hph ht hAE hM hctw
  have h2 := mixed_c_forward_cut_of_cap_t0a hχ hW hc hI hph ht hF hNF hFTop hAE hcut hcf htf
  have h2' := mixed_c_turned_split_of_forward hχ hW hc hI hph hF hNF hFTop hAE
    (L₂ := cf.val) (by omega) h2
  -- the first rows
  obtain ⟨r, hr, hr0⟩ := mixed_c_source_first_row_support hχ hW hc hI hph hF hFTop hN hwp
    (by omega) cF (j := 1) (by omega) (by omega) (hAE 1 (by omega) (by omega))
    (L := w + 1 - ct.val) (by omega) h1
  have hFs : span F₀ = M * p + w := hFspan
  obtain ⟨y, hy, hy0⟩ := mixed_c_source_turned_first_row_support hχ hW hc hI hph hF hGr hN hwp
    (by omega) cFr (k := 1) (by omega) (by omega)
    (by simpa using hAE (M - 1) (by omega) (by omega)) (L := w + 1 - cf.val) (by omega) h2'
  have hread : ∀ b : Bool, (oneTailOriginalRead F₀ hF hNF b) =
      (if b then (⟨rotate F₀, hGr⟩ : NoTailRead N) else ⟨F₀, hFTop⟩) := by
    intro b; cases b <;> rfl
  have hXband : ∀ j, j < M → padWin (padSource (cellProfile F₀).2 hFTop false) (j * p) w =
      oneTailBand (⟨F₀, hFTop⟩ : NoTailRead N) p w j := by
    intro j hj
    have := padWin_eq_band_false hF hNF hFTop (hfitN j hj)
    rw [hread false] at this
    exact this
  have hYband : ∀ j, j < M → padWin (padSource (cellProfile F₀).2 hFTop true) (j * p) w =
      oneTailBand (⟨rotate F₀, hGr⟩ : NoTailRead N) p w j := by
    intro j hj
    have := padWin_eq_band_true hF hNF hFTop (hfitN j hj)
    rw [hread true] at this
    exact this
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left _ (by omega)
  have hf0 := window_zero_first_row (⟨F₀, hFTop⟩ : NoTailRead N)
    (show 0 + (w + 1) ≤ N + 1 by omega) (by simpa using cF.2 0 (by omega))
  have ht0' := window_zero_first_row (⟨rotate F₀, hGr⟩ : NoTailRead N)
    (show 0 + (w + 1) ≤ N + 1 by omega) (by simpa using cFr.2 0 (by omega))
  refine ⟨r, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hXband 1 (by omega), hXband 0 (by omega)]; exact hr
  · rw [hYband 1 (by omega), hYband 0 (by omega)]; exact hy
  · intro b
    rw [hXband 0 (by omega)]
    have e : oneTailBand (⟨F₀, hFTop⟩ : NoTailRead N) p w 0 = noTailWindow ⟨F₀, hFTop⟩ 0 (w + 1) := by
      simp [oneTailBand]
    rw [e]; exact hf0 b
  · intro b
    rw [hYband 0 (by omega)]
    have e : oneTailBand (⟨rotate F₀, hGr⟩ : NoTailRead N) p w 0 =
        noTailWindow ⟨rotate F₀, hGr⟩ 0 (w + 1) := by
      simp [oneTailBand]
    rw [e]; exact ht0' b
  · intro b hb; exact hr0 b (by change w + 1 - ct.val ≤ b.val; omega)
  · intro b hb; exact hy0 b (by change w + 1 - cf.val ≤ b.val; omega)
  · intro b hb; exact hr0 b (by change w + 1 - ct.val ≤ b.val; omega)

/-- `mixed_c_source_window_increments_of_caps` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_c_source_window_increments_of_caps_t0a {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (_hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (_hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)) :
    (∀ j, 0 < j → j < span χ.D →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
            (j * χ.ω.period.toNat) χ.ω.width =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
            (1 * χ.ω.period.toNat) χ.ω.width) ∧
      (∀ j, 0 < j → j < span χ.D →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (j * χ.ω.period.toNat) χ.ω.width =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (1 * χ.ω.period.toNat) χ.ω.width) ∧
      ∀ (σ : Bool) (j t' : ℕ), j + t' ≤ span χ.D →
        ∀ a b : Fin (χ.ω.width + 1),
          a.val + (χ.ω.width - cf.val) < b.val →
          (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ)
              ((j + t') * χ.ω.period.toNat) χ.ω.width -
            padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ)
              (j * χ.ω.period.toNat) χ.ω.width) a b = 0 := by
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  obtain ⟨hM2, hw0, -⟩ := ordinary_one_tail_original_grid hχ hW hI hF rfl
  have h1 := mixed_c_unit_cut hχ hW hc hI hph ht hAE hM2 hctw
  have h2 := mixed_c_forward_cut_of_cap_t0a hχ hW hc hI hph ht hF hNF hFTop hAE hcut hcf htf
  have hct1 := ct.isLt
  have hcf1 := cf.isLt
  have hct0 := (show 0 < ct.val by omega)
  obtain ⟨hA, hB, hC⟩ := mixed_c_source_window_increments_of_cuts hχ hW hc hI hph hF hNF hFTop hAE
    (L₁ := χ.ω.width + 1 - ct.val) (L₂ := cf.val) (by omega) (by omega) h1 h2
  refine ⟨hA, hB, fun σ j t' hjt a b hab => hC σ j t' hjt a b ?_⟩
  have : max (χ.ω.width + 1 - ct.val - 1) (χ.ω.width - cf.val) =
      max (χ.ω.width - cf.val) (χ.ω.width - ct.val) := by
    rw [max_comm]; congr 1; omega
  have hm : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - cf.val := by omega
  rw [this, hm]; exact hab

/-- `mixed_mate_stationary_above_offset` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_mate_stationary_above_offset_t0a {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)) :
    ∀ j, j ≤ span χ.D → ∀ a b : Fin (χ.ω.width + 1),
      a.val + (χ.ω.width - cf.val) < b.val →
      padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width a b =
        padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat)
          χ.ω.width a b := by
  classical
  revert hcut hcutr cf hcf hunit
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hcut hcutr cf hcf hunit
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  have hGr : (cellProfile (rotate F₀)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead F₀ hF hNF true).top
  obtain ⟨-, -, hSrc⟩ := mixed_c_source_window_increments_of_caps_t0a hχ hW hc hI hph ht hF hNF hFTop
    hGr hAE hcut hcutr hcf hunit
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hω : χ.ω.IsLegalNonempty := ⟨hωL, hW⟩
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]; exact_mod_cast hχ.1.two_le_period
  have hfit : ∀ i, i ≤ M → i * p + (w + 1) ≤ N + 1 + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p hi
    omega
  have hSchur : (cellProfile F₀).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  obtain ⟨c, hcdef⟩ : ∃ c : Fin (w + 1), c = if cf ≤ ct then cf else ct := ⟨_, rfl⟩
  have hcw : w - c.val = w - cf.val := by
    rw [hcdef]; split_ifs with h
    · have : (cf : ℕ) ≤ ct := h
      omega
    · have : (ct : ℕ) < cf := not_le.mp h
      omega
  have hvan : ∀ (hcH : HasPhysicalSquareCutBefore H (w + 1))
      (hcHr : HasPhysicalSquareCutBefore (rotate H) (w + 1)) (a : Fin (w + 1)),
      a.val < c.val →
      liveCapNormalized (OneTailActualCap.ofCut H w hcH).physicalBoard.inverse
          (OneTailActualCap.ofCut H w hcH).no_zero a (Fin.last w) = 0 ∧
        liveCapNormalized (OneTailActualCap.ofCut (rotate H) w hcHr).physicalBoard.inverse
          (OneTailActualCap.ofCut (rotate H) w hcHr).no_zero a (Fin.last w) = 0 := by
    intro hcH hcHr a ha
    have hPair := ordinary_one_tail_original_true_cap_pair hF hH hs hNF hNH hN hwp hM cF cFr cH cHr
      (OneTailActualCap.ofCut F₀ w hcut) (OneTailActualCap.ofCut (rotate F₀) w hcutr)
      (OneTailActualCap.ofCut H w hcH) (OneTailActualCap.ofCut (rotate H) w hcHr)
    by_cases h : cf ≤ ct
    · have hcc : c = cf := by rw [hcdef, ite_eq_left h]
      rw [hcc] at ha
      exact BlockCorner.pair_support_below_of_vanish hw _ _ _ _ hPair hcf
        (fun a' ha' => (BlockCorner.unit_end_column _ hw hunit) a' (by have : (cf : ℕ) ≤ ct := h; omega)) a ha
    · exact absurd (by omega : cf ≤ ct) h
  have hmate := mate_terminal_first_row_zero_of_vanish hχ hW hI hH hs hNH hHTop c hvan
  let Qm := padSource (cellProfile H).2 hHTop
  let Qs := padSource (cellProfile F₀).2 hFTop
  let A (σ : Bool) (j : ℕ) := padWin (Qm σ) (j * p) w
  let S (σ : Bool) (j : ℕ) := padWin (Qs σ) (j * p) w
  let cc (σ : Bool) (t q k : ℕ) : CohField :=
    if h : t * p + q < N + 1 + 1 then
      columnCoefficients (Qm σ *ᵥ Pi.single (⟨t * p + q, h⟩ : Fin (N + 1 + 1)) 1) (t * p + k)
    else 0
  let ff (σ : Bool) (t q k : ℕ) : CohField :=
    if h : t * p + q < N + 1 + 1 then
      columnCoefficients (Qs σ *ᵥ Pi.single (⟨t * p + q, h⟩ : Fin (N + 1 + 1)) 1) (t * p + k)
    else 0
  have hNode : ∀ j ≤ M, A false j + A true j = S false j + S true j := by
    intro j hj
    exact padWin_add_eq (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hSelf : ∀ j ≤ M, ∀ q < w + 1,
      let T := ordinaryStrideShift CohField (w + 1) q
      tracePair T T (A false j) (A false j) + tracePair T T (A true j) (A true j) =
        tracePair T T (S false j) (S false j) + tracePair T T (S true j) (S true j) := by
    intro j hj q hq T
    have h := padded_ordinary_window_self_trace hωL hp2 hχ.1.1 hI hH hs hFTop hHTop j hj q
      (by omega) (hfit j hj)
    have e : ∀ Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) CohField,
        padWin Q (j * p) w = Q.submatrix (strideWindow (hfit j hj)) (strideWindow (hfit j hj)) :=
      fun Q => padWin_eq Q (hfit j hj)
    change tracePair T T (padWin (Qm false) (j * p) w) (padWin (Qm false) (j * p) w) +
        tracePair T T (padWin (Qm true) (j * p) w) (padWin (Qm true) (j * p) w) =
      tracePair T T (padWin (Qs false) (j * p) w) (padWin (Qs false) (j * p) w) +
        tracePair T T (padWin (Qs true) (j * p) w) (padWin (Qs true) (j * p) w)
    simp only [Qm, Qs, padSource, e]
    exact h
  have hEdge : ∀ j t q, (t = 1 ∨ t = M) → j + t ≤ M → q < w + 1 →
      let T := ordinaryStrideShift CohField (w + 1) q
      pathEdge T (Shields.toeplitzLower (cc false t q) (w + 1)) (A false j) (A false (j + t)) +
        pathEdge T (Shields.toeplitzLower (cc true t q) (w + 1)) (A true j) (A true (j + t)) =
      pathEdge T (Shields.toeplitzLower (ff false t q) (w + 1)) (S false j) (S false (j + t)) +
        pathEdge T (Shields.toeplitzLower (ff true t q) (w + 1)) (S true j) (S true (j + t)) := by
    intro j t q ht hjt hq T
    have ht1 : 1 ≤ t := by rcases ht with h | h <;> omega
    have htM : t ≤ M := by omega
    have hu : t * p + q < N + 1 + 1 := by
      have := Nat.mul_le_mul_right p htM
      omega
    have hsum : (j + t) * p = j * p + t * p := Nat.add_mul _ _ _
    have hb : j * p + t * p + (w + 1) ≤ N + 1 + 1 := by rw [← hsum]; exact hfit (j + t) hjt
    have h := padded_balanced_adjacent_of_ordinary_chart_stride hωL hp2 hχ.1.1 hI hH hs hFTop
      hHTop j t ht1 hjt (⟨t * p + q, hu⟩ : Fin (N + 1 + 1)) q rfl (hfit j (by omega)) hb
    have ea : ∀ Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) CohField,
        padWin Q (j * p) w =
          Q.submatrix (strideWindow (hfit j (by omega))) (strideWindow (hfit j (by omega))) :=
      fun Q => padWin_eq Q (hfit j (by omega))
    have eb : ∀ Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) CohField,
        padWin Q ((j + t) * p) w = Q.submatrix (strideWindow hb) (strideWindow hb) := by
      intro Q
      rw [hsum]; exact padWin_eq Q hb
    change pathEdge T (Shields.toeplitzLower (cc false t q) (w + 1))
        (padWin (Qm false) (j * p) w) (padWin (Qm false) ((j + t) * p) w) +
      pathEdge T (Shields.toeplitzLower (cc true t q) (w + 1))
        (padWin (Qm true) (j * p) w) (padWin (Qm true) ((j + t) * p) w) =
      pathEdge T (Shields.toeplitzLower (ff false t q) (w + 1))
        (padWin (Qs false) (j * p) w) (padWin (Qs false) ((j + t) * p) w) +
      pathEdge T (Shields.toeplitzLower (ff true t q) (w + 1))
        (padWin (Qs true) (j * p) w) (padWin (Qs true) ((j + t) * p) w)
    simp only [Qm, Qs, padSource, cc, ff, dite_eq_left hu, ea, eb]
    exact h
  have hEnd : ∀ q < w + 1, w - c.val < q →
      cc false M q 0 - cc true M q 0 = 0 ∨
        cc false M q 0 - cc true M q 0 = -(cc false 1 q 0 - cc true 1 q 0) := by
    intro q hq hqc
    left
    have hu : M * p + q < N + 1 + 1 := by omega
    obtain ⟨h1, h2⟩ := hmate (hfit M le_rfl) ⟨q, hq⟩ hqc
    have e (Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) CohField)
        (h : Q (strideWindow (hfit M le_rfl) 0) (strideWindow (hfit M le_rfl) ⟨q, hq⟩) = 0) :
        columnCoefficients (Q *ᵥ Pi.single (⟨M * p + q, hu⟩ : Fin (N + 1 + 1)) 1) (M * p + 0) =
          0 := by
      rw [Matrix.mulVec_single_one]
      have hlt : M * p + 0 < N + 1 + 1 := by omega
      simp only [columnCoefficients, dite_eq_left hlt]
      exact h
    simp only [cc, dite_eq_left hu, Qm, padSource]
    rw [e _ h1, e _ h2, sub_zero]
  rw [← hcw] at hSrc
  exact fun j hj a b hab => ordinary_boundary_stationary_upper (d := w + 1) (L := M)
    (d0 := w - c.val) A S cc ff (by omega) hNode hSelf hEdge hEnd
    (fun σ j t _ hjt a b hab => hSrc σ j t hjt a b (by omega)) j hj a b (by omega)

set_option maxHeartbeats 1600000 in
/-- `mixed_owner_spec` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_owner_spec_t0a {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr))
    (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1) (hwN : χ.ω.width < N + 1)
    (hspanU : span U = χ.ω.width - cf.val)
    (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) :
    ∃ r y : Fin (χ.ω.width + 1) → CohField,
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) r) ∧
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y) ∧
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) ∧
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) ∧
      (∀ b : Fin (χ.ω.width + 1), χ.ω.width - cf.val < b.val → r b = 0) ∧
      (∀ b : Fin (χ.ω.width + 1), χ.ω.width - cf.val < b.val → y b = 0) ∧
      MixedOwnerSpec (χ := χ) hNH hH hHTop (χ.ω.width - cf.val) U hU
          (r ⟨χ.ω.width - cf.val, by omega⟩) (y ⟨χ.ω.width - cf.val, by omega⟩) := by
  classical
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hrd⟩ := mixed_source_owner_data_t0a hχ hW hc hI hph ht
    hF hNF hFTop (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top hAE hcut hcutr hcf hunit
  have hcorner := mixed_turned_corner_t0a hχ hW hc hI hph ht hF hNF hFTop hAE hcut hcutr hcf r hrS hrs
  have hstat := mixed_mate_stationary_above_offset_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hunit
  have hinc := mixed_c_source_window_increments_of_caps_t0a hχ hW hc hI hph ht hF hNF hFTop
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top hAE hcut hcutr hcf hunit
  revert hcut hcutr cf hcf hunit hcN hwN hspanU hprime hr0 hy0 hrs hys hrd hcorner hstat hinc hrS hyS r y
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hcut hcutr cf hcf hunit hcN hwN hspanU hprime r y hrS hyS hr0 hy0 hrs hys hrd hcorner hstat hinc
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  refine ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, ?_⟩
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hcf1 := cf.isLt
  have hct1 := ct.isLt
  have hcf0 := hcf.pos
  have hcutF : HasPhysicalSquareCutBefore F₀ (w + 1) := hcut
  have hdw : w - cf.val < w := by omega
  have hmax : max (w - cf.val) (w - ct.val) = w - cf.val := by omega
  try rw [hmax] at hstat hinc
  have hGr : (cellProfile (rotate F₀)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead F₀ hF hNF true).top
  unfold MixedOwnerSpec
  refine ⟨fun j hj a b hab => hstat j hj a b hab, by omega, hdw, hspanU, ?_⟩
  have hd0 : 0 < p := by omega
  have hfit : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hfit1 : 1 * p + (w + 1) ≤ N + 1 := hfit 1 (by omega)
  have hfit0' : 0 + (w + 1) ≤ N + 1 := by omega
  let G := (cellProfile H).2
  let Gs := (cellProfile F₀).2
  let Rmf := oneTailOriginalRead H hH hNH false
  let Rmt := oneTailOriginalRead H hH hNH true
  let Rsf := oneTailOriginalRead F₀ hF hNF false
  let Rst := oneTailOriginalRead F₀ hF hNF true
  have cutsOf : ∀ (D : Diagram) (g : OrdinaryRibbonGridCuts D M p w),
      HasPhysicalSquareCutBefore D (0 + (w + 1)) ∧ HasPhysicalSquareCutBefore D (1 * p) ∧
        HasPhysicalSquareCutBefore D (1 * p + (w + 1)) := by
    intro D g
    refine ⟨?_, g.1 1 (by omega) (by omega), ?_⟩
    · simpa [Nat.add_assoc] using g.2 0 (by omega)
    · simpa only [Nat.add_assoc] using g.2 1 (by omega)
  let cU : SelectedCoordinate U hU := (exists_selectedCoordinate hU).some
  refine ⟨cU, fun h1 h2 => ?_⟩
  have hspanU' : CornerGluing.span U = w - cf.val := hspanU
  let j₀ : Fin (w + 1) := ⟨w - cf.val, by omega⟩
  have hj₀ : j₀.val = CornerGluing.span U := hspanU'.symm
  have hSchur : Gs.schur = G.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  let Qm := padSource G hHTop
  let Qs := padSource Gs hFTop
  have hNode : ∀ j, padWin (Qm false) (j * p) w + padWin (Qm true) (j * p) w =
      padWin (Qs false) (j * p) w + padWin (Qs true) (j * p) w := fun j =>
    padWin_add_eq (padded_whole_normalized_pair Gs G hFTop hHTop hSchur)
  have hbMf : ∀ j, j < M → noTailWindow Rmf (j * p) (w + 1) = padWin (Qm false) (j * p) w :=
    fun j hj => (padWin_eq_band_false hH hNH hHTop (hfit j hj)).symm
  have hbMt : ∀ j, j < M → noTailWindow Rmt (j * p) (w + 1) = padWin (Qm true) (j * p) w :=
    fun j hj => (padWin_eq_band_true hH hNH hHTop (hfit j hj)).symm
  have hbSf : ∀ j, j < M → noTailWindow Rsf (j * p) (w + 1) = padWin (Qs false) (j * p) w :=
    fun j hj => (padWin_eq_band_false hF hNF hFTop (hfit j hj)).symm
  have hbSt : ∀ j, j < M → noTailWindow Rst (j * p) (w + 1) = padWin (Qs true) (j * p) w :=
    fun j hj => (padWin_eq_band_true hF hNF hFTop (hfit j hj)).symm
  obtain ⟨-, -, hSrc⟩ := hinc
  have dmf : ∀ i k : Fin (w + 1), i.val + (w - cf.val) < k.val →
      (padWin (Qm false) (1 * p) w - padWin (Qm false) (0 * p) w) i k = 0 := by
    intro i k h
    rw [Matrix.sub_apply, hstat 1 (by omega) i k h, sub_self]
  have dsf : ∀ i k : Fin (w + 1), i.val + (w - cf.val) < k.val →
      (padWin (Qs false) (1 * p) w - padWin (Qs false) (0 * p) w) i k = 0 := by
    intro i k h
    have := hSrc false 0 1 (by omega) i k h
    simpa using this
  have dst : ∀ i k : Fin (w + 1), i.val + (w - cf.val) < k.val →
      (padWin (Qs true) (1 * p) w - padWin (Qs true) (0 * p) w) i k = 0 := by
    intro i k h
    have := hSrc true 0 1 (by omega) i k h
    simpa using this
  have dmt : ∀ i k : Fin (w + 1), i.val + (w - cf.val) < k.val →
      (padWin (Qm true) (1 * p) w - padWin (Qm true) (0 * p) w) i k = 0 := by
    intro i k h
    have h1 := congrFun (congrFun (hNode 1) i) k
    have h0 := congrFun (congrFun (hNode 0) i) k
    have e1 := dmf i k h
    have e2 := dsf i k h
    have e3 := dst i k h
    simp only [Matrix.add_apply, Matrix.sub_apply] at h1 h0 e1 e2 e3 ⊢
    linear_combination h1 - h0 - e1 + e2 + e3
  have hz0 : ∀ R : NoTailRead N, noTailWindow R 0 (w + 1) = noTailWindow R (0 * p) (w + 1) :=
    fun R => by rw [Nat.zero_mul]
  have hcutR : ∀ (R : NoTailRead N) (Wb Wa : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField),
      noTailWindow R (1 * p) (w + 1) = Wb → noTailWindow R 0 (w + 1) = Wa →
      (∀ i k : Fin (w + 1), i.val + (w - cf.val) < k.val → (Wb - Wa) i k = 0) →
      BalancedPrivateUpperCut (CornerGluing.span U)
        (noTailWindow R (1 * p) (w + 1) - noTailWindow R 0 (w + 1)) := by
    intro R Wb Wa h1 h2 h i k hik
    rw [h1, h2]
    exact h i k (by rw [hspanU'] at hik; exact hik)
  have cH' := cutsOf H cH
  have cHr' := cutsOf (rotate H) cHr
  have cF' := cutsOf F₀ cF
  have cFr' := cutsOf (rotate F₀) cFr
  obtain ⟨zmf, hzmf, hrmf⟩ := first_row_corner_residue cU Rmf hH hfit1 (by omega)
    cH'.1 cH'.2.1 cH'.2.2
    (hcutR Rmf _ _ (hbMf 1 (by omega)) ((hz0 Rmf).trans (hbMf 0 (by omega))) dmf) j₀ hj₀
  obtain ⟨zmt, hzmt, hrmt⟩ := first_row_corner_residue cU Rmt (isConnectedSkew_rotate hH)
    hfit1 (by omega) cHr'.1 cHr'.2.1 cHr'.2.2
    (hcutR Rmt _ _ (hbMt 1 (by omega)) ((hz0 Rmt).trans (hbMt 0 (by omega))) dmt) j₀ hj₀
  obtain ⟨zsf, hzsf, hrsf⟩ := first_row_corner_residue cU Rsf hF hfit1 (by omega)
    cF'.1 cF'.2.1 cF'.2.2
    (hcutR Rsf _ _ (hbSf 1 (by omega)) ((hz0 Rsf).trans (hbSf 0 (by omega))) dsf) j₀ hj₀
  obtain ⟨zst, hzst, hrst⟩ := first_row_corner_residue cU Rst (isConnectedSkew_rotate hF)
    hfit1 (by omega) cFr'.1 cFr'.2.1 cFr'.2.2
    (hcutR Rst _ _ (hbSt 1 (by omega)) ((hz0 Rst).trans (hbSt 0 (by omega))) dst) j₀ hj₀
  have hinj := private_physical_local_injective cU
  have hnode1 := congrFun (congrFun (hNode 1) 0) j₀
  simp only [Matrix.add_apply] at hnode1
  have key : noTailWindow Rmf (1 * p) (w + 1) 0 j₀ + noTailWindow Rmt (1 * p) (w + 1) 0 j₀ =
      noTailWindow Rsf (1 * p) (w + 1) 0 j₀ + noTailWindow Rst (1 * p) (w + 1) 0 j₀ := by
    rw [hbMf 1 (by omega), hbMt 1 (by omega), hbSf 1 (by omega), hbSt 1 (by omega)]
    exact hnode1
  have hsum : zmf + zmt = zsf + zst := by
    apply hinj
    calc privatePhysicalLocal cU (zmf + zmt) =
          privatePhysicalLocal cU (selectedBirthMonic cU) *
            (noTailWindow Rmf (1 * p) (w + 1) 0 j₀ + noTailWindow Rmt (1 * p) (w + 1) 0 j₀) := by
          rw [map_add, hzmf, hzmt, mul_add]
      _ = privatePhysicalLocal cU (selectedBirthMonic cU) *
            (noTailWindow Rsf (1 * p) (w + 1) 0 j₀ + noTailWindow Rst (1 * p) (w + 1) 0 j₀) := by
          rw [key]
      _ = privatePhysicalLocal cU (zsf + zst) := by
          rw [map_add, hzsf, hzst, mul_add]
  have hres := congrArg cU.regularResidue hsum
  rw [map_add, map_add, hrmf, hrmt] at hres
  -- the source first-row entries
  have hrow : ∀ (σ : Bool) (v : Fin (w + 1) → CohField),
      padWin (Qs σ) (1 * p) w - padWin (Qs σ) (0 * p) w =
        Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) v →
      (∀ b, padWin (Qs σ) (0 * p) w 0 b = 0) →
      ∀ b, padWin (Qs σ) (1 * p) w 0 b = v b := by
    intro σ v hv h0 b
    have h1 := congrFun (congrFun hv 0) b
    rw [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul (v b)] at h1
    rw [h0 b, sub_zero] at h1
    exact h1
  have hsf0 : noTailWindow Rsf (1 * p) (w + 1) 0 j₀ = r j₀ := by
    rw [hbSf 1 (by omega)]; exact hrow false r hrS hr0 j₀
  have hst0 : noTailWindow Rst (1 * p) (w + 1) 0 j₀ = y j₀ := by
    rw [hbSt 1 (by omega)]; exact hrow true y hyS hy0 j₀
  have hrj : r j₀ = 0 := hrd j₀ rfl
  have hzsf0 : zsf = 0 := by
    apply hinj
    rw [hzsf, hsf0, hrj, mul_zero, map_zero]
  -- the cap corner
  have hst1 : noTailWindow Rst (1 * p) (w + 1) 0 j₀ =
      noTailWindow Rsf 0 (w + 1) cf (Fin.last w) := by
    rw [hbSt 1 (by omega), hz0 Rsf, hbSf 0 (by omega)]
    exact hcorner j₀ cf rfl rfl
  have hcapmap := ordinary_one_tail_actual_cap_window_map Rsf hN hwp hM cF
    (OneTailActualCap.ofCut F₀ w hcutF)
  have hXc : ∀ a : Fin (w + 1), a.val < cf.val →
      noTailWindow Rsf 0 (w + 1) a (Fin.last w) = 0 := by
    intro a ha
    have h1 := congrFun (congrFun hcapmap a) (Fin.last w)
    rw [hz0 Rsf]
    refine Eq.trans h1.symm ?_
    exact (congrArg positiveRawEmbedding ((hcf.column hw).1 a ha)).trans (map_zero _)
  have h0cut : HasPhysicalSquareCutBefore Rsf.diagram 0 := fun i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨hg, hwin⟩ := ordinary_private_raw_window Rsf hfit0' h0cut cF'.1
  have hcorner_raw : noTailWindow Rsf 0 (w + 1) cf (Fin.last w) =
      ordinaryPrivateRaw Rsf ⟨cf.val, hcN⟩ ⟨w, hwN⟩ := by
    have h1 := normalizedInverse_toeplitzGaugeUnit_last_inv hg
      ((ordinaryPrivateRaw Rsf).submatrix (strideWindow hfit0') (strideWindow hfit0')) cf
      (fun b hb => by rw [← hwin]; exact hXc b hb)
    rw [hwin, h1]
    simp only [Matrix.submatrix_apply]
    have e1 : strideWindow hfit0' cf = ⟨cf.val, hcN⟩ := Fin.ext (by simp [strideWindow])
    have e2 : strideWindow hfit0' (Fin.last w) = ⟨w, hwN⟩ := Fin.ext (by simp [strideWindow])
    rw [e1, e2]
  obtain ⟨zc, hzc, hrc⟩ := ordinary_private_raw_span_residue cU Rsf hF ⟨cf.val, hcN⟩ ⟨w, hwN⟩
    hcf0 (by change w = cf.val + CornerGluing.span U; rw [hspanU']; omega)
  have hπ : CornerGluing.cellSchur U hU.1 = cellSchur U :=
    (SkewRibbonPeriod.cellSchur_eq_corner hU).symm
  have hzst_eq : zst = zc := by
    apply hinj
    rw [hzst, hzc, hst1, hcorner_raw]
  rw [ite_eq_left (by rw [hπ]; exact hprime)] at hrc
  have hzst_res : cU.regularResidue zst = -1 := by rw [hzst_eq]; exact hrc
  rw [hzsf0, map_zero, hzst_res] at hres
  have hπ' : CornerGluing.cellSchur U hU.1 = cellSchur U := hπ
  have e3 : (((placedBit Rmf (strideWindow hfit1 0) (strideWindow hfit1 j₀)
      (CornerGluing.cellSchur U hU.1) + placedBit Rmt (strideWindow hfit1 0)
      (strideWindow hfit1 j₀) (CornerGluing.cellSchur U hU.1) : ℤ)) : OtherField cU.top) = 1 := by
    push_cast
    linear_combination -hres
  refine ⟨by rw [← hπ']; exact_mod_cast e3, fun j₀' hj₀' => ?_⟩
  have hjj : j₀' = j₀ := Fin.ext hj₀'
  subst hjj
  rw [hπ] at hrmf hrmt
  refine ⟨zmf, zmt, zsf, zst, hzmf, hzmt, ?_, ?_, hrmf, hrmt, ?_, ?_⟩
  · rw [hzsf, hsf0]
  · rw [hzst, hst0]
  · rw [hzsf0, map_zero, hzst_res]; ring
  · rw [hzsf0, map_zero, zero_mul]

set_option maxHeartbeats 1600000 in
/-- `mixed_cap_bit_sum` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_cap_bit_sum_t0a {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (_ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr))
    (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1) (hwN : χ.ω.width < N + 1)
    (hspanU : span U = χ.ω.width - cf.val)
    (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) :
    placedBit (oneTailOriginalRead H hH hNH false) ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩
        (CornerGluing.cellSchur U hU.1) +
      placedBit (oneTailOriginalRead H hH hNH true) ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩
        (CornerGluing.cellSchur U hU.1) = 1 := by
  classical
  revert hcut hcutr cf hcf hunit hcN hwN hspanU hprime
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hcut hcutr cf hcf hunit hcN hwN hspanU hprime
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hcf1 := cf.isLt
  have hcf0 := hcf.pos
  have hcw : cf.val < w := hcf.lt
  have hcutF : HasPhysicalSquareCutBefore F₀ (w + 1) := hcut
  have hcutFr : HasPhysicalSquareCutBefore (rotate F₀) (w + 1) := hcutr
  have hcutH : HasPhysicalSquareCutBefore H (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hcutHr : HasPhysicalSquareCutBefore (rotate H) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hω : χ.ω.IsLegalNonempty := ⟨hωL, hW⟩
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]; exact_mod_cast hχ.1.two_le_period
  have hfit : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hfit0' : 0 + (w + 1) ≤ N + 1 := by omega
  have hSchur : (cellProfile F₀).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  let Rmf := oneTailOriginalRead H hH hNH false
  let Rmt := oneTailOriginalRead H hH hNH true
  let Rsf := oneTailOriginalRead F₀ hF hNF false
  let Rst := oneTailOriginalRead F₀ hF hNF true
  let Qm := padSource (cellProfile H).2 hHTop
  let Qs := padSource (cellProfile F₀).2 hFTop
  have hNode : padWin (Qm false) (0 * p) w + padWin (Qm true) (0 * p) w =
      padWin (Qs false) (0 * p) w + padWin (Qs true) (0 * p) w :=
    padWin_add_eq (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hbMf : noTailWindow Rmf (0 * p) (w + 1) = padWin (Qm false) (0 * p) w :=
    (padWin_eq_band_false hH hNH hHTop (hfit 0 (by omega))).symm
  have hbMt : noTailWindow Rmt (0 * p) (w + 1) = padWin (Qm true) (0 * p) w :=
    (padWin_eq_band_true hH hNH hHTop (hfit 0 (by omega))).symm
  have hbSf : noTailWindow Rsf (0 * p) (w + 1) = padWin (Qs false) (0 * p) w :=
    (padWin_eq_band_false hF hNF hFTop (hfit 0 (by omega))).symm
  have hbSt : noTailWindow Rst (0 * p) (w + 1) = padWin (Qs true) (0 * p) w :=
    (padWin_eq_band_true hF hNF hFTop (hfit 0 (by omega))).symm
  have hz0 : ∀ R : NoTailRead N, noTailWindow R 0 (w + 1) = noTailWindow R (0 * p) (w + 1) :=
    fun R => by rw [Nat.zero_mul]
  -- the mate caps' last columns vanish below the start of the forward cap
  have hPair := ordinary_one_tail_original_true_cap_pair hF hH hs hNF hNH hN hwp hM cF cFr cH cHr
    (OneTailActualCap.ofCut F₀ w hcutF) (OneTailActualCap.ofCut (rotate F₀) w hcutFr)
    (OneTailActualCap.ofCut H w hcutH) (OneTailActualCap.ofCut (rotate H) w hcutHr)
  have hvan := BlockCorner.pair_support_below_of_vanish hw _ _ _ _ hPair hcf
    (fun a ha => (BlockCorner.unit_end_column _ hw hunit) a (by omega))
  -- the corner entry of a window is the raw corner entry
  have cornerRaw : ∀ (R : NoTailRead N) (cap : OneTailActualCap R.diagram w),
      HasPhysicalSquareCutBefore R.diagram (0 + (w + 1)) →
      (∀ a : Fin (w + 1), a.val < cf.val →
        liveCapNormalized cap.physicalBoard.inverse cap.no_zero a (Fin.last w) = 0) →
      (hcm : (liveCapNormalized cap.physicalBoard.inverse cap.no_zero).map inc =
        oneTailBand R p w 0) →
      noTailWindow R 0 (w + 1) cf (Fin.last w) = ordinaryPrivateRaw R ⟨cf.val, hcN⟩ ⟨w, hwN⟩ := by
    intro R cap hcut hvanR hcm
    have hXc : ∀ a : Fin (w + 1), a.val < cf.val →
        noTailWindow R 0 (w + 1) a (Fin.last w) = 0 := by
      intro a ha
      have h1 := congrFun (congrFun hcm a) (Fin.last w)
      rw [hz0 R]
      refine Eq.trans h1.symm ?_
      exact (congrArg positiveRawEmbedding (hvanR a ha)).trans (map_zero _)
    have h0cut : HasPhysicalSquareCutBefore R.diagram 0 := fun i =>
      ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
    obtain ⟨hg, hwin⟩ := ordinary_private_raw_window R hfit0' h0cut hcut
    have h1 := normalizedInverse_toeplitzGaugeUnit_last_inv hg
      ((ordinaryPrivateRaw R).submatrix (strideWindow hfit0') (strideWindow hfit0')) cf
      (fun b hb => by rw [← hwin]; exact hXc b hb)
    rw [hwin, h1]
    simp only [Matrix.submatrix_apply]
    congr 1 <;> exact Fin.ext (by simp [strideWindow])
  have hmf := cornerRaw Rmf (OneTailActualCap.ofCut H w hcutH)
    (by simpa [Rmf, oneTailOriginalRead] using hcutH)
    (fun a ha => (hvan a ha).1)
    (ordinary_one_tail_actual_cap_window_map Rmf hN hwp hM cH (OneTailActualCap.ofCut H w hcutH))
  have hmt := cornerRaw Rmt (OneTailActualCap.ofCut (rotate H) w hcutHr)
    (by simpa [Rmt, oneTailOriginalRead] using hcutHr)
    (fun a ha => (hvan a ha).2)
    (ordinary_one_tail_actual_cap_window_map Rmt hN hwp hM cHr
      (OneTailActualCap.ofCut (rotate H) w hcutHr))
  have hsf := cornerRaw Rsf (OneTailActualCap.ofCut F₀ w hcutF)
    (by simpa [Rsf, oneTailOriginalRead] using hcutF)
    (fun a ha => ((hcf).column hw).1 a ha)
    (ordinary_one_tail_actual_cap_window_map Rsf hN hwp hM cF (OneTailActualCap.ofCut F₀ w hcutF))
  have hst : noTailWindow Rst 0 (w + 1) cf (Fin.last w) = 0 := by
    have hcm := ordinary_one_tail_actual_cap_window_map Rst hN hwp hM cFr
      (OneTailActualCap.ofCut (rotate F₀) w hcutFr)
    have h1 := congrFun (congrFun hcm cf) (Fin.last w)
    rw [hz0 Rst]
    refine Eq.trans h1.symm ?_
    exact (congrArg positiveRawEmbedding ((BlockCorner.unit_end_column _ hw hunit) cf (by omega))).trans (map_zero _)
  -- the pair identity at the corner
  have hnode := congrFun (congrFun hNode cf) (Fin.last w)
  simp only [Matrix.add_apply] at hnode
  have key : noTailWindow Rmf 0 (w + 1) cf (Fin.last w) +
      noTailWindow Rmt 0 (w + 1) cf (Fin.last w) =
      noTailWindow Rsf 0 (w + 1) cf (Fin.last w) := by
    rw [hz0 Rmf, hz0 Rmt, hz0 Rsf, hbMf, hbMt, hbSf, hnode, ← hbSt, ← hz0 Rst, hst, add_zero]
  -- the local elements of the raw corner entries
  let cU : SelectedCoordinate U hU := (exists_selectedCoordinate hU).some
  have hspanU' : CornerGluing.span U = w - cf.val := hspanU
  have hc0 : 0 < cf.val := hcf0
  have hinj := private_physical_local_injective cU
  obtain ⟨zc, hzc, hrc⟩ := ordinary_private_raw_span_residue cU Rsf hF ⟨cf.val, hcN⟩ ⟨w, hwN⟩
    hc0 (by change w = cf.val + CornerGluing.span U; rw [hspanU']; omega)
  have hπ : CornerGluing.cellSchur U hU.1 = cellSchur U :=
    (SkewRibbonPeriod.cellSchur_eq_corner hU).symm
  rw [ite_eq_left (by rw [hπ]; exact hprime)] at hrc
  obtain ⟨zcf, hzcf, hrcf⟩ := ordinary_private_raw_span_residue cU Rmf hH ⟨cf.val, hcN⟩ ⟨w, hwN⟩
    hc0 (by change w = cf.val + CornerGluing.span U; rw [hspanU']; omega)
  obtain ⟨zct, hzct, hrct⟩ := ordinary_private_raw_span_residue cU Rmt (isConnectedSkew_rotate hH)
    ⟨cf.val, hcN⟩ ⟨w, hwN⟩ hc0
    (by change w = cf.val + CornerGluing.span U; rw [hspanU']; omega)
  have hsum : zcf + zct = zc := by
    apply hinj
    rw [map_add, hzcf, hzct, hzc, ← hsf, ← key, ← hmf, ← hmt, mul_add]
  have hres := congrArg cU.regularResidue hsum
  rw [map_add, hrcf, hrct, hrc] at hres
  unfold placedBit
  have hq : ∀ (P : Prop) [Decidable P],
      ((if P then -1 else 0 : OtherField cU.top)) =
        -(((if P then 1 else 0 : ℤ)) : OtherField cU.top) := by
    intro P _
    split_ifs <;> simp
  rw [hq, hq] at hres
  have hcast : ((((if OrdinaryPlacedPrivatePrime Rmf ⟨cf.val, hcN⟩ ⟨w, hwN⟩
        (CornerGluing.cellSchur U hU.1) then 1 else 0 : ℤ) +
      (if OrdinaryPlacedPrivatePrime Rmt ⟨cf.val, hcN⟩ ⟨w, hwN⟩
        (CornerGluing.cellSchur U hU.1) then 1 else 0 : ℤ) : ℤ)) : OtherField cU.top) =
      ((1 : ℤ) : OtherField cU.top) := by
    rw [Int.cast_add, Int.cast_one]
    linear_combination -hres
  exact_mod_cast hcast

set_option maxHeartbeats 3200000 in
/-- `mixed_owner_package_forward` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_owner_package_forward_t0a {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)) :
    ∃ (U : Diagram) (_hU : IsConnectedSkew U) (hcN : cf.val < N + 1) (hwN : χ.ω.width < N + 1)
      (_hspanU : span U = χ.ω.width - cf.val)
      (_hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)),
      ∃ σ : Bool,
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) 0 χ.ω.width = 1 ∧
        (∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
              (cellSchur U) (j + 1) i.val ≤
            occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
              (cellSchur U) j i.val) ∧
        (∀ i : Fin (χ.ω.width + 1),
          (occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
              (cellSchur U) 1 i.val -
            occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
              (cellSchur U) 0 i.val) +
          (occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
              (cellSchur U) 1 i.val -
            occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
              (cellSchur U) 0 i.val) =
          if i.val = χ.ω.width - cf.val then 1 else 0) ∧
        (∀ j ≤ span χ.D,
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
            (cellSchur U) j (χ.ω.width - cf.val) = 0) := by
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  classical
  have hcf1 := cf.isLt
  have hcf0 := hcf.pos
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime⟩ := BlockCorner.source_terminal_prime hF hNF hcut hcf
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hspec⟩ := mixed_owner_spec_t0a hχ hW hc hI hph ht hF hNF
    hFTop hH hs hNH hHTop hAE hcut hcutr hcf hunit U hU hcN hwN hspanU hprime
  have hsum := mixed_cap_bit_sum_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hcut hcutr hcf hunit U hU hcN hwN hspanU hprime
  obtain ⟨-, hYint, -⟩ := mixed_c_source_window_increments_of_caps_t0a hχ hW hc hI hph ht hF hNF hFTop
    hGr hAE hcut hcutr hcf hunit
  obtain ⟨hXint, -, -⟩ := mixed_c_source_window_increments_of_caps_t0a hχ hW hc hI hph ht hF hNF hFTop
    hGr hAE hcut hcutr hcf hunit
  have hstat := mixed_mate_stationary_above_offset_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hunit
  have hmax : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - cf.val := by omega
  try rw [hmax] at hstat
  have hor := mixed_occupancy_oriented hχ hW hI hF hNF hFTop hH hs hNH hHTop (χ.ω.width - cf.val)
    (by omega) (by omega) (fun j hj a b hab => hstat j hj a b hab) hXint hYint r y hrS hyS hr0 hy0
    hrs hys U hU hspec (fun h1 h2 => by
      have e : (⟨χ.ω.width - (χ.ω.width - cf.val), h1⟩ : Fin (N + 1)) = ⟨cf.val, hcN⟩ :=
        Fin.ext (by simp only; omega)
      rw [e]; exact hsum)
  obtain ⟨σ, h1, -, hmin, -, hcor0⟩ := hor
  have hfp := mixed_first_edge_pair hχ hW hI hF hNF hFTop hH hs hNH hHTop (χ.ω.width - cf.val)
    (by omega) (by omega) (fun j hj a b hab => hstat j hj a b hab) r y hrS hyS hr0 hy0 hrs hys U hU
    hspec
  refine ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, ?_, hcor0⟩
  intro i
  have h := hfp i
  rw [← occBit_first_edge, ← occBit_first_edge] at h
  cases σ
  · simpa using h
  · simp only [Bool.not_true]
    linarith

end SkewRestorationBash
