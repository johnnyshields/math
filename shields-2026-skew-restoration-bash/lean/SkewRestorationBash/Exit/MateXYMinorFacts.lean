/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MateLiveWindowHcre
import SkewRestorationBash.Exit.BoardCrossCut
import SkewRestorationBash.Exit.AsymReflect

/-!
# The `(x, y)`-minor of the live board of a mark: well-definedness, `e₀`-line, corner

For the live board of a connected beta board `U` (live flags `Xpos U`, `Ypos U`) at the cap row
slot `a` and a column slot of position `y`, with a cut `y ≤ k < a`, `heightU U k = 1`, `a < w`:
the deleted entry is nonzero, the minor minus the live band is `e₀` times a row, and the minor's
inverse has zero corner at the pole.  The statement is stated for an arbitrary connected `U` and
applies to a mark and to its half-turn alike.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowSet colSet)

theorem betaX_betaRealize_eq_Xpos {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) :
    SkewRibbonPeriod.betaX (betaRealize U hU) = Xpos U := by
  ext k
  rw [betaRealize_mem_betaX]
  unfold Xpos
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem betaY_betaRealize_eq_Ypos {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) :
    SkewRibbonPeriod.betaY (betaRealize U hU) = Ypos U := by
  ext k
  rw [betaRealize_mem_betaY]
  unfold Ypos
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

/-- The live flags are the positions of the beta board. -/
theorem live_positions_eq_Xpos_Ypos {D : Diagram} {m n w t₁ : ℕ} (hD : IsConnectedSkew D)
    {U : BetaDiagram (m + 1)} (hU : U.Connected) (hUs : SkewCoframeRigidity.Coframe.span U = w)
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h1 : 1 ≤ t₁)
    (ht₁ : t₁ + (w + 1) ≤ n + 1) {s : Type} [Fintype s] [DecidableEq s] (r c : s ↪ Fin (w + 1))
    (hR : ∀ x, x ∈ Set.range r ↔ strideWindow ht₁ x ∈
      Set.range (wholeProperRows (cellProfile D).2 hN))
    (hC : ∀ x, x ∈ Set.range c ↔ strideWindow ht₁ x ∈
      Set.range (wholeProperCols (cellProfile D).2 hN))
    (hwords : ∀ k : ℕ, k ≤ w → Xw D ((t₁ + k : ℕ) : ℤ) = Xw (betaRealize U hU) (k : ℤ) ∧
      Yw D ((t₁ + k : ℕ) : ℤ) = Yw (betaRealize U hU) (k : ℤ)) :
    (Finset.univ.image fun i => ((r i).val : ℤ)) = Xpos U ∧
      (Finset.univ.image fun i => ((c i).val : ℤ)) = Ypos U := by
  have hspan : span (betaRealize U hU) = w := by rw [betaRealize_span, hUs]
  obtain ⟨hX, hY⟩ := live_flag_positions_eq hD (betaRealize_connected U hU) hN h1 ht₁ r c hR hC
    hwords hspan
  rw [Xpos_profile_eq, betaX_betaRealize_eq_Xpos] at hX
  rw [Ypos_profile_eq, betaY_betaRealize_eq_Ypos] at hY
  exact ⟨hX, hY⟩

/-- **The `(a, y)`-minor of the live board of a mark.** -/
theorem mate_xy_minor_facts {H : Diagram} {N p w j a m : ℕ} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) {U : BetaDiagram (m + 1)} (hU : U.Connected)
    (hUs : SkewCoframeRigidity.Coframe.span U = w)
    (hj : 0 < j) (hp : 0 < p) (hfit : j * p + (w + 1) ≤ N + 1)
    (hl : HasPhysicalSquareCutBefore H (j * p))
    (hr : HasPhysicalSquareCutBefore H (j * p + (w + 1)))
    (hcap : HasPhysicalSquareCutBefore H (w + 1))
    (hwords : ∀ k : ℕ, k ≤ w →
      Xw H ((j * p + k : ℕ) : ℤ) = Xw (betaRealize U hU) (k : ℤ) ∧
      Yw H ((j * p + k : ℕ) : ℤ) = Yw (betaRealize U hU) (k : ℤ))
    (A : OneTailActualCap H w)
    (hArows : A.rows.map Fin.valEmbedding = (insert w (rowSet U)).erase a)
    (hAcols : A.cols.map Fin.valEmbedding = colSet U)
    (ha : a ∈ insert w (rowSet U)) (ha0 : 1 ≤ a) (haw : a ≤ w)
    (hw0 : 0 + (w + 1) ≤ N + 1)
    (y k : ℕ) (hy : (y : ℤ) ∈ Ypos U) (hyk : y ≤ k) (hka : k < a) (haw' : a < w)
    (hk : heightU U k = 1) :
    let hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
      (span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
    ∃ (hg : wholeCreationCoefficients (cellProfile H).2 hTop 0 = 1)
      (S : Finset (Fin (cellProfile H).1))
      (r c : ↥S ↪ Fin (w + 1)) (V : Matrix ↥S ↥S CohField) (t bot₀ bot : ↥S),
      (r t).val = a ∧ (c bot₀).val = 0 ∧ (c bot).val = y ∧ V bot₀ t ≠ 0 ∧ V bot t ≠ 0 ∧
      (physicalRawMatrix (w + 1)).submatrix r c * V = 1 ∧
      V * (physicalRawMatrix (w + 1)).submatrix r c = 1 ∧
      (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hfit) (strideWindow hfit) =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) ∧
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg)
          (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) -
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
        ((V bot₀ t / V bot t) • Matrix.vecMul (fun b => ∑ i, if r i = b then V bot i else 0)
          (Shields.toeplitzLower (fun n => wholeCreationCoefficients (cellProfile H).2 hTop n)
            (w + 1))) ∧
      (∀ (top : {i // i ≠ t}) (bt : {i // i ≠ bot}),
        (rowsWithout r t) top = Fin.last w → (colsWithout c bot) bt = 0 →
          minorInverse V t bot bt top = 0) := by
  intro hTop
  obtain ⟨hg, S, r, c, V, t, bot₀, htv, hbv, hne₀, iAB, iBA, hQ, -, -, hcre, hR, hC⟩ :=
    mate_live_window_hcre_flags hH hNH hU hUs hj hp hfit hl hr hcap hwords A hArows hAcols ha ha0
      haw hw0
  have h1 : 1 ≤ j * p := Nat.mul_pos hj hp
  obtain ⟨hXe, hYe⟩ := live_positions_eq_Xpos_Ypos hH hU hUs hTop h1 hfit r c hR hC hwords
  have hyc : (y : ℤ) ∈ Finset.univ.image fun i => (((c i).val : ℕ) : ℤ) := by
    rw [hYe]; exact hy
  obtain ⟨bot, -, hbot⟩ := Finset.mem_image.mp hyc
  have hbotv : (c bot).val = y := by exact_mod_cast hbot
  -- the height of the minor
  have hw : (w : ℤ) = U.row 0 - U.col (Fin.last m) := by
    have hnn : 0 ≤ U.row 0 - U.col (Fin.last m) := by
      have := U.row_nonempty 0
      have := SkewCoframeRigidity.Coframe.col_last_le U 0
      omega
    rw [← hUs]
    change ((U.row 0 - U.col (Fin.last m)).toNat : ℤ) = _
    exact Int.toNat_of_nonneg hnn
  have haX : (a : ℤ) ∈ Xpos U := (Xpos_mem_iff U a).mpr (by rw [hUs]; exact ha)
  obtain ⟨-, hnn⟩ := e11_zero_board U hU hw haX hy haw' hyk hka hk
  have hheight : ∀ l : ℤ, 0 ≤ SkewRibbonPeriod.height
      ((Finset.univ.image fun i => ((r i).val : ℤ)).erase ((r t).val : ℤ))
      ((Finset.univ.image fun i => ((c i).val : ℤ)).erase ((c bot).val : ℤ)) l := by
    intro l
    rw [hXe, hYe, htv, hbotv]
    exact hnn l
  have hne : V bot t ≠ 0 := live_minor_corner_ne_zero_of_prefix r c V iAB t bot hheight
  have hzero : SkewRibbonPeriod.height
      ((Finset.univ.image fun i => ((r i).val : ℤ)).erase ((r t).val : ℤ))
      ((Finset.univ.image fun i => ((c i).val : ℤ)).erase ((c bot).val : ℤ)) (k : ℤ) = 0 := by
    rw [hXe, hYe, htv, hbotv]
    exact (e11_zero_board U hU hw haX hy haw' hyk hka hk).1
  exact ⟨hg, S, r, c, V, t, bot₀, bot, htv, hbv, hbotv, hne₀, hne, iAB, iBA, hQ,
    xy_minor_minus_live_e0 _ hg r c V t bot₀ bot hne₀ hne hcre,
    minor_corner_zero_of_cut r c V iAB iBA t bot hne k (by omega) hzero⟩

theorem mate_xy_minor_facts_turned {H : Diagram} {N p w j a m : ℕ} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) {U : BetaDiagram (m + 1)} (hU : U.rotation.Connected)
    (hUs : SkewCoframeRigidity.Coframe.span U.rotation = w)
    (hj : 0 < j) (hp : 0 < p) (hfit : j * p + (w + 1) ≤ N + 1)
    (hl : HasPhysicalSquareCutBefore H (j * p))
    (hr : HasPhysicalSquareCutBefore H (j * p + (w + 1)))
    (hcap : HasPhysicalSquareCutBefore H (w + 1))
    (hwords : ∀ k : ℕ, k ≤ w →
      Xw H ((j * p + k : ℕ) : ℤ) = Xw (betaRealize U.rotation hU) (k : ℤ) ∧
      Yw H ((j * p + k : ℕ) : ℤ) = Yw (betaRealize U.rotation hU) (k : ℤ))
    (A : OneTailActualCap H w)
    (hArows : A.rows.map Fin.valEmbedding = (insert w (rowSet U.rotation)).erase a)
    (hAcols : A.cols.map Fin.valEmbedding = colSet U.rotation)
    (ha : a ∈ insert w (rowSet U.rotation)) (ha0 : 1 ≤ a) (haw : a ≤ w)
    (hw0 : 0 + (w + 1) ≤ N + 1)
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last m)) (x y k : ℕ) (hx : (x : ℤ) ∈ Xpos U) (hxw : x ≤ w) (hab : a = w - y) (hy1 : 1 ≤ y)
    (hyk : y ≤ k) (hkx : k < x) (hk : heightU U k = 1) :
    let hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
      (span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
    ∃ (hg : wholeCreationCoefficients (cellProfile H).2 hTop 0 = 1)
      (S : Finset (Fin (cellProfile H).1))
      (r c : ↥S ↪ Fin (w + 1)) (V : Matrix ↥S ↥S CohField) (t bot₀ bot : ↥S),
      (r t).val = a ∧ (c bot₀).val = 0 ∧ (c bot).val = w - x ∧ V bot₀ t ≠ 0 ∧ V bot t ≠ 0 ∧
      (physicalRawMatrix (w + 1)).submatrix r c * V = 1 ∧
      V * (physicalRawMatrix (w + 1)).submatrix r c = 1 ∧
      (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hfit) (strideWindow hfit) =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) ∧
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg)
          (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) -
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
        ((V bot₀ t / V bot t) • Matrix.vecMul (fun b => ∑ i, if r i = b then V bot i else 0)
          (Shields.toeplitzLower (fun n => wholeCreationCoefficients (cellProfile H).2 hTop n)
            (w + 1))) ∧
      (∀ (top : {i // i ≠ t}) (bt : {i // i ≠ bot}),
        (rowsWithout r t) top = Fin.last w → (colsWithout c bot) bt = 0 →
          minorInverse V t bot bt top = 0) := by
  intro hTop
  have hxe : ((w - x : ℕ) : ℤ) ∈ Ypos U.rotation := by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨i.rev, Finset.mem_univ _, ?_⟩
    simp only [SkewCofactorIndependence.BetaDiagram.rotation_col, Fin.rev_last, Fin.rev_rev]
    have e : U.largestLabel = U.row 0 - U.col (Fin.last m) := rfl
    have : ((w - x : ℕ) : ℤ) = (w : ℤ) - x := by omega
    rw [this]
    omega
  have hrot : heightU U.rotation (w - 1 - k) = 1 := by
    rw [heightU_rotation U hw (by omega)]
    have : w - 1 - (w - 1 - k) = k := by omega
    rw [this]; exact hk
  exact mate_xy_minor_facts hH hNH hU hUs hj hp hfit hl hr hcap hwords A hArows hAcols ha ha0 haw
    hw0 (w - x) (w - 1 - k) hxe (by omega) (by omega) (by omega) hrot

theorem top_row_height_nonneg {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) {w t' : ℕ}
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last m)) (ht' : (t' : ℤ) ∈ Ypos U) :
    ∀ l : ℤ, 0 ≤ SkewRibbonPeriod.height ((Xpos U).erase (w : ℤ)) ((Ypos U).erase (t' : ℤ)) l := by
  have hs' : (w : ℤ) ∈ Xpos U := by rw [hw]; exact top_mem_Xpos U
  have ht'le := mem_Ypos_le U ht'
  intro l
  rw [height_erase_erase _ _ hs' ht']
  by_cases hl0 : l < 0
  · rw [height_neg U hl0, if_neg (by omega), if_neg (by omega)]
    norm_num
  · by_cases hlw : (w : ℤ) ≤ l
    · rw [height_big U (by omega), if_pos (by omega), if_pos (by omega)]
      norm_num
    · have hlt : l.toNat < w := by omega
      have hl' : ((l.toNat : ℕ) : ℤ) = l := Int.toNat_of_nonneg (by omega)
      have h := heightU_pos hU (k := l.toNat) (by omega)
      rw [← hl', ← heightU_eq U l.toNat]
      split_ifs <;> omega

theorem mate_xy_minor_facts_top {H : Diagram} {N p w j a m : ℕ} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) {U : BetaDiagram (m + 1)} (hU : U.Connected)
    (hUs : SkewCoframeRigidity.Coframe.span U = w)
    (hj : 0 < j) (hp : 0 < p) (hfit : j * p + (w + 1) ≤ N + 1)
    (hl : HasPhysicalSquareCutBefore H (j * p))
    (hr : HasPhysicalSquareCutBefore H (j * p + (w + 1)))
    (hcap : HasPhysicalSquareCutBefore H (w + 1))
    (hwords : ∀ k : ℕ, k ≤ w →
      Xw H ((j * p + k : ℕ) : ℤ) = Xw (betaRealize U hU) (k : ℤ) ∧
      Yw H ((j * p + k : ℕ) : ℤ) = Yw (betaRealize U hU) (k : ℤ))
    (A : OneTailActualCap H w)
    (hArows : A.rows.map Fin.valEmbedding = (insert w (rowSet U)).erase a)
    (hAcols : A.cols.map Fin.valEmbedding = colSet U)
    (ha : a ∈ insert w (rowSet U)) (ha0 : 1 ≤ a) (haw : a = w)
    (hw0 : 0 + (w + 1) ≤ N + 1)
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last m)) (y : ℕ) (hy : (y : ℤ) ∈ Ypos U) :
    let hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
      (span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
    ∃ (hg : wholeCreationCoefficients (cellProfile H).2 hTop 0 = 1)
      (S : Finset (Fin (cellProfile H).1))
      (r c : ↥S ↪ Fin (w + 1)) (V : Matrix ↥S ↥S CohField) (t bot₀ bot : ↥S),
      (r t).val = a ∧ (c bot₀).val = 0 ∧ (c bot).val = y ∧ V bot₀ t ≠ 0 ∧ V bot t ≠ 0 ∧
      (physicalRawMatrix (w + 1)).submatrix r c * V = 1 ∧
      V * (physicalRawMatrix (w + 1)).submatrix r c = 1 ∧
      (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hfit) (strideWindow hfit) =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) ∧
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg)
          (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) -
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
        ((V bot₀ t / V bot t) • Matrix.vecMul (fun b => ∑ i, if r i = b then V bot i else 0)
          (Shields.toeplitzLower (fun n => wholeCreationCoefficients (cellProfile H).2 hTop n)
            (w + 1))) ∧
      (∀ (top : {i // i ≠ t}) (bt : {i // i ≠ bot}),
        (rowsWithout r t) top = Fin.last w → (colsWithout c bot) bt = 0 →
          minorInverse V t bot bt top = 0) := by
  intro hTop
  obtain ⟨hg, S, r, c, V, t, bot₀, htv, hbv, hne₀, iAB, iBA, hQ, -, -, hcre, hR, hC⟩ :=
    mate_live_window_hcre_flags hH hNH hU hUs hj hp hfit hl hr hcap hwords A hArows hAcols ha ha0
      (by omega) hw0
  have h1 : 1 ≤ j * p := Nat.mul_pos hj hp
  obtain ⟨hXe, hYe⟩ := live_positions_eq_Xpos_Ypos hH hU hUs hTop h1 hfit r c hR hC hwords
  have hyc : (y : ℤ) ∈ Finset.univ.image fun i => (((c i).val : ℕ) : ℤ) := by
    rw [hYe]; exact hy
  obtain ⟨bot, -, hbot⟩ := Finset.mem_image.mp hyc
  have hbotv : (c bot).val = y := by exact_mod_cast hbot
  have haX : (a : ℤ) ∈ Xpos U := by
    rw [haw, hw]; exact top_mem_Xpos U
  have hheight : ∀ l : ℤ, 0 ≤ SkewRibbonPeriod.height
      ((Finset.univ.image fun i => ((r i).val : ℤ)).erase ((r t).val : ℤ))
      ((Finset.univ.image fun i => ((c i).val : ℤ)).erase ((c bot).val : ℤ)) l := by
    intro l
    rw [hXe, hYe, htv, hbotv, haw]
    exact top_row_height_nonneg U hU hw hy l
  have hne : V bot t ≠ 0 := live_minor_corner_ne_zero_of_prefix r c V iAB t bot hheight
  refine ⟨hg, S, r, c, V, t, bot₀, bot, htv, hbv, hbotv, hne₀, hne, iAB, iBA, hQ,
    xy_minor_minus_live_e0 _ hg r c V t bot₀ bot hne₀ hne hcre, ?_⟩
  intro top bt htop _
  exfalso
  have hlast : r t = Fin.last w := Fin.ext (by rw [htv, haw]; rfl)
  exact top.2 (r.injective ((show r top.1 = Fin.last w from htop).trans hlast.symm))

theorem mate_xy_minor_facts_col0 {H : Diagram} {N p w j a m : ℕ} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) {U : BetaDiagram (m + 1)} (hU : U.Connected)
    (hUs : SkewCoframeRigidity.Coframe.span U = w)
    (hj : 0 < j) (hp : 0 < p) (hfit : j * p + (w + 1) ≤ N + 1)
    (hl : HasPhysicalSquareCutBefore H (j * p))
    (hr : HasPhysicalSquareCutBefore H (j * p + (w + 1)))
    (hcap : HasPhysicalSquareCutBefore H (w + 1))
    (hwords : ∀ k : ℕ, k ≤ w →
      Xw H ((j * p + k : ℕ) : ℤ) = Xw (betaRealize U hU) (k : ℤ) ∧
      Yw H ((j * p + k : ℕ) : ℤ) = Yw (betaRealize U hU) (k : ℤ))
    (A : OneTailActualCap H w)
    (hArows : A.rows.map Fin.valEmbedding = (insert w (rowSet U)).erase a)
    (hAcols : A.cols.map Fin.valEmbedding = colSet U)
    (ha : a ∈ insert w (rowSet U)) (ha0 : 1 ≤ a) (haw : a ≤ w)
    (hw0 : 0 + (w + 1) ≤ N + 1)
    (y : ℕ) (hy0 : y = 0) :
    let hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
      (span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
    ∃ (hg : wholeCreationCoefficients (cellProfile H).2 hTop 0 = 1)
      (S : Finset (Fin (cellProfile H).1))
      (r c : ↥S ↪ Fin (w + 1)) (V : Matrix ↥S ↥S CohField) (t bot₀ bot : ↥S),
      (r t).val = a ∧ (c bot₀).val = 0 ∧ (c bot).val = y ∧ V bot₀ t ≠ 0 ∧ V bot t ≠ 0 ∧
      (physicalRawMatrix (w + 1)).submatrix r c * V = 1 ∧
      V * (physicalRawMatrix (w + 1)).submatrix r c = 1 ∧
      (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hfit) (strideWindow hfit) =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) ∧
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg)
          (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) -
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
        ((V bot₀ t / V bot t) • Matrix.vecMul (fun b => ∑ i, if r i = b then V bot i else 0)
          (Shields.toeplitzLower (fun n => wholeCreationCoefficients (cellProfile H).2 hTop n)
            (w + 1))) ∧
      (∀ (top : {i // i ≠ t}) (bt : {i // i ≠ bot}),
        (rowsWithout r t) top = Fin.last w → (colsWithout c bot) bt = 0 →
          minorInverse V t bot bt top = 0) := by
  intro hTop
  obtain ⟨hg, S, r, c, V, t, bot₀, htv, hbv, hne₀, iAB, iBA, hQ, -, -, hcre, -, -⟩ :=
    mate_live_window_hcre_flags hH hNH hU hUs hj hp hfit hl hr hcap hwords A hArows hAcols ha ha0
      haw hw0
  refine ⟨hg, S, r, c, V, t, bot₀, bot₀, htv, hbv, by rw [hbv, hy0], hne₀, hne₀, iAB, iBA, hQ,
    xy_minor_minus_live_e0 _ hg r c V t bot₀ bot₀ hne₀ hne₀ hcre, ?_⟩
  intro top bt _ hbt
  exfalso
  apply bt.2
  apply c.injective
  apply Fin.ext
  have : c bt.1 = 0 := hbt
  rw [this, show (c bot₀) = ⟨0, by omega⟩ from Fin.ext hbv]
  rfl

theorem hw_of_span {m w : ℕ} (U : BetaDiagram (m + 1))
    (hUs : SkewCoframeRigidity.Coframe.span U = w) :
    (w : ℤ) = U.row 0 - U.col (Fin.last m) := by
  have hnn : 0 ≤ U.row 0 - U.col (Fin.last m) := by
    have := U.row_nonempty 0
    have := SkewCoframeRigidity.Coframe.col_last_le U 0
    omega
  rw [← hUs]
  change ((U.row 0 - U.col (Fin.last m)).toNat : ℤ) = _
  exact Int.toNat_of_nonneg hnn

theorem mem_Ypos_rotation {m w x : ℕ} (U : BetaDiagram (m + 1))
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last m)) (hx : (x : ℤ) ∈ Xpos U) (hxw : x ≤ w) :
    ((w - x : ℕ) : ℤ) ∈ Ypos U.rotation := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx
  refine Finset.mem_image.mpr ⟨i.rev, Finset.mem_univ _, ?_⟩
  simp only [SkewCofactorIndependence.BetaDiagram.rotation_col, Fin.rev_last, Fin.rev_rev]
  have e : U.largestLabel = U.row 0 - U.col (Fin.last m) := rfl
  have : ((w - x : ℕ) : ℤ) = (w : ℤ) - x := by omega
  rw [this]
  omega

theorem mate_xy_minor_facts_turned_top {H : Diagram} {N p w j a m : ℕ} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) {U : BetaDiagram (m + 1)} (hU : U.rotation.Connected)
    (hUs : SkewCoframeRigidity.Coframe.span U.rotation = w)
    (hj : 0 < j) (hp : 0 < p) (hfit : j * p + (w + 1) ≤ N + 1)
    (hl : HasPhysicalSquareCutBefore H (j * p))
    (hr : HasPhysicalSquareCutBefore H (j * p + (w + 1)))
    (hcap : HasPhysicalSquareCutBefore H (w + 1))
    (hwords : ∀ k : ℕ, k ≤ w →
      Xw H ((j * p + k : ℕ) : ℤ) = Xw (betaRealize U.rotation hU) (k : ℤ) ∧
      Yw H ((j * p + k : ℕ) : ℤ) = Yw (betaRealize U.rotation hU) (k : ℤ))
    (A : OneTailActualCap H w)
    (hArows : A.rows.map Fin.valEmbedding = (insert w (rowSet U.rotation)).erase a)
    (hAcols : A.cols.map Fin.valEmbedding = colSet U.rotation)
    (ha : a ∈ insert w (rowSet U.rotation)) (ha0 : 1 ≤ a) (haw : a ≤ w)
    (hw0 : 0 + (w + 1) ≤ N + 1)
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last m)) (x y : ℕ) (hx : (x : ℤ) ∈ Xpos U)
    (hxw : x ≤ w) (hab : a = w - y) (hy0 : y = 0) :
    let hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
      (span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
    ∃ (hg : wholeCreationCoefficients (cellProfile H).2 hTop 0 = 1)
      (S : Finset (Fin (cellProfile H).1))
      (r c : ↥S ↪ Fin (w + 1)) (V : Matrix ↥S ↥S CohField) (t bot₀ bot : ↥S),
      (r t).val = a ∧ (c bot₀).val = 0 ∧ (c bot).val = w - x ∧ V bot₀ t ≠ 0 ∧ V bot t ≠ 0 ∧
      (physicalRawMatrix (w + 1)).submatrix r c * V = 1 ∧
      V * (physicalRawMatrix (w + 1)).submatrix r c = 1 ∧
      (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hfit) (strideWindow hfit) =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) ∧
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg)
          (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) -
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
        ((V bot₀ t / V bot t) • Matrix.vecMul (fun b => ∑ i, if r i = b then V bot i else 0)
          (Shields.toeplitzLower (fun n => wholeCreationCoefficients (cellProfile H).2 hTop n)
            (w + 1))) ∧
      (∀ (top : {i // i ≠ t}) (bt : {i // i ≠ bot}),
        (rowsWithout r t) top = Fin.last w → (colsWithout c bot) bt = 0 →
          minorInverse V t bot bt top = 0) := by
  intro hTop
  exact mate_xy_minor_facts_top hH hNH hU hUs hj hp hfit hl hr hcap hwords A hArows hAcols ha ha0
    (by omega) hw0 (hw_of_span U.rotation hUs) (w - x) (mem_Ypos_rotation U hw hx hxw)

theorem mate_xy_minor_facts_turned_col0 {H : Diagram} {N p w j a m : ℕ} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) {U : BetaDiagram (m + 1)} (hU : U.rotation.Connected)
    (hUs : SkewCoframeRigidity.Coframe.span U.rotation = w)
    (hj : 0 < j) (hp : 0 < p) (hfit : j * p + (w + 1) ≤ N + 1)
    (hl : HasPhysicalSquareCutBefore H (j * p))
    (hr : HasPhysicalSquareCutBefore H (j * p + (w + 1)))
    (hcap : HasPhysicalSquareCutBefore H (w + 1))
    (hwords : ∀ k : ℕ, k ≤ w →
      Xw H ((j * p + k : ℕ) : ℤ) = Xw (betaRealize U.rotation hU) (k : ℤ) ∧
      Yw H ((j * p + k : ℕ) : ℤ) = Yw (betaRealize U.rotation hU) (k : ℤ))
    (A : OneTailActualCap H w)
    (hArows : A.rows.map Fin.valEmbedding = (insert w (rowSet U.rotation)).erase a)
    (hAcols : A.cols.map Fin.valEmbedding = colSet U.rotation)
    (ha : a ∈ insert w (rowSet U.rotation)) (ha0 : 1 ≤ a) (haw : a ≤ w)
    (hw0 : 0 + (w + 1) ≤ N + 1)
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last m)) (x y : ℕ) (hx : (x : ℤ) ∈ Xpos U)
    (hxw : x ≤ w) (hab : a = w - y) (hxw' : x = w) :
    let hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
      (span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
    ∃ (hg : wholeCreationCoefficients (cellProfile H).2 hTop 0 = 1)
      (S : Finset (Fin (cellProfile H).1))
      (r c : ↥S ↪ Fin (w + 1)) (V : Matrix ↥S ↥S CohField) (t bot₀ bot : ↥S),
      (r t).val = a ∧ (c bot₀).val = 0 ∧ (c bot).val = w - x ∧ V bot₀ t ≠ 0 ∧ V bot t ≠ 0 ∧
      (physicalRawMatrix (w + 1)).submatrix r c * V = 1 ∧
      V * (physicalRawMatrix (w + 1)).submatrix r c = 1 ∧
      (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hfit) (strideWindow hfit) =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) ∧
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg)
          (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) -
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) (embeddedNegativeInverse r c V) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
        ((V bot₀ t / V bot t) • Matrix.vecMul (fun b => ∑ i, if r i = b then V bot i else 0)
          (Shields.toeplitzLower (fun n => wholeCreationCoefficients (cellProfile H).2 hTop n)
            (w + 1))) ∧
      (∀ (top : {i // i ≠ t}) (bt : {i // i ≠ bot}),
        (rowsWithout r t) top = Fin.last w → (colsWithout c bot) bt = 0 →
          minorInverse V t bot bt top = 0) := by
  intro hTop
  have := mate_xy_minor_facts_col0 hH hNH hU hUs hj hp hfit hl hr hcap hwords A hArows hAcols ha ha0
    haw hw0 0 rfl
  rw [show w - x = 0 by omega]
  exact this

end SkewRestorationBash
