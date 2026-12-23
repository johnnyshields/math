/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadCentralDet
import SkewRestorationBash.PureCellGridCuts
import SkewAreaInduction.MarkedFlagCalibration

/-!
# Central boards depend only on their flag sets

The determinant of a physical gap board depends only on its two flag sets, and the flag sets of a
central reading board are read off the closed words `Xw`, `Yw` at the window positions.  Hence
two central boards whose window words agree have the same determinant.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

/-- The determinant of a gap square on given flag sets, through the sorted embeddings. -/
noncomputable def setDet {n : ℕ} (R C : Finset (Fin n)) (h : C.card = R.card) : CohField :=
  ((physicalRawMatrix n).submatrix (fun a => (R.orderEmbOfFin rfl a : Fin n))
    (fun a => (C.orderEmbOfFin h a : Fin n))).det

theorem OrdinaryGapBoard.det_eq_setDet {n : ℕ} (B : OrdinaryGapBoard (physicalRawMatrix n)) :
    B.det = setDet B.rows B.cols B.card_rows_eq_card_cols.symm := rfl

theorem setDet_congr {n : ℕ} {R R' C C' : Finset (Fin n)} (h : C.card = R.card)
    (h' : C'.card = R'.card) (hR : R = R') (hC : C = C') : setDet R C h = setDet R' C' h' := by
  subst hR
  subst hC
  rfl

/-- Gap boards with the same flag sets have the same determinant. -/
theorem OrdinaryGapBoard.det_eq_of_sets {n : ℕ} (B B' : OrdinaryGapBoard (physicalRawMatrix n))
    (hR : B.rows = B'.rows) (hC : B.cols = B'.cols) : B.det = B'.det := by
  rw [B.det_eq_setDet, B'.det_eq_setDet]
  exact setDet_congr _ _ hR hC


/-- A position is a row flag of the chart exactly when the closed word `X` is one there. -/
theorem mem_range_rowPos_iff_Xw {D : Diagram} (hD : IsConnectedSkew D) {x : ℕ} (hx0 : 0 < x)
    (hx : x < span D) : x ∈ Set.range (rowPos (chartBeta D)) ↔ Xw D (x : ℤ) = 1 := by
  have hw := native_beta_words hD (k := (x : ℤ)) (by omega) (by exact_mod_cast hx.le)
  rw [← hw.1]
  have h0 := SkewRibbonPeriod.span_eq_xi_zero hD
  unfold SkewRibbonPeriod.betaX
  constructor
  · rintro ⟨i, hi⟩
    refine Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, ?_⟩
    have hz := (cellProfile D).2.zeta_last
    simp only [rowPos, chartBeta, profileBetaDiagram, hz, sub_zero] at hi
    omega
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    induction i using Fin.cases with
    | zero => omega
    | succ j =>
      refine ⟨j, ?_⟩
      have hz := (cellProfile D).2.zeta_last
      simp only [rowPos, chartBeta, profileBetaDiagram, hz, sub_zero]
      omega

/-- A position is a column flag of the chart exactly when the closed word `Y` is one there. -/
theorem mem_range_colPos_iff_Yw {D : Diagram} (hD : IsConnectedSkew D) {x : ℕ} (hx0 : 0 < x)
    (hx : x < span D) : x ∈ Set.range (colPos (chartBeta D)) ↔ Yw D (x : ℤ) = 1 := by
  have hw := native_beta_words hD (k := (x : ℤ)) (by omega) (by exact_mod_cast hx.le)
  rw [← hw.2]
  unfold SkewRibbonPeriod.betaY
  constructor
  · rintro ⟨i, hi⟩
    refine Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, ?_⟩
    have hz := (cellProfile D).2.zeta_last
    simp only [colPos, chartBeta, profileBetaDiagram, hz, sub_zero] at hi
    omega
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    induction i using Fin.lastCases with
    | last =>
      have hz := (cellProfile D).2.zeta_last
      omega
    | cast j =>
      refine ⟨j, ?_⟩
      have hz := (cellProfile D).2.zeta_last
      simp only [colPos, chartBeta, profileBetaDiagram, hz, sub_zero]
      omega


/-- The row flags of a central reading board are the positions where `X` is one. -/
theorem CentralReadingBoard.rows_eq {D : Diagram} {n a d : ℕ} (hD : IsConnectedSkew D)
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {hw : a + (d + 1) ≤ n + 1}
    (B : CentralReadingBoard hTop hw) (ha : 0 < a) :
    B.board.rows = Finset.univ.filter fun i : Fin (d + 1) => Xw D ((a + i.val : ℕ) : ℤ) = 1 := by
  have hs : (span D : ℤ) = ((n + 1 : ℕ) : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hD).trans hTop
  ext i
  rw [Finset.mem_filter, B.rows i]
  have := i.isLt
  simp only [Finset.mem_univ, true_and]
  exact mem_range_rowPos_iff_Xw hD (by omega) (by omega)

/-- The column flags of a central reading board are the positions where `Y` is one. -/
theorem CentralReadingBoard.cols_eq {D : Diagram} {n a d : ℕ} (hD : IsConnectedSkew D)
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {hw : a + (d + 1) ≤ n + 1}
    (B : CentralReadingBoard hTop hw) (ha : 0 < a) :
    B.board.cols = Finset.univ.filter fun i : Fin (d + 1) => Yw D ((a + i.val : ℕ) : ℤ) = 1 := by
  have hs : (span D : ℤ) = ((n + 1 : ℕ) : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hD).trans hTop
  ext i
  rw [Finset.mem_filter, B.cols i]
  have := i.isLt
  simp only [Finset.mem_univ, true_and]
  exact mem_range_colPos_iff_Yw hD (by omega) (by omega)

/-- Central reading boards whose window words agree have the same determinant. -/
theorem CentralReadingBoard.det_eq_of_words {D₁ D₂ : Diagram} {n₁ n₂ a₁ a₂ d : ℕ}
    (h₁ : IsConnectedSkew D₁) (h₂ : IsConnectedSkew D₂)
    {hT₁ : (cellProfile D₁).2.xi 0 = ((n₁ + 1 : ℕ) : ℤ)}
    {hw₁ : a₁ + (d + 1) ≤ n₁ + 1}
    {hT₂ : (cellProfile D₂).2.xi 0 = ((n₂ + 1 : ℕ) : ℤ)}
    {hw₂ : a₂ + (d + 1) ≤ n₂ + 1}
    (B₁ : CentralReadingBoard hT₁ hw₁) (B₂ : CentralReadingBoard hT₂ hw₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hX : ∀ i : Fin (d + 1), Xw D₁ ((a₁ + i.val : ℕ) : ℤ) = Xw D₂ ((a₂ + i.val : ℕ) : ℤ))
    (hY : ∀ i : Fin (d + 1), Yw D₁ ((a₁ + i.val : ℕ) : ℤ) = Yw D₂ ((a₂ + i.val : ℕ) : ℤ)) :
    B₁.board.det = B₂.board.det := by
  apply OrdinaryGapBoard.det_eq_of_sets
  · rw [B₁.rows_eq h₁ ha₁, B₂.rows_eq h₂ ha₂]
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hX i]
  · rw [B₁.cols_eq h₁ ha₁, B₂.cols_eq h₂ ha₂]
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hY i]

end SkewRestorationBash

