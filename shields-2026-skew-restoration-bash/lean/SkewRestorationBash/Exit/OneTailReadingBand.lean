/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailPairedData
import SkewRestorationBash.Exit.LiveSiteEnds
import SkewRestorationBash.Exit.OneTailBoardTransport
import SkewRestorationBash.Exit.RibbonLiveWindowNative
import SkewRestorationBash.Exit.OneTailPin0Creation


/-!
# A window of an original is the reading's normalization of a board with its flags

The window of the normalized whole at a stride position is the embedded negative inverse of any
gap board with the flags of the window, conjugated by the Toeplitz matrix of the truncated
creation series of the whole.  If a reading's cap board has the flags of the first window, the
series gauge of the reading is that truncated creation series.  So the window equals the reading's
own normalization of any board with the window's flags.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {n : ℕ} {χ : CohField}

/-- **A window is the embedded inverse of any gap board with its flags.** -/
theorem window_eq_board (D : Diagram) (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {t w : ℕ}
    (ht : t + (w + 1) ≤ n + 1) (hl : HasPhysicalSquareCutBefore D t)
    (hr : HasPhysicalSquareCutBefore D (t + (w + 1)))
    (B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hrows : ∀ x : Fin (w + 1), x ∈ B.rows ↔
      strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile D).2 hD))
    (hcols : ∀ x : Fin (w + 1), x ∈ B.cols ↔
      strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile D).2 hD)) :
    ∃ hg : wholeCreationCoefficients (cellProfile D).2 hD 0 = 1,
      (emptyRibbonPhysicalQ D hD).submatrix (strideWindow ht) (strideWindow ht) =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) B.physicalInverse := by
  obtain ⟨hg, s, r, c, V, iAB, iBA, hR, hC, hQ, -, -⟩ := link_window_data' D hD ht hl hr
  refine ⟨hg, ?_⟩
  rw [hQ]
  have hrr : Set.range r = Set.range (Function.Embedding.subtype (· ∈ B.rows)) := by
    ext x; rw [hR x]; simp [hrows x]
  have hcc : Set.range c = Set.range (Function.Embedding.subtype (· ∈ B.cols)) := by
    ext x; rw [hC x]; simp [hcols x]
  obtain ⟨V', hA, hB, hE⟩ := board_transport (physicalRawMatrix (w + 1)) r c V iAB iBA
    (Function.Embedding.subtype (· ∈ B.rows)) (Function.Embedding.subtype (· ∈ B.cols)) hrr hcc
  have hV : V' = B.inverse := by
    have h1 : (physicalRawMatrix (w + 1)).submatrix
        (Function.Embedding.subtype (· ∈ B.rows)) (Function.Embedding.subtype (· ∈ B.cols)) *
        B.inverse = 1 := B.raw_mul_inverse
    calc V' = V' * ((physicalRawMatrix (w + 1)).submatrix
          (Function.Embedding.subtype (· ∈ B.rows)) (Function.Embedding.subtype (· ∈ B.cols)) *
          B.inverse) := by rw [h1, Matrix.mul_one]
      _ = B.inverse := by rw [← Matrix.mul_assoc, hB, Matrix.one_mul]
  rw [← hE, hV]
  rfl

/-- **The first window.**  The gauge of the whole has the creation column of any gap board with
the flags of the first window. -/
theorem window_zero_creation (D : Diagram) (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {w : ℕ} (ht : 0 + (w + 1) ≤ n + 1) (hl : HasPhysicalSquareCutBefore D 0)
    (hr : HasPhysicalSquareCutBefore D (0 + (w + 1)))
    (B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hrows : ∀ x : Fin (w + 1), x ∈ B.rows ↔
      strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile D).2 hD))
    (hcols : ∀ x : Fin (w + 1), x ∈ B.cols ↔
      strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile D).2 hD)) :
    Shields.toeplitzLower (wholeCreationCoefficients (cellProfile D).2 hD) (w + 1) *ᵥ
        Pi.single 0 1 =
      creationColumn B.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1) := by
  obtain ⟨hg, s, r, c, V, iAB, iBA, hR, hC, hQ, hrv, -⟩ := link_window_data' D hD ht hl hr
  have hrr : Set.range r = Set.range (Function.Embedding.subtype (· ∈ B.rows)) := by
    ext x; rw [hR x]; simp [hrows x]
  have hcc : Set.range c = Set.range (Function.Embedding.subtype (· ∈ B.cols)) := by
    ext x; rw [hC x]; simp [hcols x]
  obtain ⟨V', hA, hB, hE⟩ := board_transport (physicalRawMatrix (w + 1)) r c V iAB iBA
    (Function.Embedding.subtype (· ∈ B.rows)) (Function.Embedding.subtype (· ∈ B.cols)) hrr hcc
  have hV : V' = B.inverse := by
    have h1 : (physicalRawMatrix (w + 1)).submatrix
        (Function.Embedding.subtype (· ∈ B.rows)) (Function.Embedding.subtype (· ∈ B.cols)) *
        B.inverse = 1 := B.raw_mul_inverse
    calc V' = V' * ((physicalRawMatrix (w + 1)).submatrix
          (Function.Embedding.subtype (· ∈ B.rows)) (Function.Embedding.subtype (· ∈ B.cols)) *
          B.inverse) := by rw [h1, Matrix.mul_one]
      _ = B.inverse := by rw [← Matrix.mul_assoc, hB, Matrix.one_mul]
  have h := pin0_creation_column (cellProfile D).2 hD ht s r c V iBA hC hrv
  rw [h]
  unfold creationColumn
  congr 2
  rw [← hE, hV]
  rfl

/-- Two lower Toeplitz matrices with the same first column are equal. -/
theorem toeplitz_eq_of_first_col {K : Type*} [CommRing K] {w : ℕ} (a b : ℕ → K)
    (h : Shields.toeplitzLower a (w + 1) *ᵥ Pi.single 0 1 =
      Shields.toeplitzLower b (w + 1) *ᵥ Pi.single 0 1) :
    Shields.toeplitzLower a (w + 1) = Shields.toeplitzLower b (w + 1) := by
  rw [toeplitz_lower_mulVec_first, toeplitz_lower_mulVec_first] at h
  apply Matrix.ext
  intro i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  by_cases hij : j.val ≤ i.val
  · rw [if_pos hij, if_pos hij]
    have hk : i.val - j.val < w + 1 := (Nat.sub_le _ _).trans_lt i.isLt
    exact congrFun h ⟨i.val - j.val, hk⟩
  · rw [if_neg hij, if_neg hij]

/-- **The reading's gauge is the gauge of the whole.**  A reading of the model field whose cap
board has the flags of the first window of `D`, mapped into the physical field, has the series
gauge whose Toeplitz matrix is the truncated creation series of the whole. -/
theorem reading_gauge_eq_whole (D : Diagram) (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {w : ℕ} (ht : 0 + (w + 1) ≤ n + 1) (hl : HasPhysicalSquareCutBefore D 0)
    (hr : HasPhysicalSquareCutBefore D (0 + (w + 1)))
    (S : OrdinaryBalancedReading (physicalRawMatrix (w + 1)) χ)
    (hrows : ∀ x : Fin (w + 1), x ∈ S.cap.rows ↔
      strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile D).2 hD))
    (hcols : ∀ x : Fin (w + 1), x ∈ S.cap.cols ↔
      strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile D).2 hD))
    (hg : wholeCreationCoefficients (cellProfile D).2 hD 0 = 1) :
    (toeplitzGaugeUnit (w + 1) hg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) =
      (capSeriesGauge w S.gauge : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) := by
  have h1 := window_zero_creation D hD ht hl hr S.cap hrows hcols
  have h2 := S.creation
  change Shields.toeplitzLower (wholeCreationCoefficients (cellProfile D).2 hD) (w + 1) =
    Shields.toeplitzLower (fun n => PowerSeries.coeff n (S.gauge : PowerSeries CohField)) (w + 1)
  apply toeplitz_eq_of_first_col
  rw [h1]
  exact h2.symm

/-- **A window is the reading's normalization of any board with its flags.** -/
theorem window_eq_reading (D : Diagram) (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {w t : ℕ} (ht0 : 0 + (w + 1) ≤ n + 1) (hl0 : HasPhysicalSquareCutBefore D 0)
    (hr0 : HasPhysicalSquareCutBefore D (0 + (w + 1)))
    (S : OrdinaryBalancedReading (physicalRawMatrix (w + 1)) χ)
    (hrows0 : ∀ x : Fin (w + 1), x ∈ S.cap.rows ↔
      strideWindow ht0 x ∈ Set.range (wholeProperRows (cellProfile D).2 hD))
    (hcols0 : ∀ x : Fin (w + 1), x ∈ S.cap.cols ↔
      strideWindow ht0 x ∈ Set.range (wholeProperCols (cellProfile D).2 hD))
    (ht : t + (w + 1) ≤ n + 1) (hl : HasPhysicalSquareCutBefore D t)
    (hr : HasPhysicalSquareCutBefore D (t + (w + 1)))
    (B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hrows : ∀ x : Fin (w + 1), x ∈ B.rows ↔
      strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile D).2 hD))
    (hcols : ∀ x : Fin (w + 1), x ∈ B.cols ↔
      strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile D).2 hD)) :
    (emptyRibbonPhysicalQ D hD).submatrix (strideWindow ht) (strideWindow ht) =
      S.normalized B.physicalInverse := by
  obtain ⟨hg, h⟩ := window_eq_board D hD ht hl hr B hrows hcols
  rw [h]
  have hG := reading_gauge_eq_whole D hD ht0 hl0 hr0 S hrows0 hcols0 hg
  unfold OrdinaryBalancedReading.normalized
  have : toeplitzGaugeUnit (w + 1) hg = capSeriesGauge w S.gauge := Units.ext hG
  rw [this]

end SkewRestorationBash
