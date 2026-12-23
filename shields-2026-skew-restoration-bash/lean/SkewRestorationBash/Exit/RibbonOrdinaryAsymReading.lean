/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailPhysicalReference
import SkewRestorationBash.Exit.RibbonOrdinaryAsymRoot

/-!
# The native reading of an actual cap

From the actual cap of a diagram, the calibrated overlap `U` with its omissions, and the
calibrated root, the physical live, proper and zero boards of `U` and the border identities give
an `OrdinaryBalancedReading` of the raw matrix.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)
open SkewRibbonPeriod (betaX betaY)
open SkewAreaInduction (PhysicalCoframeField)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Seat" => Fin (w + 1)

/-- The forward native reading of an actual cap with the omissions of the calibrated overlap. -/
theorem actual_cap_reading_exists {H U : Diagram} (hU : IsConnectedSkew U) (hUw : span U = w)
    (hw : 0 < w) (A : OneTailActualCap H w) (B : OneTailActualCap (rotate H) w)
    (cH : HasPhysicalSquareCutBefore H (w + 1)) (a b : Seat)
    (ha : (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow A.physicalBoard a)
    (hb : (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
      (span_rotate.trans hUw)).OmitsRow B.physicalBoard b)
    (hn : ¬ OrdinaryZeroSpans U (a.val : ℤ) ((w : ℤ) - b.val)) (α : Low)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2) :
    ∃ R : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α), R.s = a := by
  obtain ⟨pr, V, hV, hprr, hprc, hres, hborder⟩ := ordinary_one_tail_native_mark_border hU hUw hw α hα
  obtain ⟨Z, hflags, hzero⟩ := ordinary_one_tail_literal_zero hU hUw A B a b ha hb hn V hV
  have hcols : pr.cols = A.physicalBoard.cols := by rw [hprc, hflags.cap_cols]
  have hrows : ∀ i ∈ A.physicalBoard.rows, i ≠ Fin.last w → i ∈ pr.rows := by
    intro i hi hne
    rw [hflags.cap_rows] at hi
    rw [hprr]
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase hi⟩
  have hcenter := ordinary_one_tail_reference_center A hU hUw α hα
    (OneTailClosedFlags.ofSpan U hU hUw) a ha
  have hL : PowerSeries.constantCoeff
      (((SkewAreaInduction.cellPhysicalCoframe (rotate U) : Polynomial PhysicalCoframeField)) :
        PowerSeries PhysicalCoframeField) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    exact SkewAreaInduction.cellPhysicalCoframe_coeff_zero _
  have hT : coframeTensor w (ordinaryMappedCapCenter H w α)
        (SkewAreaInduction.cellPhysicalCoframe (rotate U) : PowerSeries PhysicalCoframeField) =
      coframeTensor w (SkewAreaInduction.cellPhysicalCoframe U : PowerSeries PhysicalCoframeField)
        (SkewAreaInduction.cellPhysicalCoframe (rotate U) : PowerSeries PhysicalCoframeField) := by
    apply Matrix.ext
    intro i j
    simp only [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, hcenter i]
  refine ⟨ordinaryOneTailReadingOfNativeBorder A cH α pr V Z a b.rev hflags hcols hrows _ hL hres
    (by rw [hT]; exact hborder) hzero, rfl⟩

end SkewRestorationBash
