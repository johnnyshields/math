/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkGreatestFree.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeHeadAssemblyK
import SkewRestorationClock.Compensation.TwoMarkPairSpanning

/-! The nonspanning reference and the neutral-list output of the doubly free greatest-head case.
The reference uses the same cap table as the two end windows; settling the run then extends both
ratios on the already chosen trial. -/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Words SkewRestorationClock.Compensation
  SkewRestorationClock.Strip PowerSeries Matrix

/-- On a doubly cut head with zero projected corners, obtain a nonspanning padded inverse
from the actual cap table, with both neutral choices available on that same table. -/
theorem neutral_reference_of_zero_pair {r p j : ℕ} {F : Diagram} {χ : Chart}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (PF PH : Profile (r + 1))
    (hS : PF.schur = PH.schur) {u : ℤ × ℤ} (hu : F = translate u PF.cells)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hwω : ω.width = χ.ω.width)
    (hwin : WindowsAgree p ω.E PH.cells) (hw : 0 < χ.ω.width)
    (hj : 1 ≤ j) (hjM : j < span χ.D)
    (hwj : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1)
    (cP : IsCut (Prof.properPaddedInverse PH) (j * p))
    (cP' : IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)))
    (cM : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p))
    (cM' : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p + (χ.ω.width + 1)))
    (hz : BothCornersZeroAt PH p χ.ω.width j) :
    ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C ∧
      headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width 0 = slotHead cs s t R C 0 1 ∧
      headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width (span χ.D) = slotHead cs s t R C 1 0 ∧
      (∀ x : ℤ, (x = 0 ∨ x = 1) →
        ∃ (Z : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField)
          (CZ IZ : Finset (Fin (χ.ω.width + 1))),
          IsPaddedInverse (mulMat χ.ω.width jtSeries) Z CZ IZ ∧
            (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R C x x) ∧
      ∃ (Z : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField)
        (CZ IZ : Finset (Fin (χ.ω.width + 1))),
        IsPaddedInverse (mulMat χ.ω.width jtSeries) Z CZ IZ ∧
          ((IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R C 0 0 ∨
           (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R C 1 1) ∧
          Z 0 (Fin.last χ.ω.width) = 0 := by
  have hzP := hz.1
  rw [corner_projOp_blk (properBoardPair PH).hL (properBoardPair PH).h0 hwj cP cP'] at hzP
  have hzM := hz.2
  rw [corner_projOp_blk (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0 hwj cM cM'] at hzM
  obtain ⟨cs, s, t, R, C, hb, hI, hT, hboth, x, hx, Z, CZ, IZ, hZ, hf, hzero, _⟩ :=
    lem_native_pair_chart_exact_twoMark hχ hF PF PH hS u hu hω hper hwin rfl hwω rfl hj hjM hw
      cP cP' cM cM' hzP hzM
  refine ⟨cs, s, t, R, C, hb, hI, hT, hboth, Z, CZ, IZ, hZ, ?_, hzero⟩
  rcases hx with rfl | rfl
  · exact Or.inl hf
  · exact Or.inr hf

/-- Tied action and the row equality returned by a run give the `FreeNative` witness used by
calibration on the same mark. -/
theorem freeNative_of_tied_action_and_rows {r p M j : ℕ} (PH : Profile (r + 1))
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hp : 2 ≤ p)
    (hsp : Prof.span PH = M * p + ω.width) (hwin : WindowsAgree p ω.E PH.cells)
    (hj1 : 1 ≤ j) (hjM : j < M)
    (h0 : IsCut (Prof.properPaddedInverse PH) (ω.width + 1))
    (hM : IsCut (Prof.properPaddedInverse PH) (M * p))
    (cP : IsCut (Prof.properPaddedInverse PH) (j * p))
    (cP' : IsCut (Prof.properPaddedInverse PH) (j * p + (ω.width + 1)))
    (ha : FreeHeadActionTied PH p M j ω.width)
    (hdev : Cell.headDev (Prof.properPaddedInverse PH) p ω.width j = 0) : FreeNative PH ω p M j := by
  obtain ⟨cs, s, t, R, C, hcap, hn⟩ := neutral_lists_of_tied_action PH (by omega)
    (width_lt_of_legal hω hper) hj1 hjM hsp h0 hM cP cP' ha hdev
  exact freeNative_of_headLists hω hper hp hsp hwin hj1 hjM
    (by simpa only [Nat.add_assoc] using cP') ⟨cs, s, t, R, C, hcap.1, hcap.2.1, hcap.2.2.1, hn⟩

/-- Once the greatest head is native in both reads, both calibration ratios of the same trial
are gridded through `t*p + w`. -/
theorem gridded_both_of_native_greatest {r p M t : ℕ} (PH : Profile (r + 1))
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hp : 2 ≤ p)
    {T : Diagram} (hT : IsConnectedSkew T) (hTs : span T = M) (ht : 1 ≤ t)
    (hP : FreeNative PH ω p M t) (hM : FreeNative PH.rotate ω.rotate p M t)
    (hgP : GriddedBelow p (t * p + 1) (ratioP PH (ω.compose T)))
    (hgM : GriddedBelow p (t * p + 1) (ratioM PH (ω.compose T))) :
    GriddedBelow p (t * p + ω.width + 1) (ratioP PH (ω.compose T)) ∧
      GriddedBelow p (t * p + ω.width + 1) (ratioM PH (ω.compose T)) := by
  have heP := extends_of_freeNative hω hper hp hT hTs hP
  have heM := extends_of_freeNative (MarkedInner.isLegal_rotate hω)
    ((MarkedInner.period_rotate ω).trans hper) hp (isConnectedSkew_rotate hT)
    (by rwa [SkewGluing.span_rotate]) hM
  rw [MarkedInner.rotate_compose hT.2.1 ω,
    ratioM_eq_ratioP_rotate PH (hω.isConnectedSkew_compose hT), MarkedInner.width_rotate] at heM
  exact ⟨gridded_through_of_free heP ⟨rfl, rfl⟩ ht hgP,
    gridded_through_of_free heM ⟨rfl, rfl⟩ ht hgM⟩

end SkewRestorationClock.Grid
