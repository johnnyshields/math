/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadChildSchur
import SkewRestorationBash.Exit.StraightHeadSlotOccCount
import SkewRestorationBash.Exit.StraightHeadSlotNonzero

/-!
# The free-head products of the source and its mate

If the vacant central windows of the source and of the mate share one determinant, the equality of
the proper determinants `κ` cancels the child and central factors and leaves the free-head
products equal.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

open scoped Classical in
/-- The free-head products of two diagrams with equal proper determinant, the same child window,
the same number `r` of occupied slots and one common vacant central window are equal. -/
theorem slot_heads_cancel {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    {n M p w₀ r : ℕ}
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTF : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (hGH : ∀ j, j < M → GridBoundaryReturn H (j * p) (p + w₀) (w₀ + 1) ∧
      GridBoundaryReturn H (j * p) (p + w₀) p)
    (hGF : ∀ j, j < M → GridBoundaryReturn F (j * p) (p + w₀) (w₀ + 1) ∧
      GridBoundaryReturn F (j * p) (p + w₀) p)
    (f c : CohField)
    (hfH : ∀ j, j < M → PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀)) →
      properWindowDet (cellProfile H).2 hTH (j * p) ((j + 1) * p + w₀ + 1) = f)
    (hfF : ∀ j, j < M → PlacedPositiveComponent (chartBeta F) (j * p) (j * p + (p + w₀)) →
      properWindowDet (cellProfile F).2 hTF (j * p) ((j + 1) * p + w₀ + 1) = f)
    (hvH : ∏ j ∈ (Finset.range M).filter (fun j => ¬ PlacedPositiveComponent (chartBeta H)
        (j * p) (j * p + (p + w₀))),
      properWindowDet (cellProfile H).2 hTH (headCutSeq p w₀ (2 * j + 1))
        (headCutSeq p w₀ (2 * j + 2)) =
      c ^ ((Finset.range M).filter (fun j => ¬ PlacedPositiveComponent (chartBeta H)
        (j * p) (j * p + (p + w₀)))).card)
    (hcF : ∀ j, j < M → ¬ PlacedPositiveComponent (chartBeta F) (j * p) (j * p + (p + w₀)) →
      properWindowDet (cellProfile F).2 hTF (headCutSeq p w₀ (2 * j + 1))
        (headCutSeq p w₀ (2 * j + 2)) = c)
    (rH : ((Finset.range M).filter (fun j => PlacedPositiveComponent (chartBeta H) (j * p)
      (j * p + (p + w₀)))).card = r)
    (rF : ((Finset.range M).filter (fun j => PlacedPositiveComponent (chartBeta F) (j * p)
      (j * p + (p + w₀)))).card = r)
    (kappa : ((physicalRawMatrix (n + 1)).submatrix (wholeProperRows (cellProfile F).2 hTF)
        (wholeProperCols (cellProfile F).2 hTF)).det =
      ((physicalRawMatrix (n + 1)).submatrix (wholeProperRows (cellProfile H).2 hTH)
        (wholeProperCols (cellProfile H).2 hTH)).det) :
    ∏ s ∈ (Finset.range (2 * M + 1)).filter
        (fun s => ¬ slotSkipped (fun j => PlacedPositiveComponent (chartBeta H) (j * p)
          (j * p + (p + w₀))) s ∧ s % 2 = 0 ∧
          ¬ PlacedPositiveComponent (chartBeta H) ((s / 2) * p) ((s / 2) * p + (p + w₀))),
        slotWin H (cellProfile H).2 hTH p w₀ s =
      ∏ s ∈ (Finset.range (2 * M + 1)).filter
        (fun s => ¬ slotSkipped (fun j => PlacedPositiveComponent (chartBeta F) (j * p)
          (j * p + (p + w₀))) s ∧ s % 2 = 0 ∧
          ¬ PlacedPositiveComponent (chartBeta F) ((s / 2) * p) ((s / 2) * p + (p + w₀))),
        slotWin F (cellProfile F).2 hTF p w₀ s := by
  have sH := det_proper_split hH hTH hN hw hGH f hfH
  have sF := det_proper_split hF hTF hN hw hGF f hfF
  have kH := hvH
  have kF : ∏ j ∈ (Finset.range M).filter (fun j => ¬ PlacedPositiveComponent (chartBeta F)
        (j * p) (j * p + (p + w₀))),
      properWindowDet (cellProfile F).2 hTF (headCutSeq p w₀ (2 * j + 1))
        (headCutSeq p w₀ (2 * j + 2)) =
      c ^ ((Finset.range M).filter (fun j => ¬ PlacedPositiveComponent (chartBeta F)
        (j * p) (j * p + (p + w₀)))).card :=
    Finset.prod_eq_pow_card fun j hj => by
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      exact hcF j (Finset.mem_range.mp hj1) hj2
  have cH := Finset.card_filter_add_card_filter_not (s := Finset.range M)
    (fun j => PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀)))
  have cF := Finset.card_filter_add_card_filter_not (s := Finset.range M)
    (fun j => PlacedPositiveComponent (chartBeta F) (j * p) (j * p + (p + w₀)))
  rw [Finset.card_range] at cH cF
  have hcard : ((Finset.range M).filter (fun j => ¬ PlacedPositiveComponent (chartBeta H)
        (j * p) (j * p + (p + w₀)))).card =
      ((Finset.range M).filter (fun j => ¬ PlacedPositiveComponent (chartBeta F)
        (j * p) (j * p + (p + w₀)))).card := by omega
  have hne0 := proper_square_det_ne_zero (cellProfile F).2 hTF
  rw [sH, sF, kH, kF, rH, rF, hcard] at kappa
  rw [sF, kF, rF] at hne0
  have hL : f ^ r * c ^ ((Finset.range M).filter (fun j => ¬ PlacedPositiveComponent (chartBeta F)
        (j * p) (j * p + (p + w₀)))).card ≠ 0 := by
    intro h0
    apply hne0
    rw [h0, zero_mul]
  exact (mul_left_cancel₀ hL kappa).symm

end SkewRestorationBash
