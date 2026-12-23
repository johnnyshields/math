/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadSlotWindows
import SkewRestorationBash.Exit.StraightHeadKappa

/-!
# Head windows of coequal mates with the same occupied slots

If two diagrams of equal `κ` have the same occupied slots and the same factors on every window
that is not a free head, the product of their free-head windows agrees.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField letterOf)

/-- A window containing no row of the proper square has determinant one. -/
theorem properWindowDet_empty {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    {a b : ℕ} (h : ∀ i, ¬ (a ≤ (wholeProperRows P hT i).val ∧ (wholeProperRows P hT i).val < b)) :
    properWindowDet P hT a b = 1 := by
  classical
  unfold properWindowDet blockDet
  have : IsEmpty {i : Fin r // a ≤ (wholeProperRows P hT i).val ∧
      (wholeProperRows P hT i).val < b} := ⟨fun x => h x.1 x.2⟩
  exact Matrix.det_isEmpty

/-- Cancel the shared non-head factors. -/
theorem prod_head_eq_of_prod_eq {ι : Type*} {K : Type*} [Field K] (s : Finset ι)
    (isHead : ι → Prop) [DecidablePred isHead] (f g : ι → K)
    (hprod : ∏ u ∈ s, f u = ∏ u ∈ s, g u) (hother : ∀ u ∈ s, ¬ isHead u → f u = g u)
    (hne : ∀ u ∈ s, ¬ isHead u → g u ≠ 0) :
    ∏ u ∈ s.filter isHead, f u = ∏ u ∈ s.filter isHead, g u := by
  rw [← Finset.prod_filter_mul_prod_filter_not s isHead f,
    ← Finset.prod_filter_mul_prod_filter_not s isHead g] at hprod
  have h1 : ∏ u ∈ s.filter (fun u => ¬ isHead u), f u = ∏ u ∈ s.filter (fun u => ¬ isHead u), g u :=
    Finset.prod_congr rfl fun u hu => by
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
      exact hother u hu1 hu2
  have h2 : ∏ u ∈ s.filter (fun u => ¬ isHead u), g u ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu => by
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
      exact hne u hu1 hu2
  rw [h1] at hprod
  exact mul_right_cancel₀ h2 hprod

open scoped Classical in
/-- The window of `H` between the `u`-th and `(u+1)`-st surviving grid boundaries. -/
noncomputable def slotWindow (H : Diagram) {r n : ℕ} (P : Profile r)
    (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w₀ : ℕ) (u : ℕ) : CohField :=
  properWindowDet P hT
    (headCutSeq p w₀ (slotIdx (fun j => PlacedPositiveComponent (chartBeta H) (j * p)
      (j * p + (p + w₀))) u))
    (headCutSeq p w₀ (slotIdx (fun j => PlacedPositiveComponent (chartBeta H) (j * p)
      (j * p + (p + w₀))) (u + 1)))

theorem det_proper_slotWindows {H : Diagram} {n M p w₀ : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (hG : ∀ j, j < M → GridBoundaryReturn H (j * p) (p + w₀) (w₀ + 1) ∧
      GridBoundaryReturn H (j * p) (p + w₀) p) :
    ((physicalRawMatrix (n + 1)).submatrix (wholeProperRows (cellProfile H).2 hT)
        (wholeProperCols (cellProfile H).2 hT)).det =
      ∏ u ∈ Finset.range (2 * M + 1), slotWindow H (cellProfile H).2 hT p w₀ u :=
  det_proper_windows_slots hT hN hw hG

/-- The free-head windows of two coequal diagrams with the same occupied slots have the same
product, once every other window has the same nonzero factor. -/
theorem slot_heads_prod_eq {F H : Diagram} {n M p w₀ : ℕ} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hTF : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (hGF : ∀ j, j < M → GridBoundaryReturn F (j * p) (p + w₀) (w₀ + 1) ∧
      GridBoundaryReturn F (j * p) (p + w₀) p)
    (hGH : ∀ j, j < M → GridBoundaryReturn H (j * p) (p + w₀) (w₀ + 1) ∧
      GridBoundaryReturn H (j * p) (p + w₀) p)
    (isHead : ℕ → Prop) [DecidablePred isHead]
    (hother : ∀ u ∈ Finset.range (2 * M + 1), ¬ isHead u →
      slotWindow H (cellProfile H).2 hTH p w₀ u = slotWindow F (cellProfile F).2 hTF p w₀ u)
    (hne : ∀ u ∈ Finset.range (2 * M + 1), ¬ isHead u →
      slotWindow F (cellProfile F).2 hTF p w₀ u ≠ 0) :
    ∏ u ∈ (Finset.range (2 * M + 1)).filter isHead,
      slotWindow H (cellProfile H).2 hTH p w₀ u =
    ∏ u ∈ (Finset.range (2 * M + 1)).filter isHead,
      slotWindow F (cellProfile F).2 hTF p w₀ u := by
  have hk := proper_square_det_eq_of_cellSchur_eq hF hH hs hTF hTH
  rw [det_proper_slotWindows hTF hN hw hGF, det_proper_slotWindows hTH hN hw hGH] at hk
  exact prod_head_eq_of_prod_eq (Finset.range (2 * M + 1)) isHead
    (fun u => slotWindow H (cellProfile H).2 hTH p w₀ u)
    (fun u => slotWindow F (cellProfile F).2 hTF p w₀ u) hk.symm hother hne

end SkewRestorationBash
