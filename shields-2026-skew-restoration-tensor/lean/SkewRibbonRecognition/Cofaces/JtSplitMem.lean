-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/JtSplitMem.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/JtSplitMem.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/JtSplitMem.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.JtCutDet
import SkewRibbonRecognition.Cofaces.CoherentTop
import SkewRibbonRecognition.Cofaces.TwoCopyMatrix

/-!
# Uniqueness of decreasing enumerations, and a determinant below `r`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:source-chart`.

* `decEnum_eq_of_strictAnti`: a strictly decreasing list with values in a finite set `S` of the
  right size is the decreasing enumeration of `S`.
* `det_jtG_mem_of_split`: if the rows and columns of a coherent Jacobi-Trudi board each split at the
  same index into a high part (`≥ r`) and a low part, with rows below `2r`, and
  columns nonnegative, the board is block triangular and its determinant lies in
  `ℚ(h_0, …, h_{r-1})`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewCoframeRigidity.FixedCap

theorem decEnum_eq_of_strictAnti (S : Finset ℤ) {m : ℕ} (hS : S.card = m) (f : Fin m → ℤ)
    (hf : StrictAnti f) (hmem : ∀ i, f i ∈ S) : f = decEnum S hS := by
  have hmono : StrictMono (fun i : Fin m => f i.rev) := fun i j hij =>
    hf (Fin.rev_lt_rev.mpr hij)
  have := Finset.orderEmbOfFin_unique hS (f := fun i : Fin m => f i.rev) (fun x => hmem _) hmono
  funext i
  have h2 := congrFun this i.rev
  simp only [Fin.rev_rev] at h2
  exact h2

/-- **A split Jacobi-Trudi determinant lies in the field of the letters below `r`.** -/
theorem det_jtG_mem_of_split {k : ℕ} (ξ ζ : Fin k → ℤ) (r : ℤ) (q : ℕ)
    (hr : ∀ i : Fin k, i.val < q ↔ r ≤ ξ i) (hc : ∀ i : Fin k, i.val < q ↔ r ≤ ζ i)
    (hξ : ∀ i, ξ i < 2 * r) (hζ : ∀ j, 0 ≤ ζ j) {L : ℕ} (hL : r ≤ (L : ℤ)) :
    (jtG cohH ξ ζ).det ∈ letterField L := by
  classical
  obtain ⟨q', hq'k, hr', hc'⟩ : ∃ q' : ℕ, q' ≤ k ∧ (∀ i : Fin k, i.val < q' ↔ r ≤ ξ i) ∧
      (∀ i : Fin k, i.val < q' ↔ r ≤ ζ i) :=
    ⟨min q k, min_le_right _ _, fun i => by rw [← hr i]; have := i.isLt; omega,
      fun i => by rw [← hc i]; have := i.isLt; omega⟩
  clear hr hc q
  obtain ⟨m, rfl⟩ : ∃ m, k = q' + m := ⟨k - q', by omega⟩
  have hcut : ∀ (i : Fin m) (j : Fin q'),
      ξ (Fin.natAdd q' i) < ζ (Fin.castAdd m j) := by
    intro i j
    have h1 : ¬ (r ≤ ξ (Fin.natAdd q' i)) := fun h => by
      have := (hr' _).mpr h; simp at this
    have h2 := (hc' (Fin.castAdd m j)).mp (by simp)
    omega
  rw [det_jtG_cut cohH cohH_neg hcut]
  refine Subfield.mul_mem _ (det_mem_subfield _ _ fun i j => ?_) (det_mem_subfield _ _ fun i j => ?_)
  · refine cohH_mem_letterField ?_
    have h1 := (hr' (Fin.castAdd m i)).mp (by simp)
    have h2 := (hc' (Fin.castAdd m j)).mp (by simp)
    have h3 := hξ (Fin.castAdd m i)
    change ξ (Fin.castAdd m i) - ζ (Fin.castAdd m j) < (L : ℤ)
    omega
  · refine cohH_mem_letterField ?_
    have h1 : ¬ (r ≤ ξ (Fin.natAdd q' i)) := fun h => by
      have := (hr' _).mpr h; simp at this
    have h3 := hζ (Fin.natAdd q' j)
    change ξ (Fin.natAdd q' i) - ζ (Fin.natAdd q' j) < (L : ℤ)
    omega

end SkewRibbonRecognition
