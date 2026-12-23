-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CoherentLeftCut.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CoherentLeftCut.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CoherentLeftCut.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CoherentLeftTop

/-!
# A coherent coface coordinate lies in the letter field below the head of its block

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`, `ph:ordinary-zero`) over the coherent letters:
if the proper rows and columns of a profile have a closed cut after `c` indices, the coordinate
`G_k` at a proper column of the lower block is the quotient of two determinants whose entries are
the letters `h_e` with `e` at most the first row of the lower block, so it lies in
`ℚ(h_0, …, h_a)` whenever the first row of the lower block is at most `a`.

* `cofaceGcoh_mem_cut`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap
open scoped Matrix

/-- **A coordinate of the lower block lies below the head of the block.** -/
theorem cofaceGcoh_mem_cut {c m : ℕ} (P : Profile (c + (m + 1))) (k : Fin (m + 1)) (a : ℕ)
    (hcut : ∀ (i : Fin (m + 1)) (j : Fin c),
      properRows P (Fin.natAdd c i) < properCols P (Fin.castAdd (m + 1) j))
    (ha : properRows P (Fin.natAdd c 0) ≤ a) :
    cofaceGcoh P (Fin.natAdd c k) ∈ letterField (a + 1) := by
  set ξ := properRows P
  set ζ := properCols P
  have hξ : StrictAnti ξ := properRows_strictAnti P
  have hζ : StrictAnti ζ := properCols_strictAnti P
  have hle : ∀ i, ζ i ≤ ξ i := properCols_le_rows P
  have hlt : ∀ (i j : Fin (m + 1)), i < j → Fin.natAdd c i < Fin.natAdd c j := fun i j hij =>
    Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega)
  have hξC' : StrictAnti fun i : Fin (m + 1) => ξ (Fin.natAdd c i) := fun i j hij => hξ (hlt i j hij)
  have hζC' : StrictAnti fun j : Fin (m + 1) => ζ (Fin.natAdd c j) := fun i j hij => hζ (hlt i j hij)
  have hlt'' : ∀ (i j : Fin c), i < j → Fin.castAdd (m + 1) i < Fin.castAdd (m + 1) j :=
    fun i j hij => Fin.lt_def.mpr (Fin.lt_def.mp hij)
  have hAdet : (jtG cohH (fun i => ξ (Fin.castAdd (m + 1) i))
      (fun j => ζ (Fin.castAdd (m + 1) j))).det ≠ 0 :=
    det_jtG_cohH_ne_zero (fun i j hij => hξ (hlt'' i j hij)) (fun i j hij => hζ (hlt'' i j hij))
      fun i => hle _
  have hCdet : (lowerBlockG cohH ξ ζ).det ≠ 0 :=
    det_jtG_cohH_ne_zero hξC' hζC' fun j => hle _
  have hcoord := coframe_coordinate_G cohH cohH_neg hAdet hCdet hcut k
  have hrow : ∀ i : Fin (m + 1), ξ (Fin.natAdd c i) ≤ a := fun i =>
    le_trans (hξ.antitone (by
      rw [Fin.le_def]; simp)) ha
  have hz : ∀ j : Fin (m + 1), 0 < ζ (Fin.natAdd c j) := fun j => properCols_pos P _
  unfold cofaceGcoh
  change -(((jtG cohH ξ ζ)⁻¹ *ᵥ zeroColG cohH ξ) (Fin.natAdd c k)) ∈ _
  rw [hcoord]
  refine Subfield.neg_mem _ (Subfield.div_mem _ ?_ ?_)
  · refine det_mem_subfield _ _ fun i j => ?_
    by_cases hj : j = k
    · subst hj
      simp only [Matrix.updateCol_self, zeroColG]
      exact cohH_mem_letterField (by have := hrow i; omega)
    · rw [Matrix.updateCol_ne hj]
      change cohH (ξ (Fin.natAdd c i) - ζ (Fin.natAdd c j)) ∈ _
      exact cohH_mem_letterField (by have := hrow i; have := hz j; omega)
  · refine det_mem_subfield _ _ fun i j => ?_
    change cohH (ξ (Fin.natAdd c i) - ζ (Fin.natAdd c j)) ∈ _
    exact cohH_mem_letterField (by have := hrow i; have := hz j; omega)

end SkewRibbonRecognition
