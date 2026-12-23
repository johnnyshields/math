-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs4Glue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs4Glue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs4Glue.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs4Z
import SkewRibbonRecognition.Completion.ActivationProofs4Deriv

/-!
# The records of the source against the records of the mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-activation` (`app:physical`).
The extreme coordinates of the global scalar `𝒢_Q` of an ordinary source are the column `ζ = 0`,
which is a column `γ_j` of the second mark block or the port column `t`, and the row `ξ = S`, which
is a row `τ_i` of the first mark block or the port row `τ₀`.  `colEmb` and `rowEmb` embed
`ι ⊕ Unit` (a mark index or the port) into the full index type, and `G_core_all` is the algebraic
core `𝒢 = (det M)² η + U V 𝒢_{t,τ₀}` at every such pair, with `U`, `V` the records of the mark
block (`recU_colEmb`, `recV_rowEmb`).

Sorry-free.
-/

namespace SkewRibbonRecognition

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open Matrix

variable {ι κ F : Type*} [Field F] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {M Kr : Matrix (Ix ι κ) (Ix ι κ) F}

/-- A mark column index or the port column, as a column of the full index type: `γ_j` or `t`. -/
def colEmb : ι ⊕ Unit → Ix ι κ :=
  Sum.elim (fun j => Sum.inl (Sum.inr j)) fun _ => Sum.inr ()

/-- A mark row index or the port row, as a row of the full index type: `τ_i` or `τ₀`. -/
def rowEmb : ι ⊕ Unit → Ix ι κ :=
  Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i))) fun _ => Sum.inr ()

section Glue

variable (h : OrdBlocks M Kr)
include h

theorem recU_colEmb (cs : ι ⊕ Unit) :
    recU M (colEmb cs) = markU (markBlock M) (fun i => M (Sum.inl (Sum.inr i)) (Sum.inr ())) cs := by
  rcases cs with j | ⟨⟩
  · simp only [colEmb, recU, markU, Sum.elim_inl, Sum.elim_inr, neg_inj]
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, (h.invN_gamma_row j).1,
      (h.invN_gamma_row j).2, zero_mul, Finset.sum_const_zero, zero_add]
    simp [portCol]
  · simp [colEmb, recU, markU]

theorem recV_rowEmb (rs : ι ⊕ Unit) :
    recV M (rowEmb rs) =
      markV (markBlock M) (fun j => M (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl j)))) rs := by
  rcases rs with i | ⟨⟩
  · simp only [rowEmb, recV, markV, Sum.elim_inl, Sum.elim_inr, neg_inj]
    simp only [vecMul, dotProduct, Fintype.sum_sum_type, (h.invN_tau_col i).1,
      (h.invN_tau_col i).2.1, (h.invN_tau_col i).2.2, mul_zero, Finset.sum_const_zero, add_zero]
    simp [portRow]
  · simp [rowEmb, recV, markV]

theorem G_core_all (cs rs : ι ⊕ Unit) :
    (adjugate M * Kr * adjugate M) (colEmb cs) (rowEmb rs) =
      M.det ^ 2 * etaV (markBlock M)⁻¹ cs rs +
        recU M (colEmb cs) * recV M (rowEmb rs) *
          (adjugate M * Kr * adjugate M) (Sum.inr ()) (Sum.inr ()) := by
  rcases cs with j | ⟨⟩ <;> rcases rs with i | ⟨⟩
  · simpa [colEmb, rowEmb, etaV] using G_core_tt h j i
  · simp only [colEmb, rowEmb, etaV, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add]
    rw [G_core_tp h j]
    simp [recV]
  · simp only [colEmb, rowEmb, etaV, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add]
    rw [G_core_pt h i]
    simp [recU]
  · simp [colEmb, rowEmb, etaV, recU, recV]

end Glue

end SkewRibbonRecognition
