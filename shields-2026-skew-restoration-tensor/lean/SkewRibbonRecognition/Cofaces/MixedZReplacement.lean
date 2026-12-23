-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedZReplacement.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedZReplacement.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedZReplacement.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ColumnReplacement
import SkewRibbonRecognition.Cofaces.MixedBaselineCounts

/-!
# The Jacobi–Trudi matrix of `Z` as a column replacement of the baseline

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: with the rows and
columns of the baseline listed in decreasing order, the Jacobi–Trudi matrix of `Z` (columns
`(Y_Z)`, with `t` in the place of the last returned column `2r + s`) is the baseline with that
column replaced by `b_t = (h_{x - t})_{x ∈ X_Z}`, so `adj M_Z = det B_s (f B⁻¹ - u ℓ)` with
`r₀ = B_s⁻¹ b_t`, `f = (r₀)_α`.

* `jtLab`, `jtLab_update`: the labelled Jacobi–Trudi matrix and its column replacement.
* `exists_index_of_mem_mixCols`: the column `2r + s` occupies an index of the baseline.
* `adjugate_jtLab_update`: the identity for any labelling, when `f ≠ 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison

section Lab

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Jacobi–Trudi matrix of a row labelling `ξ` and a column labelling `ζ`. -/
def jtLab (h : ℤ → K) (ξ ζ : ι → ℤ) : Matrix ι ι K := Matrix.of fun i j => h (ξ i - ζ j)

theorem jtLab_update (h : ℤ → K) (ξ ζ : ι → ℤ) (α : ι) (t : ℤ) :
    jtLab h ξ (Function.update ζ α t) = (jtLab h ξ ζ).updateCol α (fun i => h (ξ i - t)) := by
  ext i j
  by_cases hj : j = α
  · subst hj; simp [jtLab]
  · simp [jtLab, Function.update_of_ne hj, Matrix.updateCol_ne hj]

/-- **The adjugate of the column-replaced Jacobi–Trudi matrix.** -/
theorem adjugate_jtLab_update (h : ℤ → K) (ξ ζ : ι → ℤ) (α : ι) (t : ℤ)
    (hB : IsUnit (jtLab h ξ ζ).det)
    (hf : ((jtLab h ξ ζ)⁻¹ *ᵥ fun i => h (ξ i - t)) α ≠ 0) :
    (jtLab h ξ (Function.update ζ α t)).adjugate =
      (jtLab h ξ ζ).det • (((jtLab h ξ ζ)⁻¹ *ᵥ fun i => h (ξ i - t)) α • (jtLab h ξ ζ)⁻¹ -
        vecMulVec ((jtLab h ξ ζ)⁻¹ *ᵥ (fun i => h (ξ i - t)) - Pi.single α 1)
          (Pi.single α 1 ᵥ* (jtLab h ξ ζ)⁻¹)) := by
  rw [jtLab_update]
  exact adjugate_updateCol _ hB α _ hf

end Lab

section Z

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

/-- The last returned column `2r + s` occupies an index of the baseline column list. -/
theorem exists_index_of_mem_mixCols :
    ∃ α : Fin (mixCols ω s t).card, decEnum (mixCols ω s t) rfl α = 2 * ω.period + s := by
  have hm : 2 * ω.period + s ∈ mixCols ω s t := by
    unfold mixCols mixCs
    simp only [Finset.mem_union, mem_image_add, Finset.mem_insert]
    left; left; ring
  exact exists_decEnum _ rfl hm

end Z

end SkewRibbonRecognition
