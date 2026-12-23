-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/EpsilonDet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/EpsilonDet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/EpsilonDet.lean (dependency closure of the cell admission)
import Mathlib

/-!
# The determinant of `ε A + ρ B`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "First responses and the unshifted
defect" (`app:physical`, `ph:first-grade`): the expansion in `ε` of the determinant of a matrix
`ε A + ρ B`, as used for the block matrix `[[ε M_B, ε U], [ε V, ρ I + ε T]]`.

Over a commutative ring, `det (ε A + ρ B)` is the sum, over the subsets `T` of rows that take their
entry from `B`, of `ε^{n - |T|} ρ^{|T|}` times the signed sum over permutations of the product of the
`B` entries on `T` and the `A` entries off `T`.  When `B` has no entry outside a set of matched
rows, only `T` inside it contribute, and the lowest power of `ε` is `n - r` with `r` the number of
matched rows.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open Finset Equiv

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The signed sum over permutations of the product of the `B` entries on `T` and the `A` entries
off `T`, in the column-indexed form of `Matrix.det_apply`. -/
def mixedDet (A B : Matrix ι ι R) (T : Finset ι) : R :=
  ∑ σ : Perm ι, (Perm.sign σ : ℤ) • ((∏ i ∈ T, B (σ i) i) * ∏ i ∈ Tᶜ, A (σ i) i)

/-- **`det (ε A + ρ B)` as a sum over the columns taken from `B`.** -/
theorem det_smul_add_smul (A B : Matrix ι ι R) (ε ρ : R) :
    (ε • A + ρ • B).det =
      ∑ T : Finset ι, ε ^ (Fintype.card ι - T.card) * ρ ^ T.card * mixedDet A B T := by
  rw [Matrix.det_apply]
  have h : ∀ σ : Perm ι,
      ∏ i, (ε • A + ρ • B) (σ i) i =
      ∑ T : Finset ι, ε ^ (Fintype.card ι - T.card) * ρ ^ T.card *
        ((∏ i ∈ T, B (σ i) i) * ∏ i ∈ Tᶜ, A (σ i) i) := by
    intro σ
    have e : ∀ i, (ε • A + ρ • B) (σ i) i = ρ * B (σ i) i + ε * A (σ i) i := fun i => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp only [e]
    rw [Finset.prod_add]
    rw [← Finset.powerset_univ]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.compl_eq_univ_sdiff,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_compl]
    ring
  simp only [h, Finset.smul_sum, mixedDet, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  ring

end SkewRibbonRecognition.Endpoints
