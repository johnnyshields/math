-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/AdjugateExpansion.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/AdjugateExpansion.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/AdjugateExpansion.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.BlockMinors

/-!
# The adjugate of `ε A + ρ B`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "First responses and the unshifted
defect" (`app:physical`, `ph:first-grade`).

The adjugate entry `(i, j)` of a matrix is the signed sum over the permutations `σ` with `σ i = j` of
the product of the entries `N (σ c) c` over the columns `c ≠ i`.  For `N = ε A + ρ B` this expands as
a sum over the sets `T` of columns taken from `B`, with `ε`-degree `n - 1 - |T|`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open Finset Equiv Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The adjugate entry as a sum over the permutations sending `i` to `j`. -/
theorem adjugate_eq_sum_perm (N : Matrix ι ι R) (i j : ι) :
    adjugate N i j = ∑ σ : Perm ι, if σ i = j then
      (Perm.sign σ : ℤ) • ∏ c ∈ univ.erase i, N (σ c) c else 0 := by
  rw [adjugate_apply, det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : σ i = j
  · rw [if_pos hσ]
    congr 1
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i)]
    have h1 : (N.updateRow j (Pi.single i 1)) (σ i) i = 1 := by
      rw [hσ]; simp
    rw [h1, one_mul]
    refine Finset.prod_congr rfl fun c hc => ?_
    have hne : σ c ≠ j := by
      intro h
      apply (Finset.mem_erase.mp hc).1
      exact σ.injective (h.trans hσ.symm)
    simp [Matrix.updateRow_apply, hne]
  · rw [if_neg hσ]
    have : ∏ c, (N.updateRow j (Pi.single i 1)) (σ c) c = 0 := by
      by_cases hex : ∃ c, σ c = j
      · obtain ⟨c, hc⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
        have hci : c ≠ i := fun h => hσ (h ▸ hc)
        simp [Matrix.updateRow_apply, hc, hci]
      · push Not at hex
        exact absurd (Equiv.surjective σ j) (by
          rintro ⟨c, hc⟩; exact hex c hc)
    rw [this]; simp

/-- The signed sum over the permutations sending `i` to `j` of the product of the `B` entries on `T`
and the `A` entries on the rest of the columns other than `i`. -/
def adjMixed (A B : Matrix ι ι R) (i j : ι) (T : Finset ι) : R :=
  ∑ σ : Perm ι, if σ i = j then
    (Perm.sign σ : ℤ) • ((∏ c ∈ T, B (σ c) c) * ∏ c ∈ univ.erase i \ T, A (σ c) c) else 0

/-- **The adjugate of `ε A + ρ B`** as a sum over the columns taken from `B`. -/
theorem adjugate_smul_add_smul (A B : Matrix ι ι R) (ε ρ : R) (i j : ι) :
    adjugate (ε • A + ρ • B) i j =
      ∑ T ∈ (univ.erase i).powerset, ε ^ (Fintype.card ι - 1 - T.card) * ρ ^ T.card *
        adjMixed A B i j T := by
  rw [adjugate_eq_sum_perm]
  have h : ∀ σ : Perm ι, ∏ c ∈ univ.erase i, (ε • A + ρ • B) (σ c) c =
      ∑ T ∈ (univ.erase i).powerset, ε ^ (Fintype.card ι - 1 - T.card) * ρ ^ T.card *
        ((∏ c ∈ T, B (σ c) c) * ∏ c ∈ univ.erase i \ T, A (σ c) c) := by
    intro σ
    have e : ∀ c, (ε • A + ρ • B) (σ c) c = ρ * B (σ c) c + ε * A (σ c) c := fun c => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp only [e]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTs := Finset.mem_powerset.mp hT
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_sdiff_of_subset hTs, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ]
    ring
  unfold adjMixed
  have h2 : ∀ σ : Perm ι, (if σ i = j then (Perm.sign σ : ℤ) • ∏ c ∈ univ.erase i,
        (ε • A + ρ • B) (σ c) c else 0) =
      ∑ T ∈ (univ.erase i).powerset, ε ^ (Fintype.card ι - 1 - T.card) * ρ ^ T.card *
        (if σ i = j then (Perm.sign σ : ℤ) •
          ((∏ c ∈ T, B (σ c) c) * ∏ c ∈ univ.erase i \ T, A (σ c) c) else 0) := by
    intro σ
    by_cases hσ : σ i = j
    · simp only [if_pos hσ, h σ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp only [Units.smul_def, zsmul_eq_mul]
      ring
    · simp [hσ]
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.mul_sum]

end SkewRibbonRecognition.Endpoints
