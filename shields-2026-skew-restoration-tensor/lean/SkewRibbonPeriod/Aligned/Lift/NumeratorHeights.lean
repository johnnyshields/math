-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorHeights.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorHeights.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorHeights.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.NumeratorData

/-!
# Label heights of a skip profile, read in the parent's index set

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "These are
singleton cuts in the full source lists, including every common beta."

A skip profile `Pr` of a parent profile `P` has row list `xN P (skip dr o i) - c` and column list
`zN P (skip dc ac i) - c`.  Its label height at `k` is the number of retained columns of label at
most `k + c` minus the number of retained rows of label at most `k + c`
(`height_skip_profile`), a count over index sets of the parent.  The cut transfers from a parent
or a block to a numerator reduce to comparing these counts.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- Counting the values of a strictly decreasing list below a bound through its index image. -/
theorem card_filter_image_fin {N : ℕ} (g : Fin N → ℤ) (g' : ℕ → ℤ) (σ : ℕ → ℕ) (c k : ℤ)
    (hg : StrictAnti g) (hσ : StrictMono σ) (hgg : ∀ i : Fin N, g i = g' (σ i) - c) :
    ((Finset.univ.image g).filter (· ≤ k)).card =
      (((Finset.range N).image σ).filter (fun b => g' b ≤ k + c)).card := by
  have h1 : (Finset.univ.image g).filter (· ≤ k) =
      (Finset.univ.filter (fun i : Fin N => g i ≤ k)).image g := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, h, rfl⟩
    · rintro ⟨i, h, rfl⟩; exact ⟨⟨i, rfl⟩, h⟩
  have h2 : ((Finset.range N).image σ).filter (fun b => g' b ≤ k + c) =
      ((Finset.univ.filter (fun i : Fin N => g i ≤ k)).image (fun i : Fin N => σ (i : ℕ))) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, h⟩
      refine ⟨⟨i, hi⟩, ?_, rfl⟩
      have := hgg ⟨i, hi⟩
      simp only at this ⊢
      omega
    · rintro ⟨i, h, rfl⟩
      refine ⟨⟨i, i.2, rfl⟩, ?_⟩
      have := hgg i
      omega
  rw [h1, h2, Finset.card_image_of_injective _ hg.injective,
    Finset.card_image_of_injective _
      (show Function.Injective (fun i : Fin N => σ (i : ℕ)) from
        hσ.injective.comp Fin.val_injective)]

/-- **The label height of a skip profile** is a count over the parent's index sets. -/
theorem height_skip_profile {n m : ℕ} (P : Profile n) (Pr : Profile m) (dr o dc ac : ℕ) (c : ℤ)
    (h1 : ∀ i : Fin (m + 1), Pr.xi i = xN P (Chain.skip dr o i) - c)
    (h2 : ∀ i : Fin (m + 1), Pr.zeta i = zN P (Chain.skip dc ac i) - c) (k : ℤ) :
    height (Finset.univ.image Pr.xi) (Finset.univ.image Pr.zeta) k =
      ((((Finset.range (m + 1)).image (Chain.skip dc ac)).filter
          (fun b => zN P b ≤ k + c)).card : ℤ) -
        ((((Finset.range (m + 1)).image (Chain.skip dr o)).filter
          (fun a => xN P a ≤ k + c)).card : ℤ) := by
  unfold height
  rw [card_filter_image_fin Pr.zeta (zN P) (Chain.skip dc ac) c k Pr.zeta_strictAnti
      (Chain.skip_strictMono dc ac) h2,
    card_filter_image_fin Pr.xi (xN P) (Chain.skip dr o) c k Pr.xi_strictAnti
      (Chain.skip_strictMono dr o) h1]

end SkewRibbonPeriod
