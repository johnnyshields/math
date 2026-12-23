-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/Sets.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/Sets.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/Sets.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.LabelSystem
import SkewRibbonPeriod.Contacts.Leading.Counts

/-!
# The anchor lists of the contact systems

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `eq:contact-anchor-lists`).

With row labels `P ∪ Z` and column labels `Q ∪ Z`, `Z` disjoint from `P ∪ Q`, the nonanchor units
are `Z \ {ρ, τ}`, the anchor rows are `P \ {ρ}` with `τ` added if `τ ∈ Z`, and the anchor columns are
`Q \ {τ}` with `ρ` added if `ρ ∈ Z`: the lists `I₀`, `C₀` of the paper.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset

section Anchors

variable {P Q Z : Finset ℤ} {ρ τ : ℤ}

theorem anchorRows_eq (hPQ : Disjoint P Q) (hZP : Disjoint Z P) (hZQ : Disjoint Z Q)
    (hne : ρ ≠ τ) :
    anchorRows (P ∪ Z) (Q ∪ Z) ρ τ = (if τ ∈ Z then insert τ (P.erase ρ) else P.erase ρ) := by
  ext a
  have hP := Finset.disjoint_left.mp hZP
  have hQ := Finset.disjoint_left.mp hZQ
  have hPQ' := Finset.disjoint_left.mp hPQ
  have hQP' : ∀ ⦃a : ℤ⦄, a ∈ Q → a ∉ P := fun a h1 h2 => hPQ' h2 h1
  rw [mem_anchorRows, mem_nonanchor]
  simp only [mem_union, mem_erase, mem_insert]
  by_cases hτ : τ ∈ Z <;> by_cases haZ : a ∈ Z <;> by_cases haP : a ∈ P <;>
    by_cases haρ : a = ρ <;> by_cases haτ : a = τ <;> simp_all [hP, hQ, hPQ', hQP']

theorem anchorCols_eq (hPQ : Disjoint P Q) (hZP : Disjoint Z P) (hZQ : Disjoint Z Q)
    (hne : ρ ≠ τ) :
    anchorCols (P ∪ Z) (Q ∪ Z) ρ τ = (if ρ ∈ Z then insert ρ (Q.erase τ) else Q.erase τ) := by
  ext a
  have hP := Finset.disjoint_left.mp hZP
  have hQ := Finset.disjoint_left.mp hZQ
  have hPQ' := Finset.disjoint_left.mp hPQ
  have hQP' : ∀ ⦃a : ℤ⦄, a ∈ Q → a ∉ P := fun a h1 h2 => hPQ' h2 h1
  rw [mem_anchorCols, mem_nonanchor]
  simp only [mem_union, mem_erase, mem_insert]
  by_cases hρ : ρ ∈ Z <;> by_cases haZ : a ∈ Z <;> by_cases haQ : a ∈ Q <;>
    by_cases haρ : a = ρ <;> by_cases haτ : a = τ <;> simp_all [hP, hQ, hPQ', hQP']

end Anchors

end Contacts

end SkewRibbonPeriod
