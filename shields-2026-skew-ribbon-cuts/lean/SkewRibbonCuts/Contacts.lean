/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.ContactsWindow

/-!
# Two stops in the same window: `lem:contacts`

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `lem:contacts` (`eq:contacts`, `eq:fitted`).
The proof is `contacts_fitted` (`SkewRibbonCuts.ContactsWindow`), which forgets the shape of the
triple.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- `lem:contacts`: under the odd-word hypothesis, either some three-part `B` of `lem:insertion`
gives a whole-ribbon count difference of absolute value one or two, or `X_i - Y_i` is constant on each
nonzero residue class modulo `d` of the window. -/
theorem contacts {d n : ℕ} {F H : Finset ℕ} (h : LiftHyp d n F H) (hp : HasProfile d (d * n) F)
    {t : ℕ} (ht : FirstDiffBirth d n F H t) :
    (∃ B : Multiset ℕ, Multiset.card B = 3 ∧ OffGridSub d (d * (n - t)) B ∧
      (|(mult (d * n) F (insertionLengths d n F H t B) : ℤ) -
          (mult (d * n) H (insertionLengths d n F H t B) : ℤ)| = 1 ∨
        |(mult (d * n) F (insertionLengths d n F H t B) : ℤ) -
          (mult (d * n) H (insertionLengths d n F H t B) : ℤ)| = 2)) ∨
    (∀ i i', 0 < i → i < d * (n - t) → 0 < i' → i' < d * (n - t) → ¬ d ∣ i → i % d = i' % d →
      bit F i - bit F (d * t + i) = bit F i' - bit F (d * t + i')) := by
  obtain ⟨γ, hγ⟩ := hp
  rcases contacts_fitted h hγ ht with ⟨r, v, u, -, -, hoff, hdiff⟩ | hconst
  · exact Or.inl ⟨fitB d (n - t) r v u, by simp [fitB], hoff, hdiff⟩
  · exact Or.inr hconst

end SkewRibbonCuts
