/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Contacts
import SkewRibbonCuts.ObstructionFitted

/-!
# The obstruction: `prop:obstruction` and the closing remark

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `prop:obstruction` and the remark after it:
under the odd-word hypothesis the conditions of `prop:lift` are equivalent to `s_F = s_H`.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- `prop:obstruction`: under the odd-word hypothesis some three-part `B` gives a difference of
absolute value one or two, and the multiset `d M_t ⊔ B` has at most `3 + ⌊log₂ (n - 1)⌋` parts. -/
theorem obstruction {d n : ℕ} {F H : Finset ℕ} (h : LiftHyp d n F H) (hp : HasProfile d (d * n) F)
    {t : ℕ} (ht : FirstDiffBirth d n F H t) :
    ∃ B : Multiset ℕ, Multiset.card B = 3 ∧ OffGridSub d (d * (n - t)) B ∧
      (|(mult (d * n) F (insertionLengths d n F H t B) : ℤ) -
          (mult (d * n) H (insertionLengths d n F H t B) : ℤ)| = 1 ∨
        |(mult (d * n) F (insertionLengths d n F H t B) : ℤ) -
          (mult (d * n) H (insertionLengths d n F H t B) : ℤ)| = 2) ∧
      Multiset.card (insertionLengths d n F H t B) ≤ 3 + Nat.log 2 (n - 1) := by
  obtain ⟨γ, -, r, v, u, -, -, -, hoff, hdiff, hcard⟩ := obstruction_fitted_of_profile h hp ht
  exact ⟨fitB d (n - t) r v u, by simp [fitB], hoff, hdiff, hcard⟩

/-- The closing remark of `sec:insertion`: under the odd-word hypothesis the conditions of
`prop:lift` are equivalent to `s_F = s_H`. -/
theorem lift_iff_inventory {d n : ℕ} {F H : Finset ℕ} (h : LiftHyp d n F H)
    (hp : HasProfile d (d * n) F) : LiftII d n F H ↔ G (d * n) F = G (d * n) H := by
  constructor
  · intro h2
    obtain ⟨m, A, A', E, -, -, -, -, -, -, -, hG⟩ :=
      lift_outers h ((liftII_iff_liftIII h.hn).1 h2)
    exact hG
  · intro hG
    by_contra hne
    obtain ⟨t, ht⟩ := exists_firstDiffBirth hne
    obtain ⟨B, -, -, hdiff, -⟩ := obstruction h hp ht
    have hN : 0 < d * n := Nat.mul_pos h.hd h.hn
    have heq := mult_eq_of_G_eq hN h.hF h.hH hG (insertionLengths d n F H t B)
    rw [heq] at hdiff
    simp at hdiff

end SkewRibbonCuts
