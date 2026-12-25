/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The individual separation and the paired square of the ordered tests

The two averaging steps of `subsec:row-promotion` that follow `eq:direct-mirror` and
`eq:displacement-order`.
-/

namespace SkewExistenceAyb.LastCol

open Finset

variable {G K : Type*} [AddCommGroup G] [Finite G] [Field K] [CharZero K]

/-- An increment by `σ` that is constant along `σ` on a `σ`-stable class is zero there. -/
lemma increment_eq_zero_of_invariant {S : Set G} {σ : G} {P : G → K}
    (hS : ∀ h ∈ S, h + σ ∈ S)
    (hD : ∀ h ∈ S, P (h + σ + σ) - P (h + σ) = P (h + σ) - P h) :
    ∀ h ∈ S, P (h + σ) = P h := by
  intro h hh
  have walk : ∀ n : ℕ, h + n • σ ∈ S ∧
      P (h + n • σ + σ) - P (h + n • σ) = P (h + σ) - P h := by
    intro n
    induction n with
    | zero => simpa using hh
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc]
      exact ⟨hS _ ih.1, (hD _ ih.1).trans ih.2⟩
  have tele : ∀ n : ℕ, P (h + n • σ) - P h = n * (P (h + σ) - P h) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := (walk n).2
      rw [succ_nsmul, ← add_assoc, Nat.cast_succ]
      linear_combination ih + this
  have hn := tele (addOrderOf σ)
  rw [addOrderOf_nsmul_eq_zero, add_zero, sub_self, eq_comm] at hn
  refine sub_eq_zero.1 ((mul_eq_zero.1 hn).resolve_left ?_)
  exact Nat.cast_ne_zero.2 (addOrderOf_pos σ).ne'

/-- **The individual separation, one grade.**  On a class `S` stable under the shifts, let
`∑ a_w (P_w(h + σ_w) - P_w(h)) = 0`.  If every grade `w ≠ w₀` is invariant either under its own
shift (a larger grade, already separated) or under the shift `σ_{w₀}` (a smaller grade, from the
earlier displacement), then the grade `w₀` is invariant under its own shift. -/
theorem separate_grade {ι : Type*} {W : Finset ι} {S : Set G} {a : ι → K} {σ : ι → G}
    {P : ι → G → K} {w₀ : ι} (hw₀ : w₀ ∈ W) (ha : a w₀ ≠ 0)
    (hS : ∀ w ∈ W, ∀ h ∈ S, h + σ w ∈ S)
    (eq : ∀ h ∈ S, ∑ w ∈ W, a w * (P w (h + σ w) - P w h) = 0)
    (others : ∀ w ∈ W, w ≠ w₀ →
      (∀ h ∈ S, P w (h + σ w) = P w h) ∨ (∀ h ∈ S, P w (h + σ w₀) = P w h)) :
    ∀ h ∈ S, P w₀ (h + σ w₀) = P w₀ h := by
  classical
  refine increment_eq_zero_of_invariant (hS w₀ hw₀) fun h hh => ?_
  have h' := hS w₀ hw₀ h hh
  have diff : ∑ w ∈ W, (a w * (P w (h + σ w₀ + σ w) - P w (h + σ w₀))
      - a w * (P w (h + σ w) - P w h)) = 0 := by
    rw [sum_sub_distrib, eq _ h', eq _ hh, sub_zero]
  rw [sum_eq_single w₀] at diff
  · rw [← mul_sub, mul_eq_zero, sub_eq_zero] at diff
    exact diff.resolve_left ha
  · intro w hw hne
    rcases others w hw hne with own | low
    · rw [own _ h', own _ hh]
      ring
    · rw [add_right_comm h, low _ (hS w hw h hh), low _ hh, sub_self]
  · exact fun h => (h hw₀).elim

/-- **The individual separation, all grades.**  Grades are processed in decreasing order: if
every smaller grade with a nonzero coefficient is invariant under each current shift, then every
grade with a nonzero coefficient is invariant under its own shift. -/
theorem separate_grades {W : Finset ℕ} {S : Set G} {a : ℕ → K} {σ : ℕ → G} {P : ℕ → G → K}
    (hS : ∀ w ∈ W, ∀ h ∈ S, h + σ w ∈ S)
    (eq : ∀ h ∈ S, ∑ w ∈ W, a w * (P w (h + σ w) - P w h) = 0)
    (lower : ∀ w ∈ W, ∀ w' ∈ W, w' < w → a w' ≠ 0 → ∀ h ∈ S, P w' (h + σ w) = P w' h) :
    ∀ w ∈ W, a w ≠ 0 → ∀ h ∈ S, a w * (P w (h + σ w) - P w h) = 0 := by
  classical
  suffices H : ∀ w ∈ W, a w ≠ 0 → ∀ h ∈ S, P w (h + σ w) = P w h by
    intro w hw ha h hh
    rw [H w hw ha h hh, sub_self, mul_zero]
  intro w
  induction hn : W.sup id - w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro hw ha
    -- drop the terms with zero coefficient
    have eq' : ∀ h ∈ S, ∑ u ∈ W.filter (a · ≠ 0), a u * (P u (h + σ u) - P u h) = 0 := by
      intro h hh
      rw [sum_filter_of_ne fun u _ hu => left_ne_zero_of_mul hu]
      exact eq h hh
    refine separate_grade (W := W.filter (a · ≠ 0)) (mem_filter.2 ⟨hw, ha⟩) ha
      (fun u hu => hS u (mem_filter.1 hu).1) eq' fun u hu hne => ?_
    obtain ⟨huW, hua⟩ := mem_filter.1 hu
    rcases lt_or_gt_of_ne hne with h | h
    · exact .inr (lower w hw u huW h hua)
    · have := le_sup (f := id) huW
      rw [id] at this
      exact .inl (ih _ (by omega) u rfl huW hua)

omit [CharZero K] in
/-- **The paired square.**  If every row of `Z` has zero sum on the measured class and
`Z(J,t) + Z(t,J) = 0` at every cell but possibly one diagonal cell, it vanishes at that cell too:
the sum over the whole square restores the missing equation. -/
theorem paired_square_missing_cell {ι : Type*} {S : Finset ι} {Z : ι → ι → K}
    {J₀ : ι} (hJ₀ : J₀ ∈ S) (rows : ∀ J ∈ S, ∑ t ∈ S, Z J t = 0)
    (sym : ∀ J ∈ S, ∀ t ∈ S, ¬(J = J₀ ∧ t = J₀) → Z J t + Z t J = 0) :
    Z J₀ J₀ + Z J₀ J₀ = 0 := by
  classical
  have total : ∑ J ∈ S, ∑ t ∈ S, (Z J t + Z t J) = 0 := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun J t => Z t J), sum_eq_zero rows, add_zero]
  rw [sum_eq_single J₀, sum_eq_single J₀] at total
  · exact total
  · exact fun t ht hne => sym J₀ hJ₀ t ht fun h => hne h.2
  · exact fun h => (h hJ₀).elim
  · exact fun J hJ hne => sum_eq_zero fun t ht => sym J hJ t ht fun h => hne h.1
  · exact fun h => (h hJ₀).elim

/-- The hypotheses of `separate_grades` hold together with a nonzero coefficient and a list that
is not constant. -/
theorem separate_grades_nonvacuous :
    ∃ (a : ℕ → ℚ) (σ : ℕ → ZMod 4) (P : ℕ → ZMod 4 → ℚ),
      (∀ h : ZMod 4, ∑ w ∈ range 2, a w * (P w (h + σ w) - P w h) = 0) ∧
      (∀ w ∈ range 2, ∀ w' ∈ range 2, w' < w → a w' ≠ 0 → ∀ h, P w' (h + σ w) = P w' h) ∧
      a 1 ≠ 0 ∧ P 1 0 ≠ P 1 1 := by
  refine ⟨fun _ => 1, fun _ => 2, fun _ h => if h = 0 ∨ h = 2 then 1 else 0, ?_, ?_,
    one_ne_zero, ?_⟩
  · have per : ∀ h : ZMod 4, (h + 2 = 0 ∨ h + 2 = 2) ↔ (h = 0 ∨ h = 2) := by decide
    intro h
    refine sum_eq_zero fun w _ => ?_
    simp only [per, sub_self, mul_zero]
  · have per : ∀ h : ZMod 4, (h + 2 = 0 ∨ h + 2 = 2) ↔ (h = 0 ∨ h = 2) := by decide
    intro _ _ _ _ _ _ h
    simp only [per]
  · simp only [true_or, ite_true]
    rw [ite_eq_right (by decide)]
    exact one_ne_zero

end SkewExistenceAyb.LastCol
