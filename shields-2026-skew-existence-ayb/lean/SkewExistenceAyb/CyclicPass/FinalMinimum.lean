/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.MinWeight

/-!
# Fitted grade-zero tests at the minimum

The positive-grade descent leaves an actual three-leg equation at grade zero.  These tests
use the paired grade-zero transfer, not pointwise equality at an omitted joint cap.
-/

namespace SkewExistenceAyb.CyclicPass

open SkewExistenceAyb.Shifted

/-- The fitted physical equation, after positive-grade descent, is exactly its grade-zero
triple on any admissible private-or-literal-zero placement. -/
theorem final_grade_zero_triple {X Y : ℕ → ℕ → HField} {B p n i j k : ℕ}
    (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ B, ∀ b ≤ B, ∀ c ≤ B,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < B → Y a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ B →
      oppositeList Y B z (b + p) = oppositeList Y B z b)
    (pB : p ∣ B) (hp : 0 < p) (hs : i + j + k + n = B)
    (Ai : Admissible X B i) (Aj : Admissible X B j) (Ak : Admissible X B k)
    (hi : i = 0 ∨ ¬ p ∣ i) (hj : j = 0 ∨ ¬ p ∣ j) (hk : k = 0 ∨ ¬ p ∣ k)
    (x0 : carrierList X B n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y B 0 b)
    (step : ∀ b, b + p ≤ B → ¬ p ∣ b →
      oppositeList Y B 0 (b + p) = oppositeList Y B 0 b)
    (positive : ∀ u < n, PositiveBox X (fittedCompletion Y B p F₀) B p n u) :
    triple (carrierList X B) (fittedCompletion Y B p F₀) n n i j k = 0 := by
  let W := fittedCompletion Y B p F₀
  have pair := paired_zero_from_private skX skY pB hs x0 hi hj hk
    (fittedCompletion_private F₀ hp base step) (fittedCompletion_caps (Y := Y) F₀ pB hzero)
  have eqn : cycSum (carrierList X B) W n i j k = 0 :=
    fitted_box_equation skX pol vY hs Ai Aj Ak (fittedCompletion_agrees F₀ fitPeriod) pair
  have hmore : ∑ u ∈ Finset.range n, triple (carrierList X B) W n u i j k = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    have hu' : u < n := Finset.mem_range.mp hu
    unfold triple
    rw [positive u hu' i j Ai Aj hi hj (by omega),
      positive u hu' j k Aj Ak hj hk (by omega),
      positive u hu' k i Ak Ai hk hi (by omega)]
    ring
  have split := cycSum_split (carrierList X B) W (le_refl n) i j k
  simp only [Finset.Ico_self, Finset.sum_empty, add_zero, hmore, zero_add] at split
  exact split.symm.trans eqn

/-- At a fitted placement with two genuinely zero carrier entries, an active third carrier
forces its grade-zero list increment to vanish.  The two zeros here are carrier zeros, not
omitted values of the completed opposite list. -/
theorem final_grade_zero_increment {X : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B n i j k : ℕ}
    (eqn : triple (carrierList X B) W n n i j k = 0)
    (hj : carrierList X B n j = 0) (hk : carrierList X B n k = 0)
    (hi : carrierList X B n i ≠ 0) : W 0 j = W 0 (j + i + n) := by
  have h : carrierList X B n i * (W 0 j - W 0 (j + i + n)) = 0 := by
    simpa [triple, mv, hj, hk] using eqn
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hi)

/-- On a reflected fitted list, a genuine zero on the third carrier leg leaves the two
remaining grade-zero products in balance.  This is the form needed for a regular split. -/
theorem final_grade_zero_pair {X : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B n i j k : ℕ} (refl : Reflect W B) (hs : i + j + k + n = B)
    (eqn : triple (carrierList X B) W n n i j k = 0)
    (hk : carrierList X B n k = 0) :
    mv (carrierList X B) W n n i j + mv (carrierList X B) W n n j i = 0 := by
  have mate := mv_mate (carrierList X B) W refl (u := n) le_rfl hs
  unfold triple at eqn
  rw [mate] at eqn
  simpa [mv, hk] using eqn

end SkewExistenceAyb.CyclicPass
