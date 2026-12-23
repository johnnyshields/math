/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/NeutralGen.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.NeutralCount

/-!
# The neutral head against the initial head, for every alteration point

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:suffix`): "From `I` to either neutral head one restores column 0
and either adds a row at `a` or removes a column at `a`.  At `a = 0` this prepends a unit or
changes nothing.  At `a > 0` ...".

For `Alt` flags of the initial head `eI` and the neutral head `eN` with column `0` not selected in
`eI`, the suffix statement `neutral_suffix_lists_gen` and the count statement `neutral_count_gen`
hold with no hypothesis on the column and row `0` of `eN`: at `a ≥ 1` they follow (`alt_pos_zero`)
from the case with column `0` selected and row `0` not selected in `eN`, and at `a = 0` the starts
of the two boards agree (`startsColor_eq_of_alt_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

open Classical in
/-- **`eq:suffix` for the head boards, every alteration point.** -/
theorem neutral_suffix_lists_gen {w : ℕ} {CI II CN IN : Finset (Fin (w + 1))} (eI : CI ≃ II)
    (eN : CN ≃ IN)
    (heI : ∀ c d : CI, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eI c : Fin (w + 1)) : ℕ) < ((eI d : Fin (w + 1)) : ℕ))
    (hwI : ∀ c : CI, ((c : Fin (w + 1)) : ℕ) ≤ ((eI c : Fin (w + 1)) : ℕ))
    (heN : ∀ c d : CN, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eN c : Fin (w + 1)) : ℕ) < ((eN d : Fin (w + 1)) : ℕ))
    (hwN : ∀ c : CN, ((c : Fin (w + 1)) : ℕ) ≤ ((eN c : Fin (w + 1)) : ℕ))
    {s₀ : Lambda} {σ : ℕ} (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) {a : ℕ}
    (halt : Alt (boardFlags eI) (boardFlags eN) a) (h0I : (0 : Fin (w + 1)) ∉ CI) :
    ∀ l : ℕ, 1 ≤ l → l ≤ ((startsColor eI s₀).sort (· ≤ ·)).length →
      ((startsColor eI s₀).sort (· ≤ ·)).length <
        ((startsColor eN s₀).sort (· ≤ ·)).length + l →
      ((startsColor eI s₀).sort (· ≤ ·))[l - 1]? =
        ((startsColor eN s₀).sort (· ≤ ·))[((startsColor eN s₀).sort (· ≤ ·)).length + l -
          ((startsColor eI s₀).sort (· ≤ ·)).length - 1]? := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · intro l hl1 hl2 hl3
    rw [startsColor_eq_of_alt_zero heI hwI heN hwN hs₀ hCS halt h0I]
    have : ((startsColor eI s₀).sort (· ≤ ·)).length + l -
        ((startsColor eI s₀).sort (· ≤ ·)).length - 1 = l - 1 := by omega
    rw [this]
  · obtain ⟨h0N, h0NI⟩ := alt_pos_zero hwI hwN ha halt h0I
    exact neutral_suffix_lists eI eN heI hwI heN hwN hs₀ hCS halt h0I h0N h0NI

open Classical in
/-- **The count of starts in the neutral head, every alteration point.** -/
theorem neutral_count_gen {w : ℕ} {CI II CN IN : Finset (Fin (w + 1))} (eI : CI ≃ II)
    (eN : CN ≃ IN)
    (heI : ∀ c d : CI, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eI c : Fin (w + 1)) : ℕ) < ((eI d : Fin (w + 1)) : ℕ))
    (hwI : ∀ c : CI, ((c : Fin (w + 1)) : ℕ) ≤ ((eI c : Fin (w + 1)) : ℕ))
    (heN : ∀ c d : CN, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eN c : Fin (w + 1)) : ℕ) < ((eN d : Fin (w + 1)) : ℕ))
    (hwN : ∀ c : CN, ((c : Fin (w + 1)) : ℕ) ≤ ((eN c : Fin (w + 1)) : ℕ))
    {s₀ : Lambda} {σ : ℕ} (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) {a : ℕ}
    (halt : Alt (boardFlags eI) (boardFlags eN) a) (h0I : (0 : Fin (w + 1)) ∉ CI) :
    (startsColor eN s₀).card ≤ (startsColor eI s₀).card ∨
      ((startsColor eN s₀).card = (startsColor eI s₀).card + 1 ∧ 0 ∈ startsColor eN s₀) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · left
    rw [startsColor_eq_of_alt_zero heI hwI heN hwN hs₀ hCS halt h0I]
  · obtain ⟨h0N, h0NI⟩ := alt_pos_zero hwI hwN ha halt h0I
    exact neutral_count eI eN heI hwI heN hwN hs₀ hCS halt h0I h0N h0NI

end SkewRestorationClock.Ribbon
