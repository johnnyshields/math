/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2TwoStarts
import SkewRestorationClock.Operators.Tied2OtherGen2

/-!
# `OtherColorStartsPos` on the boards of `twoChart`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): for every board whose flags are those of the plain or the turned board of
`twoProfile`, the start indicators of every color of span `2` at the head `1` and at the head `0` agree at
the local positions `1, ..., 5`, in the plain and in the turned reading (`startsColor_pair_iff`,
`two_pairs`).  So `OtherColorStartsPos` holds at `twoChart` for the color of either signature.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem two_revFlags_plain : revFlags 17 twoFlagsPlain = twoFlagsTurn := by
  unfold revFlags twoFlagsPlain twoFlagsTurn; decide +kernel

theorem two_revFlags_turn : revFlags 17 twoFlagsTurn = twoFlagsPlain := by
  unfold revFlags twoFlagsPlain twoFlagsTurn; decide +kernel

theorem otherPos_of_flags {m : ℕ} (hm17 : m = 17) {CF IF CH IH : Finset (Fin (m + 1))}
    {eF : CF ≃ IF} {eH : CH ≃ IH}
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) ≤ ((eH c : Fin (m + 1)) : ℕ))
    (hflag : boardFlags eH = twoFlagsPlain ∨ boardFlags eH = twoFlagsTurn) (s : Lambda) :
    OtherColorStartsPos eF eH s 6 5 2 2 := by
  subst hm17
  intro t' h1 h2 E hE hass hsrc l hl0 hl
  have ht' : t' = 1 := by omega
  subst ht'
  have hCS : ColorSpan E.s 2 := by
    rcases hsrc with h | h
    · have := colorSpan_of_pole heF hwF E h
      rwa [hE] at this
    · have := colorSpan_of_pole (turnPair_mono eF heF) (turnPair_weak eF hwF) E h
      rwa [hE] at this
  have hs := E.hirr.prime
  have hl1 : 1 ≤ l := by omega
  have hflagT : boardFlags (turnPair eH) = twoFlagsPlain ∨ boardFlags (turnPair eH) = twoFlagsTurn := by
    rw [boardFlags_turn]
    rcases hflag with h | h
    · rw [h, two_revFlags_plain]; exact Or.inr rfl
    · rw [h, two_revFlags_turn]; exact Or.inl rfl
  constructor
  · simp only [startInd, one_mul, zero_mul, zero_add]
    exact if_congr (startsColor_pair_iff heH hwH hs hCS (by omega) (by omega)
      (two_pairs _ hflag l hl1 hl)) rfl rfl
  · simp only [startInd, one_mul, zero_mul, zero_add]
    exact if_congr (startsColor_pair_iff (turnPair_mono eH heH) (turnPair_weak eH hwH) hs hCS
      (by omega) (by omega) (two_pairs _ hflagT l hl1 hl)) rfl rfl

end SkewRestorationClock.Operators
