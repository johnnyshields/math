/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2TwoSigInst
import SkewRestorationClock.Ribbon.ColorSpan
import SkewRestorationClock.Operators.Tied2PoleUnique

/-!
# Starts of the colors of span `2` on the boards of `twoChart`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): the equality of the start indicators at the heads `1` and `0` of the
board of `twoProfile` (and of its turn) at the local positions `1, ..., 5` for every color of span `2`.

`startsColor_pair_iff`: for a color of span `2`, two positions `x`, `y` have the same start status when
neither opens a positive component of length `2`, or both do with equal local flags.  The two flag sets
are those of the plain board (rows `{2, 5, 7, 8, 11, 13, 14, 15}`, columns `{1, 3, 6, 7, 9, 12, 13, 15}`)
and of the turned board; the pairs `(6 + l, l)` satisfy the criterion for `l = 1, ..., 5` (at `l = 3` the
components `[9, 11]` and `[3, 5]` have the same local flags).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem isPosComp_two_iff (F : Flags) (a : ℕ) :
    IsPosComp F a (a + 2) ↔ hAt F a = 0 ∧ 0 < hAt F (a + 1) ∧ 0 < hAt F (a + 2) ∧
      hAt F (a + 3) = 0 := by
  unfold IsPosComp
  constructor
  · rintro ⟨-, h0, hpos, h3⟩
    exact ⟨h0, hpos a le_rfl (by omega), hpos (a + 1) (by omega) (by omega), h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨by omega, h0, ?_, h3⟩
    intro j hj1 hj2
    have : j = a ∨ j = a + 1 := by omega
    rcases this with rfl | rfl
    · exact h1
    · exact h2

open Classical in
/-- **Two positions have the same start status for a color of span `2`** when neither starts a positive
component of length `2`, or both do with equal local flags. -/
theorem startsColor_pair_iff {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda}
    (hs : Prime s) (hCS : ColorSpan s 2) {x y : ℕ} (hx : x < m + 1) (hy : y < m + 1)
    (h : (¬ IsPosComp (boardFlags e) x (x + 2) ∧ ¬ IsPosComp (boardFlags e) y (y + 2)) ∨
      (IsPosComp (boardFlags e) x (x + 2) ∧ IsPosComp (boardFlags e) y (y + 2) ∧
        localFlags (boardFlags e) x (x + 2) = localFlags (boardFlags e) y (y + 2))) :
    x ∈ startsColor e s ↔ y ∈ startsColor e s := by
  rw [startsColor_eq_startsOf_span he hweak hs hCS]
  unfold startsOf
  simp only [Finset.mem_filter, Finset.mem_range]
  have key : ∀ z : ℕ, (∃ b, IsPosComp (boardFlags e) z b ∧
      spanColor s (localFlags (boardFlags e) z b) = (2, true)) ↔
      (IsPosComp (boardFlags e) z (z + 2) ∧ FlagColor s (localFlags (boardFlags e) z (z + 2))) := by
    intro z
    constructor
    · rintro ⟨b, hb, hc⟩
      have h2 := spanOf_localFlags hb
      simp only [spanColor, Prod.mk.injEq] at hc
      have hbz : b = z + 2 := by
        have := hb.1
        omega
      subst hbz
      exact ⟨hb, by simpa using hc.2⟩
    · rintro ⟨hb, hc⟩
      refine ⟨z + 2, hb, ?_⟩
      have h2 := spanOf_localFlags hb
      simp only [spanColor, Prod.mk.injEq]
      exact ⟨by omega, by simpa using hc⟩
  rw [and_iff_right hx, and_iff_right hy, key, key]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · constructor
    · exact fun h => absurd h.1 h1
    · exact fun h => absurd h.1 h2
  · rw [h3]
    exact ⟨fun h => ⟨h2, h.2⟩, fun h => ⟨h1, h.2⟩⟩

/-- The flags of the plain board of `twoProfile`: rows and columns. -/
def twoFlagsPlain : Flags :=
  (({2, 5, 7, 8, 11, 13, 14, 15} : Finset ℕ), ({1, 3, 6, 7, 9, 12, 13, 15} : Finset ℕ))

/-- The flags of the turned board of `twoProfile`. -/
def twoFlagsTurn : Flags :=
  (({16, 14, 11, 10, 8, 5, 4, 2} : Finset ℕ), ({15, 12, 10, 9, 6, 4, 3, 2} : Finset ℕ))

theorem two_pairs (F : Flags) (hF : F = twoFlagsPlain ∨ F = twoFlagsTurn) (l : ℕ) (h1 : 1 ≤ l)
    (h5 : l ≤ 5) :
    (¬ IsPosComp F (6 + l) (6 + l + 2) ∧ ¬ IsPosComp F l (l + 2)) ∨
      (IsPosComp F (6 + l) (6 + l + 2) ∧ IsPosComp F l (l + 2) ∧
        localFlags F (6 + l) (6 + l + 2) = localFlags F l (l + 2)) := by
  simp only [isPosComp_two_iff]
  rcases hF with rfl | rfl <;> interval_cases l <;>
    first
    | (left; decide +kernel)
    | (right; refine ⟨?_, ?_, ?_⟩ <;> decide +kernel)

end SkewRestorationClock.Operators
