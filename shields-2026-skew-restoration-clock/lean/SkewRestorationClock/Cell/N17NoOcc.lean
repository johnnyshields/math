/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.PairN17
import SkewRestorationClock.Cell.Pair20

/-!
# The `N = 17` pair has no component of span `p + w`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:windows`, `eq:free-first`).

The proper flags of `n17Mate` and of `n17Partner` (`p = 3`, `w = 2`, span `17`) have no positive
component of span `5 = p + w` (`n17Mate_no_span5`, `n17Partner_no_span5`; their components have
spans `1` and `2`).  Hence there is no `ProfileOcc` of a prime of span `5` on either profile
(`n17Mate_no_profileOcc`, `n17Partner_no_profileOcc`), and the border data `FreeFirstBorderDataAt`
of a cell prime does not apply there.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Grid

/-- The proper flags of the mate. -/
def n17MateFlags : Finset ℕ × Finset ℕ :=
  ({2, 3, 5, 6, 8, 11, 12, 14, 15}, {1, 3, 4, 6, 7, 9, 12, 13, 15})

/-- The proper flags of the partner. -/
def n17PartnerFlags : Finset ℕ × Finset ℕ :=
  ({2, 3, 5, 8, 9, 11, 12, 14, 15}, {1, 3, 4, 6, 9, 10, 12, 13, 15})

theorem n17Mate_flags : (profRows n17Mate, profCols n17Mate) = n17MateFlags := by
  rw [n17Mate_rows, n17Mate_cols]; rfl

theorem n17Partner_flags : (profRows n17Partner, profCols n17Partner) = n17PartnerFlags := by
  rw [n17Partner_rows, n17Partner_cols]; rfl

theorem n17MateFlags_hAt_zero (k : ℕ) (hk : 16 ≤ k) : hAt n17MateFlags k = 0 := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [hAt_succ, ih, step]
    have h1 : k ∉ n17MateFlags.1 := by
      simp only [n17MateFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    have h2 : k ∉ n17MateFlags.2 := by
      simp only [n17MateFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    simp [h1, h2]

theorem n17PartnerFlags_hAt_zero (k : ℕ) (hk : 16 ≤ k) : hAt n17PartnerFlags k = 0 := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [hAt_succ, ih, step]
    have h1 : k ∉ n17PartnerFlags.1 := by
      simp only [n17PartnerFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    have h2 : k ∉ n17PartnerFlags.2 := by
      simp only [n17PartnerFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    simp [h1, h2]

/-- **No positive component of span `5` in the mate.** -/
theorem n17Mate_no_span5 (a : ℕ)
    (h : IsPosComp (profRows n17Mate, profCols n17Mate) a (a + 5)) : False := by
  rw [n17Mate_flags, isPosComp_iff_bdd] at h
  have key : ∀ a < 17, (a < a + 5 ∧ hAt n17MateFlags a = 0 ∧
      (∀ j < a + 5, a ≤ j → 0 < hAt n17MateFlags (j + 1)) ∧ hAt n17MateFlags (a + 5 + 1) = 0) →
      False := by decide +kernel
  by_cases hlt : a < 17
  · exact key a hlt h
  · push Not at hlt
    have := h.2.2.1 a (by omega) (le_refl a)
    rw [n17MateFlags_hAt_zero (a + 1) (by omega)] at this
    exact lt_irrefl _ this

/-- **No positive component of span `5` in the partner.** -/
theorem n17Partner_no_span5 (a : ℕ)
    (h : IsPosComp (profRows n17Partner, profCols n17Partner) a (a + 5)) : False := by
  rw [n17Partner_flags, isPosComp_iff_bdd] at h
  have key : ∀ a < 17, (a < a + 5 ∧ hAt n17PartnerFlags a = 0 ∧
      (∀ j < a + 5, a ≤ j → 0 < hAt n17PartnerFlags (j + 1)) ∧
      hAt n17PartnerFlags (a + 5 + 1) = 0) → False := by decide +kernel
  by_cases hlt : a < 17
  · exact key a hlt h
  · push Not at hlt
    have := h.2.2.1 a (by omega) (le_refl a)
    rw [n17PartnerFlags_hAt_zero (a + 1) (by omega)] at this
    exact lt_irrefl _ this

/-- **No `ProfileOcc` of span `5` on the mate.** -/
theorem n17Mate_no_profileOcc (f : Lambda) : IsEmpty (ProfileOcc n17Mate f 5) :=
  ⟨fun O => by
    have hc := O.flags.comp 0 O.r_pos
    rw [O.e_eq 0 O.r_pos] at hc
    exact n17Mate_no_span5 _ hc⟩

/-- **No `ProfileOcc` of span `5` on the partner.** -/
theorem n17Partner_no_profileOcc (f : Lambda) : IsEmpty (ProfileOcc n17Partner f 5) :=
  ⟨fun O => by
    have hc := O.flags.comp 0 O.r_pos
    rw [O.e_eq 0 O.r_pos] at hc
    exact n17Partner_no_span5 _ hc⟩

end SkewRestorationClock.Cell
