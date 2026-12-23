/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinChild.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinInv

/-!
# The windows of the eliminated board are the windows of the components

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`, `lem:windows`): the child `i + 1` is the window `[a (i + 1), e i]` of the eliminated
board `Q`, the proper board without the closing rows `e j` and the opening columns `a (j + 1)`.
Positive components of one flag pair are disjoint (`posComp_lt_of_lt`), so the window of `Q` in
the component `i` has the rows of `Pr` in `[a (i + 1), e i)` and the columns of `Pc` in
`(a (i + 1), e i]` (`window_Qr_iff`, `window_Qc_iff`).  Consequently `winInv` of that window is the
padded inverse of the connected diagram of the component, and its forward and turned inputs have
the supports of `coeff_winFwd_ne_zero_iff`, `coeff_winTurn_ne_zero_iff`
(`coeff_child_fwd_ne_zero_iff`, `coeff_child_turn_ne_zero_iff`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon Finset PowerSeries

/-- Positive components of one flag pair are disjoint: a component opening inside another does not
exist. -/
theorem posComp_lt_of_lt {F : Flags} {a b a' b' : ℕ} (h : IsPosComp F a b)
    (h' : IsPosComp F a' b') (hlt : a < a') : b < a' := by
  by_contra hb
  have h1 := h.2.2.1 (a' - 1) (by omega) (by omega)
  rw [show a' - 1 + 1 = a' by omega] at h1
  have h2 := h'.2.1
  omega

namespace OccFlags

variable {Pr Pc : Finset ℕ} {N r : ℕ} {a e : ℕ → ℕ} (D : OccFlags Pr Pc N r a e)

include D

theorem e_lt_open {i j : ℕ} (hi : i < r) (hj : j < r) (hij : j < i) : e j < a (i + 1) :=
  posComp_lt_of_lt (D.comp j hj) (D.comp i hi) (D.a_lt (by omega) (by omega))

theorem lt_e_of_lt {i j : ℕ} (hi : i < r) (hj : j < r) (hij : i < j) : e i < a (j + 1) :=
  posComp_lt_of_lt (D.comp i hi) (D.comp j hj) (D.a_lt (by omega) (by omega))

theorem a_lt_e {j : ℕ} (hj : j < r) : a (j + 1) < e j := (D.comp j hj).1

/-- The rows of the eliminated board in the window of the component `i`. -/
theorem window_Qr_iff {i : ℕ} (hi : i < r) (x : ℕ) :
    x ∈ window (OccFlags.Qr Pr r e) (a (i + 1)) (e i + 1) ↔
      x ∈ Pr ∧ a (i + 1) ≤ x ∧ x < e i := by
  simp only [window, above, OccFlags.Qr, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image,
    Finset.mem_range, not_exists, not_and]
  constructor
  · rintro ⟨⟨⟨hx, hn⟩, h1⟩, h2⟩
    have := hn i hi
    exact ⟨hx, h1, by omega⟩
  · rintro ⟨hx, h1, h2⟩
    refine ⟨⟨⟨hx, fun j hj hje => ?_⟩, h1⟩, by omega⟩
    rcases lt_trichotomy j i with hl | rfl | hg
    · have := D.e_lt_open hi hj hl; omega
    · omega
    · have := D.lt_e_of_lt hi hj hg
      have := D.a_lt_e hj
      omega

/-- The columns of the eliminated board in the window of the component `i`. -/
theorem window_Qc_iff {i : ℕ} (hi : i < r) (x : ℕ) :
    x ∈ window (OccFlags.Qc Pc r a) (a (i + 1)) (e i + 1) ↔
      x ∈ Pc ∧ a (i + 1) < x ∧ x ≤ e i := by
  simp only [window, above, OccFlags.Qc, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image,
    Finset.mem_range, not_exists, not_and]
  constructor
  · rintro ⟨⟨⟨hx, hn⟩, h1⟩, h2⟩
    have := hn i hi
    exact ⟨hx, by omega, by omega⟩
  · rintro ⟨hx, h1, h2⟩
    refine ⟨⟨⟨hx, fun j hj hje => ?_⟩, by omega⟩, by omega⟩
    rcases lt_trichotomy j i with hl | rfl | hg
    · have := D.a_lt (show j + 1 < i + 1 by omega) (by omega); omega
    · omega
    · have := D.lt_e_of_lt hi hj hg; omega

end OccFlags

section Child

variable {Pr Pc : Finset ℕ} {N r : ℕ} {a e : ℕ → ℕ} (D : OccFlags Pr Pc N r a e)

include D

/-- The forward input of the window of the component `i`. -/
theorem winFwd_child_eq {s i : ℕ} (hi : i < r) (hs : e i = a (i + 1) + s) :
    winFwd s (a (i + 1)) (window (OccFlags.Qr Pr r e) (a (i + 1)) (e i + 1))
        (window (OccFlags.Qc Pc r a) (a (i + 1)) (e i + 1)) =
      unitU (Prof.span (compProfile (D.comp i hi)))
        (Prof.properPaddedInverse (compProfile (D.comp i hi))) jtSeries := by
  have : s = e i - a (i + 1) := by omega
  rw [this]
  exact winFwd_eq (D.comp i hi) _ _ (D.window_Qr_iff hi) (D.window_Qc_iff hi)

/-- The turned input of the window of the component `i`. -/
theorem winTurn_child_eq {s i : ℕ} (hi : i < r) (hs : e i = a (i + 1) + s) :
    winTurn s (a (i + 1)) (window (OccFlags.Qr Pr r e) (a (i + 1)) (e i + 1))
        (window (OccFlags.Qc Pc r a) (a (i + 1)) (e i + 1)) =
      unitU (Prof.span (compProfile (D.comp i hi)).rotate)
        (Prof.properPaddedInverse (compProfile (D.comp i hi)).rotate) jtSeries := by
  have : s = e i - a (i + 1) := by omega
  rw [this]
  exact winTurn_eq (D.comp i hi) _ _ (D.window_Qr_iff hi) (D.window_Qc_iff hi)

/-- **Support of the forward input of the child `i + 1`.** -/
theorem coeff_child_fwd_ne_zero_iff {s i : ℕ} (hi : i < r) (hs : e i = a (i + 1) + s) {j : ℕ}
    (hj0 : 0 < j) (hjs : j ≤ s) :
    coeff j (winFwd s (a (i + 1)) (window (OccFlags.Qr Pr r e) (a (i + 1)) (e i + 1))
        (window (OccFlags.Qc Pc r a) (a (i + 1)) (e i + 1))) ≠ 0 ↔ a (i + 1) + j ∈ Pc := by
  have : s = e i - a (i + 1) := by omega
  rw [this]
  exact coeff_winFwd_ne_zero_iff (D.comp i hi) _ _ (D.window_Qr_iff hi) (D.window_Qc_iff hi) hj0
    (by omega)

/-- **Support of the turned input of the child `i + 1`.** -/
theorem coeff_child_turn_ne_zero_iff {s i : ℕ} (hi : i < r) (hs : e i = a (i + 1) + s) {j : ℕ}
    (hj0 : 0 < j) (hjs : j ≤ s) :
    coeff j (winTurn s (a (i + 1)) (window (OccFlags.Qr Pr r e) (a (i + 1)) (e i + 1))
        (window (OccFlags.Qc Pc r a) (a (i + 1)) (e i + 1))) ≠ 0 ↔ e i - j ∈ Pr := by
  have : s = e i - a (i + 1) := by omega
  rw [this]
  exact coeff_winTurn_ne_zero_iff (D.comp i hi) _ _ (D.window_Qr_iff hi) (D.window_Qc_iff hi) hj0
    (by omega)

end Child

end SkewRestorationClock.Windows
