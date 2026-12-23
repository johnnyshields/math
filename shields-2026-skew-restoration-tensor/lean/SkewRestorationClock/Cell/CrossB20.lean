/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CrossB20.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.CrossFree
import SkewRestorationClock.Cell.AdmissionWindows
import SkewRestorationClock.Cell.PairN20bOcc
import SkewRestorationClock.Cell.FreeStopB20Chart

/-!
# `freeHeadCuts_of_cells` at the `N = 20`b pair: every hypothesis discharged

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`: "Free heads have their two actual cuts") at the chart source `b20Partner` (outer
`b20ChartP`, `p = 3`, `w = 2`, `M = 6`) and its Schur mate `b20Mate`, whose only large positive
component is the cell `[9, 14]`, a translate of `b20Cell`.

`b20Cell_windowsAgree`, `b20Mate_cells_unique`, `b20_Kwin` discharge the window, cell and flag
hypotheses of the setting; `b20_freeHeadCuts_of_cells` is `freeHeadCuts_of_cells` at the pair, a
witness that the hypotheses of the general statement are satisfiable.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Windows

/-- **The windows of the cell `[9, 14]` agree with those of the mate.** -/
theorem b20Cell_windowsAgree : WindowsAgree 3 b20Cell.cells b20Mate.cells := by
  obtain ⟨S, hW⟩ := b20_windows
  have hr := S.O₂.r_pos
  have hWA := hW 1 hr
  have hcell : S.cellOf 1 = (compProfile (S.O₂.flags.comp 0 hr)).cells := by
    simp [Windows.Setting.cellOf, hr]
  rw [hcell] at hWA
  have h9 : S.O₂.a 1 = 9 := by
    have hc := S.O₂.flags.comp 0 hr
    rw [S.O₂.e_eq 0 hr] at hc
    exact b20Mate_span5 _ hc
  have key : ∀ (a e : ℕ) (h : Ribbon.IsPosComp (profRows b20Mate, profCols b20Mate) a e), a = 9 →
      e = 14 → WindowsAgree 3 (compProfile h).cells b20Mate.cells →
      WindowsAgree 3 b20Cell.cells b20Mate.cells := by
    intro a e h ha he hw
    subst ha; subst he
    exact hw
  have he14 : S.O₂.e 0 = 14 := by rw [S.O₂.e_eq 0 hr, h9]
  exact key _ _ (S.O₂.flags.comp 0 hr) h9 he14 hWA

/-- **Every positive component of span at least `3` of the mate is a cell.** -/
theorem b20Mate_cells_unique (A B : ℕ)
    (h : IsPosComp (profRows b20Mate, profCols b20Mate) A B) (hl : 3 ≤ B - A) :
    B = A + (3 + 2) := by
  rw [b20Mate_flags, isPosComp_iff_bdd] at h
  have hA : A < 21 := by
    by_contra hge
    push Not at hge
    have := h.2.2.1 A (by omega) (le_refl A)
    rw [b20MateFlags_hAt_zero (A + 1) (by omega)] at this
    exact lt_irrefl _ this
  have hB : B < 21 := by
    by_contra hge
    push Not at hge
    have := h.2.2.1 (B - 1) (by omega) (by omega)
    rw [show B - 1 + 1 = B by omega, b20MateFlags_hAt_zero B (by omega)] at this
    exact lt_irrefl _ this
  have key : ∀ A < 21, ∀ B < 21, (A < B ∧ hAt b20MateFlags A = 0 ∧
      (∀ j < B, A ≤ j → 0 < hAt b20MateFlags (j + 1)) ∧ hAt b20MateFlags (B + 1) = 0) →
      3 ≤ B - A → B = A + (3 + 2) := by decide +kernel
  exact key A hA B hB h hl

/-- The flags of the profile of a positive component. -/
theorem compProfile_flags_iff {n : ℕ} (PF : Profile n) {a b : ℕ}
    (h : IsPosComp (profRows PF, profCols PF) a b) :
    (∀ x, x < b - a → (x ∈ profRows (compProfile h) ↔ a + x ∈ profRows PF)) ∧
    (∀ x, x < b - a → (x ∈ profCols (compProfile h) ↔ x ≠ 0 ∧ a + x ∈ profCols PF)) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := properRow_iff h ⟨x, by rw [span_compProfile h]; omega⟩
    rw [mem_profRows_iff, mem_compSet_iff] at *
    constructor
    · rintro ⟨j, hj'⟩
      have := (h1.1 ⟨j, Fin.ext hj'⟩).1
      exact this.1
    · intro hh
      obtain ⟨j, hj'⟩ := h1.2 ⟨⟨hh, by simp only; omega⟩, by simp only; omega⟩
      exact ⟨j, by rw [hj']⟩
  · have h1 := properCol_iff h ⟨x, by rw [span_compProfile h]; omega⟩
    rw [mem_profCols_iff, mem_compSet_iff] at *
    constructor
    · rintro ⟨j, hj'⟩
      have := h1.1 ⟨j, Fin.ext hj'⟩
      exact ⟨this.2, this.1.1⟩
    · rintro ⟨h3, hh⟩
      obtain ⟨j, hj'⟩ := h1.2 ⟨⟨hh, by simp only; omega⟩, h3⟩
      exact ⟨j, by rw [hj']⟩

/-- **The flags of the cell `b20Cell` are those of the mate at the component `[9, 14]`.** -/
theorem b20_Kwin : ∀ g, IsPosComp (profRows b20Mate, profCols b20Mate) g (g + (3 + 2)) →
    (∀ x, 1 ≤ x → x ≤ 3 + 2 → (g + x ∈ profCols b20Mate ↔ x ∈ profCols b20Cell)) ∧
      (∀ x, x < 3 + 2 → (g + x ∈ profRows b20Mate ↔ x ∈ profRows b20Cell)) := by
  intro g hg
  have hg9 : g = 9 := b20Mate_span5 g hg
  subst hg9
  obtain ⟨hR, hC⟩ := compProfile_flags_iff b20Mate b20Mate_comp
  refine ⟨fun x h1 h2 => ?_, fun x hx => ?_⟩
  · rcases lt_or_eq_of_le h2 with hlt | rfl
    · have := hC x (by omega)
      change _ ↔ x ∈ profCols (compProfile b20Mate_comp)
      rw [this]
      exact ⟨fun hh => ⟨by omega, hh⟩, fun hh => hh.2⟩
    · have h5 : 5 ∉ profCols b20Cell := fun hh => by
        have := cols_lt_span b20Cell hh
        rw [b20Cell_span] at this
        omega
      have h14 : 9 + (3 + 2) ∉ profCols b20Mate := by rw [b20Mate_cols]; decide
      exact ⟨fun hh => absurd hh h14, fun hh => absurd hh h5⟩
  · exact (hR x (by omega)).symm

/-- **`freeHeadCuts_of_cells` at the `N = 20`b pair.** -/
theorem b20_freeHeadCuts_of_cells :
    FreeHeadCuts (Prof.properPaddedInverse b20Mate) 3 2 6 (CoverHead b20Mate 3 2) := by
  obtain ⟨hini, hterm⟩ := hini_hterm_of_windowsAgree b20Mate b20Cell (b := 18) (p := 3) (w := 2)
    (by norm_num) (by norm_num) (by rw [b20Mate_span]) (by rw [b20Cell_span]) b20Cell_windowsAgree
  have hsp : Prof.span b20Mate = 20 := b20Mate_span
  exact freeHeadCuts_of_cells b20Cell b20Schur.symm b20ChartP_proper.1 b20Partner_chartOf
    b20ChartP_proper.2 b20ChartP_width' b20ChartP_span' (by rw [b20Cell_span])
    (fun j hj => hini j (by omega))
    (fun c hc => by
      have := hterm (2 - c) (by omega)
      rwa [show 18 + (2 - c) = Prof.span b20Mate - c by omega,
        show 3 + (2 - c) = 3 + 2 - c by omega] at this)
    (fun A B h hl => b20Mate_cells_unique A B h (by omega)) b20_Kwin

end SkewRestorationClock.Cell
