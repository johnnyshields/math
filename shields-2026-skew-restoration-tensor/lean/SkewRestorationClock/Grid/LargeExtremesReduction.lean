/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/LargeExtremesReduction.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Grid.HsmallLayout
import SkewRestorationClock.Grid.ComponentLocalization

/-!
# `LargeExtremes` from the large positive components

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "the components of span at least `p` are the large ones, on the
intervals `[a p, (a + l) p + w]`".

By `Grid.posComp_of_projOp_ne_zero` a nonzero upper entry of the projection of the proper board
lies in a positive component of the flags of the profile; the entries of reach at least `p` then lie
in components of span at least `p`.  `LargePosComps P large p w` says that these components lie in
large intervals; this is the only statement left open (the transport theorem of the corner paper
and the coarse layout).

* `largeExtremes_projOp`: `LargeExtremes` of the reading `projOp (span P) L jtSeries`;
* `largeExtremes_projOp_antiT`: `LargeExtremes` of the turned reading, from the reflected
  statement `LargePosCompsRefl`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows

/-- Every positive component of span at least `p` lies in a large interval `[a p, (a + l) p + w]`. -/
def LargePosComps {n : ℕ} (P : Profile n) (large : ℕ → ℕ → Prop) (p w : ℕ) : Prop :=
  ∀ A B, IsPosComp (profRows P, profCols P) A B → p ≤ B - A →
    ∃ a l, large a l ∧ a * p ≤ A ∧ B ≤ (a + l) * p + w

/-- The reflection `[m - B, m - A]` of every positive component of span at least `p` lies in a large
interval (the layout of the turned reading). -/
def LargePosCompsRefl {n : ℕ} (P : Profile n) (large : ℕ → ℕ → Prop) (p w : ℕ) : Prop :=
  ∀ A B, IsPosComp (profRows P, profCols P) A B → p ≤ B - A →
    ∃ a l, large a l ∧ a * p ≤ Prof.span P - B ∧ Prof.span P - A ≤ (a + l) * p + w

/-- **`LargeExtremes` of the projection of the proper board.** -/
theorem largeExtremes_projOp {n : ℕ} (P : Profile n) {large : ℕ → ℕ → Prop} {p w : ℕ}
    (hp : 0 < p) (hL : LargePosComps P large p w) :
    LargeExtremes (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) large p w := by
  intro a₀ b₀ hne hreach
  have hab : (a₀ : ℕ) < b₀ := by omega
  obtain ⟨A, B, hAB, h1, h2⟩ := posComp_of_projOp_ne_zero P a₀ b₀ hab hne
  obtain ⟨a, l, hl, ha, hb⟩ := hL A B hAB (by omega)
  exact ⟨a, l, hl, ha.trans h1, h2.trans hb⟩

/-- **`LargeExtremes` of the projection of the turned proper board.** -/
theorem largeExtremes_projOp_antiT {n : ℕ} (P : Profile n) {large : ℕ → ℕ → Prop} {p w : ℕ}
    (hp : 0 < p) (hL : LargePosCompsRefl P large p w) :
    LargeExtremes (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
      large p w := by
  intro a₀ b₀ hne hreach
  have hab : (a₀ : ℕ) < b₀ := by omega
  obtain ⟨A, B, hAB, h1, h2⟩ := posComp_of_projOp_antiT_ne_zero P a₀ b₀ hab hne
  have hspan : B - A ≥ p := by omega
  obtain ⟨a, l, hl, ha, hb⟩ := hL A B hAB hspan
  have hB := hAB.1
  refine ⟨a, l, hl, ?_, ?_⟩
  · have := b₀.2; omega
  · have := a₀.2; omega

/-- **The large intervals of a profile**: the windows `[a p, (a + l) p + w]` that are positive
components of its flags. -/
def compLarge {n : ℕ} (P : Profile n) (p w : ℕ) : ℕ → ℕ → Prop := fun a l =>
  IsPosComp (profRows P, profCols P) (a * p) ((a + l) * p + w)

/-- **Every positive component of span at least `p` opens on the pitch grid and closes at phase
`w`** (the statement of the paper that all large intervals of `H` open on the grid and close at
phase `w`; open). -/
def LargeOnGrid {n : ℕ} (P : Profile n) (p w : ℕ) : Prop :=
  ∀ A B, IsPosComp (profRows P, profCols P) A B → p ≤ B - A →
    ∃ a l, A = a * p ∧ B = (a + l) * p + w

/-- With the large intervals the grid components, `LargePosComps` is `LargeOnGrid`. -/
theorem largePosComps_of_onGrid {n : ℕ} {P : Profile n} {p w : ℕ} (h : LargeOnGrid P p w) :
    LargePosComps P (compLarge P p w) p w := by
  intro A B hAB hspan
  obtain ⟨a, l, rfl, rfl⟩ := h A B hAB hspan
  exact ⟨a, l, hAB, le_rfl, le_rfl⟩

/-- **The cuts `hint` of the large intervals** `compLarge`: both ends of a positive component are
cuts of the proper board. -/
theorem compLarge_cuts {n : ℕ} (P : Profile n) {p w a l : ℕ} (h : compLarge P p w a l) :
    IsCut (Prof.properPaddedInverse P) (a * p) ∧
      IsCut (Prof.properPaddedInverse P) (a * p + (l * p + w + 1)) := by
  refine ⟨isCut_of_hAt P h.2.1, isCut_of_hAt P ?_⟩
  have := h.2.2.2
  rwa [show (a + l) * p + w + 1 = a * p + (l * p + w + 1) by ring] at this

end SkewRestorationClock.Grid
