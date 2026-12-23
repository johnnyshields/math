/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTurnedLoc.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionPrefix
import SkewRestorationClock.Grid.ChildLoc
import SkewRestorationClock.Cell.CopyTerminal
import SkewRestorationClock.Windows.BordersWinSettingRotate
import SkewRestorationClock.Strip.Turned
import SkewRestorationClock.Domino.InitPlain

/-!
# Regularity at the prime of the half-turned signals and of whole components

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, proof): "For a parent end the ordinary identity specializes on the regular
prefix before the first selected occurrence; no later denominator is needed."

* `locSeries_prefix_turn`: the turned input `U_{P^*}` of the proper padded inverse of a profile `P`
  with occurrences of a prime `f` has coefficients regular at `f` through degree
  `span P - e_{r-1} - 1`: the suffix form of `locSeries_prefix`, obtained from the occurrences of
  the half-turn (`ProfileOcc.rotate`) and `unitU_rotate`.
* `locSeries_diagU_prefix_turn`: the signal `diagU (ω^* ∘ A^*)` of a half-turned source end that
  is the whole chart is regular through the same degrees.
* `locSeries_diagU_comp`, `locSeries_diagU_comp_turn`: the signal of an occurrence component
  `ω ∘ A` of the source (or of the mate), and of its half-turn, is regular at `f` through every
  degree up to the span `s` of `f`, the terminal degree included (the sorted minor of the
  component is `±∂_s f`, prime to `f`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip SkewRestorationClock.Domino PowerSeries
  MvPolynomial

/-- The signal of the half-turned composite is the turned input of the composite. -/
theorem diagU_rotate_compose_turned {ω : MarkedInner} (hω : ω.IsLegal) {A : Diagram}
    (hA : IsConnectedSkew A) :
    diagU (ω.rotate.compose (rotate A)) =
      unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A))) jtSeries := by
  rw [MarkedInner.rotate_compose hA.2.1 ω, Strip.diagU_rotate (hω.isConnectedSkew_compose hA)]

/-- **The turned input of a profile is regular before the last occurrence.**  `U_{P^*}` is the
input of the proper padded inverse of the half-turn, whose first opening is `span P - e_{r-1}`. -/
theorem locSeries_prefix_turn {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (hf : Prime f)
    (O : ProfileOcc P f s) (hs : 0 < s) {d : ℕ} (hd : d < Prof.span P - O.e (O.r - 1)) :
    LocSeries f d (unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) := by
  have h := locSeries_prefix_le hf O.rotate hs (d := d) hd
  rwa [unitU_rotate] at h

/-- **The signal of a half-turned source end that is the whole chart is regular before the last
occurrence.**  `Q.cells` is a translate of `ω ∘ A`; the end is `ω^* ∘ A^*`. -/
theorem locSeries_diagU_prefix_turn {n : ℕ} {Q : Profile n} {f : Lambda} {s : ℕ} (hf : Prime f)
    (O : ProfileOcc Q f s) (hs : 0 < s) {ω : MarkedInner} (hω : ω.IsLegal) {A : Diagram}
    (hA : IsConnectedSkew A) {v : ℤ × ℤ} (hcells : Q.cells = translate v (ω.compose A)) {d : ℕ}
    (hd : d < Prof.span Q - O.e (O.r - 1)) :
    LocSeries f d (diagU (ω.rotate.compose (rotate A))) := by
  rw [diagU_rotate_compose_turned hω hA, ← turnedEnd_eq hcells]
  exact locSeries_prefix_turn hf O hs hd

/-- **The input of the board of an occurrence component is regular at `f` through its span.** -/
theorem locSeries_compProfile_unit {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (hf : Prime f)
    (O : ProfileOcc P f s) (hs : 0 < s) (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) {k : ℕ}
    (hk : k < O.r) :
    LocSeries f s (unitU (Prof.span (compProfile (O.flags.comp k hk)))
      (Prof.properPaddedInverse (compProfile (O.flags.comp k hk))) jtSeries) := by
  obtain ⟨LY, CY, IY, hY, hC, hI⟩ := child_board_sel O.mate hs hk hd (O.mate_occ_eq hk)
  have hY' : IsChildBoard O.mate k LY CY IY := ⟨hY, hC, hI⟩
  obtain ⟨hs', hLY⟩ := Cell.childBoard_eq_cell O hk hY'
  have h1 := child_locSeries hf O.mate hs hk hd (O.mate_occ_eq hk) hY'
  have hc := unitU_cast_pair hs' (Prof.properPaddedInverse (compProfile (O.flags.comp k hk)))
  rw [hLY, hc.1] at h1
  exact h1

/-- **The turned input of the board of an occurrence component is regular at `f` through its
span.** -/
theorem locSeries_compProfile_unit_turn {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ}
    (hf : Prime f) (O : ProfileOcc P f s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) {k : ℕ} (hk : k < O.r) :
    LocSeries f s (unitU (Prof.span (compProfile (O.flags.comp k hk)))
      (antiT (Prof.properPaddedInverse (compProfile (O.flags.comp k hk)))) jtSeries) := by
  obtain ⟨LY, CY, IY, hY, hC, hI⟩ := child_board_sel O.mate hs hk hd (O.mate_occ_eq hk)
  have hY' : IsChildBoard O.mate k LY CY IY := ⟨hY, hC, hI⟩
  obtain ⟨hs', hLY⟩ := Cell.childBoard_eq_cell O hk hY'
  have h1 := child_locSeries_turned hf O.mate hs hk hd (O.mate_occ_eq hk) hY'
  have hc := unitU_cast_pair hs' (Prof.properPaddedInverse (compProfile (O.flags.comp k hk)))
  rw [hLY, hc.2] at h1
  exact h1

/-- **The signal of an occurrence component `ω ∘ A` is regular at `f` through the span of `f`.** -/
theorem locSeries_diagU_comp {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (hf : Prime f)
    (O : ProfileOcc P f s) (hs : 0 < s) (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) {k : ℕ}
    (hk : k < O.r) {ω : MarkedInner} {A : Diagram} {v : ℤ × ℤ}
    (hcells : (compProfile (O.flags.comp k hk)).cells = translate v (ω.compose A)) {d : ℕ}
    (hds : d ≤ s) : LocSeries f d (diagU (ω.compose A)) := by
  have h := locSeries_compProfile_unit hf O hs hd hk
  rw [forwardEnd_eq hcells] at h
  exact fun j hj => h j (by omega)

/-- **The signal of the half-turn `ω^* ∘ A^*` of an occurrence component is regular at `f` through
the span of `f`.** -/
theorem locSeries_diagU_comp_turn {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (hf : Prime f)
    (O : ProfileOcc P f s) (hs : 0 < s) (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) {k : ℕ}
    (hk : k < O.r) {ω : MarkedInner} (hω : ω.IsLegal) {A : Diagram} (hA : IsConnectedSkew A)
    {v : ℤ × ℤ} (hcells : (compProfile (O.flags.comp k hk)).cells = translate v (ω.compose A))
    {d : ℕ} (hds : d ≤ s) : LocSeries f d (diagU (ω.rotate.compose (rotate A))) := by
  have h := locSeries_compProfile_unit_turn hf O hs hd hk
  rw [turnedEnd_eq hcells, ← diagU_rotate_compose_turned hω hA] at h
  exact fun j hj => h j (by omega)

end SkewRestorationClock.Grid
