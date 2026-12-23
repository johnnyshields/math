/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.AdmissionStarts
import SkewRestorationClock.Cell.TwoStartsLow
import SkewRestorationClock.Cell.FreeStopAdmit

/-!
# `prop:admission` assembled by the number of starts, with the two-start branch over the low field

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, `lem:two-starts`): "Use the derivative [...] with log input `z^p u`, `u ∈ R_0`
over the low field."

`TwoStartsCase E` in `admission_of_start_cases` asks a `StartVariation` for every driver of `R_0`
with entries in the full field.  The paper's variation is the log derivative with input `z^p u`
over the low field, and `lem_two_starts_low` concludes `π Δ_+|_{R_0} = 0` from the variations for
low-field drivers (`LowVec F u`).  `admission_of_start_cases_low` is `admission_of_start_cases` with
the two-start input replaced by the low-field variations, the form `startVariation_of_cells` and
`twoStartsLow_of_cell` supply.  Since the derivation of `StartVariation` is not tied to the heat
series, both forms of the input are equivalent to the conclusion `π Δ_+|_{R_0} = 0`
(`twoStartsCase_iff`); this module keeps the low-field form because its producers construct the
variation of the paper.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words PowerSeries Matrix

/-- **`prop:admission` by the number of starts, two-start branch over a subfield `F`.** -/
theorem admission_of_start_cases_low {n r : ℕ} (P : Profile n) (Q : Profile (r + 1)) {p w : ℕ}
    (hp : 2 ≤ p) (hw : w < p) (hconn : IsConnectedSkew Q.cells) (hspan : Prof.span Q = p + w)
    (hHw : heightB Q.cells w = 1) (hHp : heightB Q.cells (p - 1) = 1)
    (E : EndHeads LambdaField w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries))
    (hA : E.A 1 = headA (Prof.span Q) w (Prof.properPaddedInverse Q) jtSeries)
    (hT : E.T 1 = headT (Prof.span Q) w p (Prof.properPaddedInverse Q) jtSeries)
    (F : Subfield LambdaField)
    (hρF : ∀ j, rhoRow w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) j ∈ F)
    (hone : ∀ σ : ℤˣ, StartsCell P p w σ → ¬ StartsCell P p w (-σ) → OneStartCase E)
    (htwo : StartsCell P p w 1 → StartsCell P p w (-1) → ∀ u, LowVec F u →
      rhoRow w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ⬝ᵥ u = 0 →
        Nonempty (StartVariation E u))
    (hnone : ¬ StartsCell P p w 1 → ¬ StartsCell P p w (-1) → TerminalInInitial p w Q.cells) :
    AdmitsLegalMark p w Q.cells := by
  have hW : constantCoeff (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ≠ 0 := by
    have hL := Prof.isPaddedInverse_properPaddedInverse Q
    obtain ⟨hL', h0', -⟩ := Ribbon.board_antiT hL (Prof.properPadded_zero_notMem Q)
      (Prof.properPadded_last_notMem Q)
    have hH : constantCoeff (jtSeries : PowerSeries LambdaField) ≠ 0 := by
      rw [constantCoeff_jtSeries]; exact one_ne_zero
    refine constantCoeff_wOf hH ?_ ?_
    · rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 (Prof.properPadded_zero_notMem Q))]
      exact one_ne_zero
    · rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  have hop : TerminalInInitial p w Q.cells ∨
      ∀ x, rhoRow w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ⬝ᵥ x = 0 →
        InKe w ((headA (Prof.span Q) w (Prof.properPaddedInverse Q) jtSeries -
          headT (Prof.span Q) w p (Prof.properPaddedInverse Q) jtSeries) *ᵥ x) := by
    by_cases h1 : StartsCell P p w 1 <;> by_cases h2 : StartsCell P p w (-1)
    · right
      intro x hx
      have := lem_two_starts_low F hW hρF E (htwo h1 h2) x hx
      rwa [EndHeads.Δ, hA, hT] at this
    · right
      intro x hx
      obtain ⟨B, B2, ℓ, b, σ, hc, hf, hs⟩ := hone 1 h1 (by simpa using h2)
      have := one_start_plus E B B2 σ hc hf hs hx
      rwa [EndHeads.Δ, hA, hT] at this
    · right
      intro x hx
      obtain ⟨B, B2, ℓ, b, σ, hc, hf, hs⟩ := hone (-1) h2 (by simpa using h1)
      have := one_start_plus E B B2 σ hc hf hs hx
      rwa [EndHeads.Δ, hA, hT] at this
    · exact Or.inl (hnone h1 h2)
  rcases hop with h | h
  · exact admitsLegalMark_of_inclusion hconn hp hw (by rw [← hspan]; exact Prof.span_cells (P := Q))
      hHw hHp h
  · exact admitsLegalMark_of_heights Q hp hw hconn hspan hHw hHp h

end SkewRestorationClock.Cell
