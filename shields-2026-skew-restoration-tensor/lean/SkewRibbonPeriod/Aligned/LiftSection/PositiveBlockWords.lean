-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockWords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockWords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockWords.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveInnerPhase

/-!
# The upper contact row of the inner at a coincident phase

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`).

For an ordinary-(a) mark with coincident phases `(τ, τ)`, the row `q + τ` is a row and not a column
of the inner `U = η.E`: the upper word has a one at `q + τ` and the lower word a zero, the mirror
image of `phase_mem_betaY_inner` and `phase_not_mem_betaX_inner` at the lower end.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

variable {η : MarkedInner}

theorem words_at_upper_phase (h : η.IsLegalNonempty) (hc : η.case = .a) {τ : ℤ}
    (hph : η.IsPhases τ τ) :
    wordA η.E (τ + η.period) = 0 ∧ wordB η.E (τ + η.period) = 1 := by
  have hw := h.width_pos
  have hwq := h.width_lt_period
  obtain ⟨hs1, hs2, ht1, ht2, hS, hT⟩ := hph
  have s1 := h.sides_a hc (a := τ) (by omega) (by omega)
  have s0 := h.sides_a hc (a := τ - 1) (by omega) (by omega)
  have l1 := (hS τ (by omega) (by omega)).2 le_rfl
  have l0 : ¬ η.TailLower (τ - 1) := fun hh => by
    have := (hS (τ - 1) (by omega) (by omega)).1 hh
    omega
  have u1 : ¬ η.TailUpper τ := fun hh => by
    have := (hT τ (by omega) (by omega)).1 hh
    omega
  have u0 := (hT (τ - 1) (by omega) (by omega)).2 (by omega)
  unfold TailLower at l1 l0
  unfold TailUpper at u1 u0
  have a1 := h.bit_lo (a := τ) (by omega) (by omega)
  have a2 := h.bit_lo (a := τ + η.period) (by omega) (by omega)
  have b1 := h.bit_hi (a := τ) (by omega) (by omega)
  have b2 := h.bit_hi (a := τ + η.period) (by omega) (by omega)
  have e1 : τ + η.period - 1 = τ - 1 + η.period := by ring
  rw [e1] at a2 b2
  unfold wordA wordB bitA bitB
  have e2 : minContent η.E + (τ + η.period) - 1 = minContent η.E + (τ - 1 + η.period) := by ring
  rw [e2]
  change η.lo (τ - 1 + η.period) - η.lo (τ + η.period) = 0 ∧
    η.hi (τ - 1 + η.period) - η.hi (τ + η.period) = 1
  unfold dLo dHi at *
  omega

end SkewRibbonPeriod
