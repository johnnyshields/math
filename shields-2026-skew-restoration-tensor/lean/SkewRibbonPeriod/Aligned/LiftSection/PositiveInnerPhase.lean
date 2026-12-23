-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveInnerPhase.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveInnerPhase.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveInnerPhase.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveContactNonzero
import SkewRibbonPeriod.Empty.SeamWords

/-!
# The inner of a legal mark: square native system and the phase facts

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`, `lem:propagation`): for the inner
`U = η.E` of a legal nonempty mark of period `q`,

* the diagonal `q - 1` of `U` is a singleton, so the height of `U` there is one and its native
  system is square (`nativeSquare_of_legal`);
* for an ordinary-(a) mark with coincident phases `(τ, τ)`, `τ` is a column and not a row of `U`
  (`phase_mem_betaY_inner`, `phase_not_mem_betaX_inner`): the lower word of `U` has a one at `τ`
  and the upper word a zero.

Checked by `scripts/check_inner_phase.py`.

**Differs from the paper's route.**  The paper reads the singleton endpoint off the periodic
structure of the actual chain; here it is the private-diagonal fact of the mark itself, rotated.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

variable {η : MarkedInner}

/-- **The inner of a legal nonempty mark has a square native system.** -/
theorem nativeSquare_of_legal (h : η.IsLegalNonempty) {q : ℕ} (hq : (q : ℤ) = η.period) :
    NativeSquare η.E q := by
  have hw := h.width_pos
  have hwq := h.width_lt_period
  have hsp := h.span_eq
  have hq1 : 1 ≤ q := by omega
  have hc : (((q - 1 : ℕ) : ℤ)) = η.period - 1 := by omega
  have hh := height_eq_labels h.isConnectedSkew_E (k := q - 1) (by omega)
  have hsing := h.lo_pred_period_eq_hi
  have h1 : SkewGluing.height η.E (minContent η.E + ((q - 1 : ℕ) : ℤ)) = 1 := by
    unfold SkewGluing.height
    rw [hc]
    have : diagLo η.E (minContent η.E + (η.period - 1)) =
        diagHi η.E (minContent η.E + (η.period - 1)) := hsing
    omega
  rw [h1] at hh
  set P := (cellProfile η.E).2 with hP
  have hY : lowY P q = (univ.image P.zeta).filter (· ≤ ((q - 1 : ℕ) : ℤ)) := by
    ext y; simp only [lowY, mem_filter]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hX : lowX P q = (univ.image P.xi).filter (· ≤ ((q - 1 : ℕ) : ℤ)) := by
    ext x
    simp only [lowX, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hx, h0, hl⟩; exact ⟨hx, by omega⟩
    · rintro ⟨⟨i, rfl⟩, hl⟩; exact ⟨⟨i, rfl⟩, P.xi_pos i, by omega⟩
  unfold NativeSquare LowSquare
  rw [hY, hX]
  unfold SkewRibbonPeriod.height at hh
  omega

/-- The lower and upper words of the inner at a coincident phase of an ordinary-(a) mark:
`wordA U τ = 1` and `wordB U τ = 0`. -/
theorem words_at_phase (h : η.IsLegalNonempty) (hc : η.case = .a) {τ : ℤ}
    (hph : η.IsPhases τ τ) :
    wordA η.E τ = 1 ∧ wordB η.E τ = 0 := by
  obtain ⟨hs1, hs2, ht1, ht2, hS, hT⟩ := hph
  have hq := h.width_lt_period
  have hw := h.width_pos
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
  have e2 : minContent η.E + τ - 1 = minContent η.E + (τ - 1) := by ring
  rw [e2]
  change η.lo (τ - 1) - η.lo τ = 1 ∧ η.hi (τ - 1) - η.hi τ = 0
  unfold dLo dHi at *
  omega

/-- A coincident phase of an ordinary-(a) mark is a column of the inner. -/
theorem phase_mem_betaY_inner (h : η.IsLegalNonempty) (hc : η.case = .a) {τ : ℤ}
    (hph : η.IsPhases τ τ) : τ ∈ betaY η.E := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  have hsp := h.span_eq
  have hw' := words_at_phase h hc hph
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := hph
  unfold betaY
  rw [mem_zeta_iff_word h.isConnectedSkew_E]
  exact Or.inr ⟨hs1, by omega, hw'.1⟩

/-- A coincident phase of an ordinary-(a) mark is not a row of the inner. -/
theorem phase_not_mem_betaX_inner (h : η.IsLegalNonempty) (hc : η.case = .a) {τ : ℤ}
    (hph : η.IsPhases τ τ) : τ ∉ betaX η.E := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  have hsp := h.span_eq
  have hw' := words_at_phase h hc hph
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := hph
  unfold betaX
  rw [mem_xi_iff_word h.isConnectedSkew_E]
  rintro (h1 | ⟨-, -, h3⟩)
  · omega
  · rw [hw'.2] at h3; exact absurd h3 (by norm_num)

end SkewRibbonPeriod
