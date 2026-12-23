-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockCount.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockCount.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockCount.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveBlockWords
import SkewRibbonPeriod.Aligned.LiftSection.PositiveBlockLists

/-!
# The upper block of a row probe has one more row than column

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`).

At a legal ordinary-(a) mark of period `q` with coincident phases `(τ, τ)`, the entries at least
`q` of the lists of the one-copy probe `Row_1 ∘_η E` are the entries at least `q` of the lists of
`E` itself (the row `q + τ` is a row of `E` and not a column, `words_at_upper_phase`).  Since the
native system of `E` is square below `q`, the upper list has exactly one more such entry than the
lower list (`upper_card`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

variable {η : MarkedInner}

/-- **The top block of the one-copy probe is square plus one.** -/
theorem upper_card (h : η.IsLegalNonempty) (hc : η.case = .a) {τ : ℕ} (hph : η.IsPhases τ τ) :
    ((betaX (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).filter (fun x => η.period ≤ x)).card =
      ((betaY (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).filter (fun y => η.period ≤ y)).card
        + 1 := by
  have hw := h.width_pos
  have hwq := h.width_lt_period
  have hsp := h.span_eq
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hq0 : 0 < η.period := by omega
  have sh1 := positive_listShape_rowProbe h hc hph (j := 1) le_rfl
  have hw' := words_at_upper_phase h hc hph
  have hXE : η.period + τ ∈ betaX η.E := by
    unfold betaX
    rw [mem_xi_iff_word h.isConnectedSkew_E]
    refine Or.inr ⟨by omega, by omega, ?_⟩
    rw [add_comm]; exact hw'.2
  have hYE : η.period + τ ∉ betaY η.E := by
    unfold betaY
    rw [mem_zeta_iff_word h.isConnectedSkew_E]
    rintro (h1 | ⟨-, -, h3⟩)
    · omega
    · rw [add_comm, hw'.1] at h3; exact absurd h3 (by norm_num)
  have hXF : (betaX (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).filter (fun x => η.period ≤ x) =
      (betaX η.E).filter (fun x => η.period ≤ x) := by
    ext x
    have := mem_top_X sh1 hq0 (by omega) le_rfl x
    simp only [Nat.cast_one, one_mul, sub_self, zero_mul, add_zero, mem_filter] at this ⊢
    rw [this]
    constructor
    · rintro (rfl | ⟨y, hy, -, hle, rfl⟩)
      · exact ⟨hXE, by omega⟩
      · exact ⟨hy, hle⟩
    · rintro ⟨hx, hle⟩
      by_cases hm : x % η.period = τ
      · left
        have hb := (sh1.XE x hx).2
        have : x = η.period + τ := by
          have := Int.emod_add_mul_ediv x η.period
          have hd : x / η.period = 1 := by
            have h1 : 1 ≤ x / η.period := by
              rw [Int.le_ediv_iff_mul_le hq0]; omega
            have h2 : x / η.period < 2 := by
              rw [Int.ediv_lt_iff_lt_mul hq0]; omega
            omega
          rw [hd, hm] at this; omega
        exact this
      · exact Or.inr ⟨x, hx, hm, hle, rfl⟩
  have hYF : (betaY (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).filter (fun y => η.period ≤ y) =
      (betaY η.E).filter (fun y => η.period ≤ y) := by
    ext y
    have := mem_top_Y sh1 hq0 (by omega : (τ : ℤ) < η.period) le_rfl y
    simp only [Nat.cast_one, one_mul, sub_self, zero_mul, add_zero, mem_filter] at this ⊢
    rw [this]
    constructor
    · rintro ⟨z, hz, -, hle, rfl⟩
      exact ⟨hz, hle⟩
    · rintro ⟨hy, hle⟩
      refine ⟨y, hy, fun hm => ?_, hle, rfl⟩
      have hb := (sh1.YE y hy).2
      have : y = η.period + τ := by
        have := Int.emod_add_mul_ediv y η.period
        have hd : y / η.period = 1 := by
          have h1 : 1 ≤ y / η.period := by
            rw [Int.le_ediv_iff_mul_le hq0]; omega
          have h2 : y / η.period < 2 := by
            rw [Int.ediv_lt_iff_lt_mul hq0]; omega
          omega
        rw [hd, hm] at this; omega
      exact hYE (this ▸ hy)
  rw [hXF, hYF]
  -- the lists of `E` split at `q`
  set q : ℕ := η.period.toNat with hqdef
  have hq : (q : ℤ) = η.period := by omega
  have hsq := nativeSquare_of_legal h hq
  unfold NativeSquare LowSquare at hsq
  set P := (cellProfile η.E).2 with hP
  have hXc : (betaX η.E).card = (cellProfile η.E).1 + 1 := by
    unfold betaX
    rw [card_image_of_injective _ P.xi_strictAnti.injective]; simp
  have hYc : (betaY η.E).card = (cellProfile η.E).1 + 1 := by
    unfold betaY
    rw [card_image_of_injective _ P.zeta_strictAnti.injective]; simp
  have hlx : lowX P q = (betaX η.E).filter (fun x => ¬ η.period ≤ x) := by
    ext x
    simp only [lowX, betaX, mem_filter, hP]
    constructor
    · rintro ⟨hx, -, hlt⟩; exact ⟨hx, by omega⟩
    · rintro ⟨hx, hlt⟩
      obtain ⟨i, -, hi⟩ := mem_image.1 hx
      refine ⟨hx, ?_, by omega⟩
      rw [← hi]; exact P.xi_pos i
  have hly : lowY P q = (betaY η.E).filter (fun y => ¬ η.period ≤ y) := by
    ext y
    simp only [lowY, betaY, mem_filter, hP]
    constructor
    · rintro ⟨hy, hlt⟩; exact ⟨hy, by omega⟩
    · rintro ⟨hy, hlt⟩; exact ⟨hy, by omega⟩
  rw [hlx, hly] at hsq
  have e1 := card_filter_add_card_filter_not (s := betaX η.E) (fun x => η.period ≤ x)
  have e2 := card_filter_add_card_filter_not (s := betaY η.E) (fun x => η.period ≤ x)
  omega

end SkewRibbonPeriod
