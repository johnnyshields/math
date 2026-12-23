/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionMirrorEnd.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionComponentFlags

/-!
# For the free head `a = 1` the covered mirror head is the end of its component

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, second sentence: a free head opposite a covered one).

`largeComp_end_lt`: a large component of a board of span `M p + w` has `a₀ + l < M`, since its last
row is a proper row, hence below the span.  `mirror_end_of_a1`: if the mirror `M - 1` of the free head
`1` is covered by a large component `(a₀, l)`, then `a₀ + l = M - 1`: the mirror is the end head of its
component, so the turned head `1` is the first head of the reflected component, never its last head.
`lem_free_action_native_a1_oneCell`: when the covering component has `l = 1`, `FreeNative` of the head
`1` follows from the hypotheses of the first sentence alone.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino

theorem largeComp_end_lt {n p w M a₀ l : ℕ} {P : Profile n} (hp : 0 < p)
    (hsp : Prof.span P = M * p + w) (h : LargeComp P p w a₀ l) : a₀ + l < M := by
  obtain ⟨A, B, hc, -, -, hB⟩ := h
  have := rows_lt_span P (posComp_b hc).1
  rw [hB, hsp] at this
  by_contra hcon
  have : M * p ≤ (a₀ + l) * p := Nat.mul_le_mul_right p (by omega)
  omega

theorem mirror_end_of_a1 {n p w M a₀ l : ℕ} {P : Profile n} (hp : 0 < p)
    (hsp : Prof.span P = M * p + w) (h : LargeComp P p w a₀ l)
    (hcov : a₀ ≤ M - 1 ∧ M - 1 ≤ a₀ + l) : a₀ + l = M - 1 := by
  have := largeComp_end_lt hp hsp h
  omega

/-- **`FreeNative` of the free head `1` whose mirror is covered by a one-cell large component.** -/
theorem lem_free_action_native_a1_oneCell {r p w M a₀ : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hKwin : WindowsAgree p χ.ω.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ 1 ∧ 1 ≤ a₀ + l))
    (hcell : B - A = p + w → FreeHeadActionTied P₂ p M 1 w)
    (hc1 : LargeComp P₂ p w a₀ 1) (hcov : a₀ ≤ M - 1 ∧ M - 1 ≤ a₀ + 1) :
    FreeNative P₂ χ.ω p M 1 := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hspD] at hM2
  have hspP₂ : Prof.span P₂ = M * p + w :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans ((Prof.span_cells (P := P₁)).symm.trans hspF)
  have := mirror_end_of_a1 (by omega) hspP₂ hc1 hcov
  exact lem_free_action_native_of_oneCell hS hχ hch hper hwid hspD h0 hl (Or.inl rfl) hIH hKwin
    hfree hcell hc1 (by omega)

end SkewRestorationClock.Grid
