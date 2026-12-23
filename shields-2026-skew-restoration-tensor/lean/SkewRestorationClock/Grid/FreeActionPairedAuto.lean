/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionPairedAuto.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionSourceDev
import SkewRestorationClock.Compensation.Comp2SumProfiles

/-!
# The paired sum of source and mate holds at every window

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, "subtract in the paired sum"; `lem:paired`).

`pairedSumAt_of_profiles`: for Schur-equal profiles `P₁`, `P₂` of the same span, `PairedSumAt` holds
at every window (`hsum_of_profiles'`, transported along the equality of spans).
`lem_free_action_native_of_turned` removes the paired-sum hypotheses of
`lem_free_action_native_of_pairedSum'`.  What remains of the positive rows of the free head is the
vanishing of the row deviation of the turned mate head `a`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation PowerSeries Matrix

theorem blk_projOp_cast {n n' : ℕ} (h : n' = n)
    (L : Matrix (Fin (n' + 1)) (Fin (n' + 1)) LambdaField) (a ℓ : ℕ) :
    Operators.blk (projOp n (h ▸ L) jtSeries) a a ℓ = Operators.blk (projOp n' L jtSeries) a a ℓ ∧
    Operators.blk (projOp n (antiT (h ▸ L)) jtSeries) a a ℓ =
      Operators.blk (projOp n' (antiT L) jtSeries) a a ℓ := by
  subst h; exact ⟨rfl, rfl⟩

theorem pairedSumAt_of_profiles {r : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) (hm : Prof.span P₂ = Prof.span P₁) (hw0 : 0 < Prof.span P₁)
    (p w j : ℕ) :
    PairedSumAt (Prof.properPaddedInverse P₁) (Prof.properPaddedInverse P₂) p w j := by
  have h := hsum_of_profiles' P₁ P₂ hm hS hw0 (j * p) (w + 1)
  obtain ⟨c1, c2⟩ := blk_projOp_cast hm (Prof.properPaddedInverse P₂) (j * p) (w + 1)
  rw [c1, c2] at h
  exact h.symm

/-- **`FreeNative` of the free head `a ∈ {1, t}` from the turned head alone.** -/
theorem lem_free_action_native_of_turned {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hKwin : WindowsAgree p χ.ω.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l))
    (hcell : B - A = p + w → FreeHeadActionTied P₂ p M a w)
    (hturn : Cell.headDev (antiT (Prof.properPaddedInverse P₂)) p w a = 0) :
    FreeNative P₂ χ.ω p M a := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hm : Prof.span P₂ = Prof.span P₁ := span_eq_of_schur_eq' P₂ P₁ hS.symm
  rw [hspD] at hM2
  have hw0 : 0 < Prof.span P₁ := by
    rw [hspD, hwid] at hspF
    have h1 : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
    have : 0 < M * p := Nat.mul_pos (by omega) (by omega)
    omega
  exact lem_free_action_native_of_pairedSum' hS hχ hch hper hwid hspD h0 hl ha hIH hKwin hfree hcell
    (pairedSumAt_of_profiles hS hm hw0 p w 0) (pairedSumAt_of_profiles hS hm hw0 p w a) hturn

end SkewRestorationClock.Grid
