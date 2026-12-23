/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionPairedDev.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionCoveredOpp

/-!
# The native positive rows of a free head from the paired sum and the covered opposite read

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, second sentence): "the covered principal `P`-block has native positive rows [...]
Subtract in the paired sum [...] The free member has native positive rows as well as the action just
proved, so it is native".

`PairedSumAt L₁ L₂ p w j`: the sum of the principal head blocks of the two readings at the window `j p`
is the same for the boards `L₁` (source) and `L₂` (mate).  `headDev_zero_of_pairedSum`: if it holds at
`0` and `j`, the source heads have vanishing row deviation in both readings, and the turned mate head
`j` has (the covered head), then the plain mate head `j` has.  `lem_free_action_native_of_pairedSum`
feeds it to `lem_free_action_native_fwd`.

The three inputs are stated on actual boards and are not proved here: the paired sum at the heads `0`
and `j`, the vanishing deviation of the two source heads, and the vanishing deviation of the turned
covered head.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation PowerSeries Matrix

/-- The paired sum of the principal head blocks of the two readings at the window `j p`. -/
def PairedSumAt {M₁ M₂ : ℕ} (L₁ : Matrix (Fin (M₁ + 1)) (Fin (M₁ + 1)) LambdaField)
    (L₂ : Matrix (Fin (M₂ + 1)) (Fin (M₂ + 1)) LambdaField) (p w j : ℕ) : Prop :=
  Operators.blk (projOp M₂ L₂ jtSeries) (j * p) (j * p) (w + 1) +
      Operators.blk (projOp M₂ (antiT L₂) jtSeries) (j * p) (j * p) (w + 1) =
    Operators.blk (projOp M₁ L₁ jtSeries) (j * p) (j * p) (w + 1) +
      Operators.blk (projOp M₁ (antiT L₁) jtSeries) (j * p) (j * p) (w + 1)

theorem headDev_zero_iff_rows {M : ℕ} (L : Matrix (Fin (M + 1)) (Fin (M + 1)) LambdaField)
    (p w j : ℕ) : headDev L p w j = 0 ↔ ∀ (i : Fin (w + 1)), i ≠ 0 → ∀ k,
      (Operators.blk (projOp M L jtSeries) (j * p) (j * p) (w + 1) -
        Operators.blk (projOp M L jtSeries) 0 0 (w + 1)) i k = 0 := by
  rw [headDev_eq_zero_iff]
  constructor
  · intro h i hi k
    have := congrFun (congrFun h i) k
    rw [Matrix.vecMulVec_apply] at this
    have h1 : coeffVec w (1 : LambdaField⟦X⟧) i = 0 := by
      simp [coeffVec, coeff_one, Fin.val_eq_zero_iff, hi]
    rw [h1, zero_mul] at this
    exact this
  · intro h
    ext i k
    rw [Matrix.vecMulVec_apply]
    by_cases hi : i = 0
    · subst hi
      have h1 : coeffVec w (1 : LambdaField⟦X⟧) 0 = 1 := by simp [coeffVec]
      rw [h1, one_mul]
    · have h1 : coeffVec w (1 : LambdaField⟦X⟧) i = 0 := by
        simp [coeffVec, coeff_one, Fin.val_eq_zero_iff, hi]
      rw [h1, zero_mul]
      exact h i hi k

/-- **The row deviation of the plain mate head from the paired sum.** -/
theorem headDev_zero_of_pairedSum {M₁ M₂ p w j : ℕ}
    {L₁ : Matrix (Fin (M₁ + 1)) (Fin (M₁ + 1)) LambdaField}
    {L₂ : Matrix (Fin (M₂ + 1)) (Fin (M₂ + 1)) LambdaField}
    (h0 : PairedSumAt L₁ L₂ p w 0) (hj : PairedSumAt L₁ L₂ p w j)
    (hs : headDev L₁ p w j = 0) (hs' : headDev (antiT L₁) p w j = 0)
    (ht : headDev (antiT L₂) p w j = 0) : headDev L₂ p w j = 0 := by
  rw [headDev_zero_iff_rows] at hs hs' ht ⊢
  intro i hi k
  have a := congrFun (congrFun hj i) k
  have b := congrFun (congrFun h0 i) k
  have c := hs i hi k
  have d := hs' i hi k
  have e := ht i hi k
  simp only [Matrix.add_apply, Matrix.sub_apply, Nat.zero_mul] at a b c d e ⊢
  linear_combination a - b + c + d - e

/-- **`FreeNative` of the free head `a ∈ {1, t}` from the paired sum and the covered turned head.** -/
theorem lem_free_action_native_of_pairedSum {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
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
    (hsum0 : PairedSumAt (Prof.properPaddedInverse P₁) (Prof.properPaddedInverse P₂) p w 0)
    (hsumj : PairedSumAt (Prof.properPaddedInverse P₁) (Prof.properPaddedInverse P₂) p w a)
    (hsrc : Cell.headDev (Prof.properPaddedInverse P₁) p w a = 0)
    (hsrc' : Cell.headDev (antiT (Prof.properPaddedInverse P₁)) p w a = 0)
    (hturn : Cell.headDev (antiT (Prof.properPaddedInverse P₂)) p w a = 0) :
    FreeNative P₂ χ.ω p M a := by
  obtain ⟨haM, c1, c2⟩ := freeHead_bound_cuts hS hχ hch hper hwid hspD h0 hl ha hIH hKwin hfree
  exact lem_free_action_native_fwd hS hχ hch hper hwid hspD h0 hl ha hIH hKwin hfree hcell haM c1 c2
    (headDev_zero_of_pairedSum hsum0 hsumj hsrc hsrc' hturn)

end SkewRestorationClock.Grid
