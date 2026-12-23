/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellFirstHighH8

/-!
# The starting pole row from the shape of the whole coframe

At the first grid the whole coframe coefficients `C_k` (`k ≤ p + w`) and the start's own column are
the same child's, so `actual_first_start_pole_row_regular` derives their affine shape
`C_k = x + χ a_k + χ⁻¹ e` from that child.  At a later start the pole row uses the backward series
of the child at that start, while the coefficients `C_k` still come from the **first** grid of the
direction.  The paper keeps the two apart: ``Suppose the first grid in that same direction is either
high or free and native.  Define \(b=G^{-1}a\) using the leading coefficient \(a\) in that direction''.

Here the shape is a hypothesis, and the pole row follows for any backward series.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing (Diagram cellProfile)
open SkewCoframeRigidity.Coframe (CohField cohLetters)

noncomputable section

/-- **The starting pole row from the affine shape of the whole coframe.**  For a backward series `L`
with coefficients omitting `h_S`, a column `a` omitting `h_S`, and the whole coframe coefficients
`C_k = x_k + χ a_k + χ⁻¹ e_k` with `x_k, e_k` omitting `h_S`, the unreversed pole row of the product
`L * C` at `S - j` equals `χ⁻¹` times it up to the convolution of `L` with `a`, with strict error. -/
theorem start_pole_row_regular_of_shape {n w S : ℕ} (C : PhysicalCoframeCap n)
    (χ γ : CohField) (hχ : χ = cohLetters S + γ) (hχ₀ : χ ≠ 0)
    (hγ : γ ∈ centralOtherRaws S) (L : PowerSeries CohField) (a : ℕ → CohField)
    (hL : ∀ k ≤ S, PowerSeries.coeff k L ∈ centralOtherRaws S)
    (haf : ∀ k ≤ S, a k ∈ centralOtherRaws S)
    (hshape : ∀ k ≤ S, ∃ x e : CohField, x ∈ centralOtherRaws S ∧ e ∈ centralOtherRaws S ∧
      C.coefficients k = x + χ * a k + χ⁻¹ * e)
    (j : Fin (w + 1)) :
    centralInfinity S (χ⁻¹ * PowerSeries.coeff (S - j.val) (L * PowerSeries.mk C.coefficients)) ≤ 1 ∧
    centralInfinity S (χ⁻¹ * PowerSeries.coeff (S - j.val) (L * PowerSeries.mk C.coefficients) -
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (S - j.val), PowerSeries.coeff ij.1 L * a ij.2) <
        1 := by
  choose! x e he using hshape
  have hval := central_infinity_anchor S χ γ hχ hγ
  exact high_start_pole_regular_constant (Nat.sub_le S j.val) χ hχ₀ hval
    L (PowerSeries.mk C.coefficients) x a e hL (fun k hk => (he k hk).1) haf
    (fun k hk => (he k hk).2.1) (by
      intro k hk
      rw [PowerSeries.coeff_mk]
      exact (he k hk).2.2)

end

end SkewRestorationBash
