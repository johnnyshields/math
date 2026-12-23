-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/CellCutAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/CellCutAssembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/CellCutAssembly.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.TopSign
import SkewRibbonPeriod.CellCut.JumpRemainder
import SkewRibbonPeriod.CellCut.Sorting
import SkewRibbonPeriod.CellCut.SingleStrip

/-!
# From the two strip jumps to the connected predecessor

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`): the conclusion `Q_0 = h_1^r Q_J` from the jump
structure of the physical cuts.

If the physical cuts of a board `(X, Y)` jump by `P` at `f`, by `-P` at `g` and not elsewhere, with
`V_L Q_C = (g - f) Q_0`, and `P` is the determinant of one board `(X', Y')` of distinct labels
(the single strip at `f`), then `Q_0 = ± det` of the sorted board, and the factorization of the
sorted board gives the connected predecessor `J` with `Q_0 = h_1^r Q_J`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing MvPolynomial

theorem cell_cut_assembly {m : ℕ} {L R f g : ℕ} (hL : 1 ≤ L) (X Y : Fin (m + 1) → ℤ)
    (hXi : Function.Injective X) (hYi : Function.Injective Y)
    (hY : ∀ j, 0 ≤ Y j) (hX : ∀ i, X i - L ≤ R) (hfg : f < g) (hgR : g ≤ R) (P Q₀ : CompleteRing)
    (hjump : ∀ e : ℕ, e ≤ R →
      ∑ j ∈ Finset.univ.filter (fun j => Y j = e), colRep L X Y j -
        ∑ i ∈ Finset.univ.filter (fun i => X i = L + e), rowRep L X Y i =
          (if e = f then P else 0) - (if e = g then P else 0))
    (hV : weightDer L (boardQ X Y) = ((g - f : ℕ) : ℚ) • Q₀)
    (hone : (∃ j₀, Y j₀ = f ∧ (∀ k, Y k ≠ f + L) ∧ ∀ i, X i = L + f → ∃ k, X k = f) ∨
      (∃ i₀, X i₀ = L + f ∧ (∀ k, X k ≠ f) ∧ ∀ j, Y j = f → ∃ k, Y k = f + L))
    (Rp : ℕ+) (hR2 : 2 ≤ (Rp : ℕ))
    (hvars : ∀ k : ℕ+, (Rp : ℕ) < (k : ℕ) → degreeOf k Q₀ = 0)
    (c r : ℕ) (hder : pderiv Rp Q₀ = (MvPolynomial.X 1 : Lam) ^ c)
    (hval1 : (MvPolynomial.X 1 : Lam) ^ r ∣ Q₀)
    (hval2 : ¬ (MvPolynomial.X 1 : Lam) ^ (r + 1) ∣ Q₀) :
    ∃ (n : ℕ) (J : Profile n), Q₀ = (MvPolynomial.X 1 : Lam) ^ r * ((-1) ^ n * J.schur) ∧
      pderiv Rp ((-1) ^ n * J.schur) = (MvPolynomial.X 1 : Lam) ^ (c - r) ∧ r ≤ c ∧
      J.xi 0 - J.zeta (Fin.last n) = (Rp : ℕ) := by
  have hQ := remainder_of_jumps hL X Y hY hX hfg hgR P Q₀ hjump hV
  -- the jump at `f` is `P`
  have hPf : P = jumpAt L X Y f := by
    have := hjump f (by omega)
    simp only [if_true, if_neg (show f ≠ g by omega), sub_zero] at this
    exact this.symm
  obtain ⟨X', Y', s₀, hX', hY', hs₀, hPeq⟩ := jumpAt_single_board hL X Y hXi hYi f hone
  rw [hPeq] at hPf
  obtain ⟨σ, τ, ε, hε, hσ, hτ, hdet⟩ := boardDet_sorted X' Y' hX' hY'
  have hQ0ne : Q₀ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hder
    exact pow_ne_zero c (MvPolynomial.X_ne_zero (R := ℚ) (1 : ℕ+)) hder.symm
  have hnn : ∀ i, (Y' ∘ τ) i ≤ (X' ∘ σ) i := by
    intro i
    by_contra hlt
    push Not at hlt
    have h0 : boardDet (X' ∘ σ) (Y' ∘ τ) = 0 :=
      boardDet_eq_zero_of_lt _ _ hσ hτ.antitone i hlt
    apply hQ0ne
    rw [hQ, hPf, hdet, h0]; simp
  have hδ : ((-1 : ℚ) ^ m * (s₀ * ε) = 1) ∨ ((-1 : ℚ) ^ m * (s₀ * ε) = -1) := by
    rcases neg_one_pow_eq_or ℚ m with h | h <;> rcases hε with h' | h' <;>
      rcases hs₀ with h'' | h'' <;> simp [h, h', h'']
  refine cell_cut_connected_predecessor (X' ∘ σ) (Y' ∘ τ) hσ hτ hnn Rp hR2
    c r ((-1 : ℚ) ^ m * (s₀ * ε)) hδ Q₀ ?_ hvars hder hval1 hval2
  rw [hQ, hPf, hdet]
  simp only [Nat.add_sub_cancel]
  have : ((-1 : CompleteRing) ^ m * ((s₀ : ℤ) : CompleteRing) *
      (((ε : ℤ) : CompleteRing) * boardDet (X' ∘ σ) (Y' ∘ τ))) =
      C ((-1 : ℚ) ^ m * (s₀ * ε)) * boardDet (X' ∘ σ) (Y' ∘ τ) := by
    simp [mul_assoc]
  rw [← mul_assoc]
  exact this

end SkewRibbonPeriod
