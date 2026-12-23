/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinCellD.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Windows.BordersWinVariation
import SkewRestorationClock.Windows.BordersWinLetterFree
import SkewRestorationClock.Cell.LowHeads

/-!
# `hD` for the board of a cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): a direction `D` with a small value at the prime of the cell, from the board of
the cell and a driver `z^p b`, `b ∈ R_0`.

`letterFree_driver`: for a driver `g = z^p b`, `b = ofVec w u` with every `u_j` a quotient of
polynomials free of `h_S`, the coefficients `[z^k](𝓗 g)`, `k < S`, are free of `h_S`.
`hD_of_cell_board`: for the profile `P` of a cell of span `p + w` whose Schur function is prime and
linear in its top letter `h_S`, `S = span P`, and `u` with `ρ(u) = 0` (`ρ = rhoRow w (boardW ..)`),
there is a derivation `D` of `Frac Λ` with `IsVariation D (S + 1) jtSeries (z^p b)` and
`FSmall P.schur (D P.schur)`.  The hypothesis `hχ` of `hD_of_variation` is
`Cell.deriv_chi_board` with `χ = s_P / ∂_S s_P` (`chi_value`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Cell PowerSeries

/-- **`hD` for the board of a cell.** -/
theorem hD_of_cell_board {n : ℕ} (P : Profile n) {p w : ℕ} (hp : 1 ≤ p)
    (hspan : Prof.span P = p + w) (hw0 : 0 < Prof.span P) {c r : Lambda}
    (hf : Prime P.schur)
    (hfe : P.schur = c * MvPolynomial.X (⟨Prof.span P, hw0⟩ : ℕ+) + r)
    (hc : c ≠ 0) (hcL : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ c.vars)
    (hr : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ r.vars)
    (hS : (⟨Prof.span P, hw0⟩ : ℕ+) ∈ P.schur.vars)
    (hcle : ∀ x ∈ c.vars, (x : ℕ) ≤ Prof.span P)
    (u : Fin (w + 1) → LambdaField) (hu : ∀ j, LetterFree (⟨Prof.span P, hw0⟩ : ℕ+) (u j))
    (hρ : rhoRow w (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ⬝ᵥ u = 0) :
    ∃ D : DerOn LambdaField,
      IsVariation D (Prof.span P + 1) jtSeries (X ^ p * ofVec w u) ∧
        FSmall P.schur (D (algebraMap Lambda LambdaField P.schur)) := by
  have hdc : MvPolynomial.pderiv (⟨Prof.span P, hw0⟩ : ℕ+) P.schur = c :=
    pderiv_linear _ hfe hcL hr
  have hg0 : constantCoeff (X ^ p * ofVec w u : LambdaField⟦X⟧) = 0 := by
    rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), zero_mul]
  refine hD_of_variation hf hfe hc hcL hr hS (Prof.span P + 1) _ hg0 ?_ ?_
  · intro x hx hxm
    have hx1 : (x : ℕ) ≠ Prof.span P := fun h => hcL (by
      have : x = (⟨Prof.span P, hw0⟩ : ℕ+) := PNat.eq h
      rw [← this]; exact hx)
    exact letterFree_driver _ p w u hu (lt_of_le_of_ne (hcle x hx) hx1)
  · intro D hvar
    have h1 := chi_value P hw0
    rw [hdc] at h1
    rw [← h1]
    rw [deriv_chi_board hspan (Prof.isPaddedInverse_properPaddedInverse P) D u hvar]
    exact hρ

end SkewRestorationClock.Windows
