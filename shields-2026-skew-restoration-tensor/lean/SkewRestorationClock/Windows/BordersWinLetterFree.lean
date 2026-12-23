/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinLetterFree.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersWinVariation
import SkewRestorationClock.Cell.LowFree

/-!
# Letter-free drivers

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`).

`letterFree_driver`: for a driver `g = z^p b`, `b = ofVec w u` with every `u_j` a quotient of
polynomials free of `h_S`, the coefficients `[z^k](𝓗 g)`, `k < S`, are free of `h_S`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Cell PowerSeries

theorem letterFree_coeff_jt (S : ℕ+) {a : ℕ} (ha : a ≠ (S : ℕ)) :
    LetterFree S (coeff a jtSeries) := by
  rcases Nat.eq_zero_or_pos a with rfl | h
  · refine ⟨1, 1, ?_, ?_, one_ne_zero, ?_⟩
    · rw [MvPolynomial.vars_one]; exact Finset.notMem_empty _
    · rw [MvPolynomial.vars_one]; exact Finset.notMem_empty _
    · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_jtSeries]; simp
  · lift a to ℕ+ using h
    refine ⟨MvPolynomial.X a, 1, ?_, ?_, one_ne_zero, ?_⟩
    · rw [MvPolynomial.vars_X, Finset.mem_singleton]
      intro hs
      exact ha (by rw [hs])
    · rw [MvPolynomial.vars_one]; exact Finset.notMem_empty _
    · simp [jtSeries, coeff_mk, hh_pnat]

theorem pderiv_linear {f c r : Lambda} (S : ℕ+) (hfe : f = c * MvPolynomial.X S + r)
    (hcS : S ∉ c.vars) (hr : S ∉ r.vars) : MvPolynomial.pderiv S f = c := by
  rw [hfe, map_add, Derivation.leibniz, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_eq_zero_of_notMem_vars hcS, MvPolynomial.pderiv_eq_zero_of_notMem_vars hr]
  simp

theorem letterFree_mem_lowFree {S : ℕ+} {x : LambdaField} (hx : LetterFree S x) :
    x ∈ lowFree (S : ℕ) (S : ℕ) := by
  intro S' h1 h2
  have : S' = S := PNat.eq (le_antisymm h2 h1)
  rw [this]; exact hx

theorem letterFree_of_mem_lowFree {S : ℕ+} {x : LambdaField} (hx : x ∈ lowFree (S : ℕ) (S : ℕ)) :
    LetterFree S x := hx S le_rfl le_rfl

/-- **The coefficients of the driver `𝓗 z^p b` below `S` are free of `h_S`.** -/
theorem letterFree_driver (S : ℕ+) (p w : ℕ) (u : Fin (w + 1) → LambdaField)
    (hu : ∀ j, LetterFree S (u j)) {k : ℕ} (hk : k < (S : ℕ)) :
    LetterFree S (coeff k (jtSeries * (X ^ p * ofVec w u))) := by
  apply letterFree_of_mem_lowFree
  rw [coeff_mul]
  refine Subfield.sum_mem _ fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  refine Subfield.mul_mem _ (letterFree_mem_lowFree (letterFree_coeff_jt S (by omega))) ?_
  rw [coeff_X_pow_mul']
  split_ifs with h
  · simp only [ofVec, coeff_mk]
    split_ifs with h'
    · exact letterFree_mem_lowFree (hu _)
    · exact Subfield.zero_mem _
  · exact Subfield.zero_mem _

end SkewRestorationClock.Windows
