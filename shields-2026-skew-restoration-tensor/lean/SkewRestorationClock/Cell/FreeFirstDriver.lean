/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeFirstDriver.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.LowHeads
import SkewRestorationClock.Windows.BordersWinDirection
import SkewRestorationClock.Windows.BordersWinCellD
import SkewRestorationClock.Grid.NormalEmbedding

/-!
# The driver of `eq:free-first` from the monic gradient

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "Take `u` in the basis `e_j - ρ(e_j) e_w` of `R_0`.  By the
monic gradient in `lem:paired`, `∂_{z^p u} χ = [z^S] 𝓗 U_K U_{K^*} z^p u = [z^w] W u = ρ(u) = 0`.
Thus the logarithmic derivative with this driver preserves the congruence."

* `exists_letterFree_multiple`: a vector of quotients of polynomials free of `h_S` has a common
  denominator free of `h_S`, and the scaled vector has entries in `Λ`.
* `driver_of_cell_at`: for the profile `P` of the cell (span `p + w`, prime Schur function linear
  in its top letter) and a driver `z^p y` with `y ∈ Λ^{w+1}` and `ρ(y) = 0`, a direction `D` of
  `Frac Λ` (`direction_of_varDer`): local at the prime, moving the prime by a small amount, and a
  variation through any degree `m > span P`.  The monic is fixed because `D χ = ρ(y) = 0`
  (`deriv_chi_board`).  No composition shape of the cell is used.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Grid SkewRestorationClock.Ribbon Matrix
  PowerSeries MvPolynomial

/-- **A common denominator free of `h_S`.**  If the entries of `x` are quotients of polynomials free
of `h_S`, some nonzero `c ∈ Λ` free of `h_S` has `c x_i ∈ Λ` for every `i`. -/
theorem exists_letterFree_multiple {w : ℕ} {S : ℕ+} (x : Fin (w + 1) → LambdaField)
    (hx : ∀ i, LetterFree S (x i)) :
    ∃ c : Lambda, c ≠ 0 ∧ S ∉ c.vars ∧
      ∃ y : Fin (w + 1) → Lambda, ∀ i, algebraMap Lambda LambdaField (y i) =
        algebraMap Lambda LambdaField c * x i := by
  classical
  choose a b ha hb hb0 hab using hx
  refine ⟨∏ i, b i, Finset.prod_ne_zero_iff.2 fun i _ => hb0 i, ?_,
    fun i => a i * ∏ k ∈ Finset.univ.erase i, b k, fun i => ?_⟩
  · intro hS
    obtain ⟨i, -, hi⟩ :=
      Finset.mem_biUnion.1 (MvPolynomial.vars_prod (s := Finset.univ) (f := b) hS)
    exact hb i hi
  · rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), map_mul, map_mul, ← hab i]
    ring

/-- **The driver of `eq:free-first` for a cell, through any border top `m > span P`.**  For the
profile `P` of the cell (span `p + w`, Schur function prime and linear in its top letter
`h_S`, `S = span P`) and `y ∈ Λ^{w+1}` with `ρ(y) = 0`, the driver `z^p y` has a direction `D` of
`Frac Λ`: local at the prime (`LocDer`), moving the prime by a small amount, and a variation through
degree `m`.  The monic is fixed because `D χ = ρ(y) = 0` (`deriv_chi_board`); `W` agrees with the
board of `P` through degree `w` (`hW`). -/
theorem driver_of_cell_at {n : ℕ} (P : Profile n) {p w : ℕ} (hp : 1 ≤ p)
    (hspan : Prof.span P = p + w) (hw0 : 0 < Prof.span P) {c r : Lambda} (hf : Prime P.schur)
    (hfe : P.schur = c * MvPolynomial.X (⟨Prof.span P, hw0⟩ : ℕ+) + r) (hc : c ≠ 0)
    (hcL : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ c.vars) (hr : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ r.vars)
    (hS : (⟨Prof.span P, hw0⟩ : ℕ+) ∈ P.schur.vars) {W : LambdaField⟦X⟧}
    (hW : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = coeff i W)
    (y : Fin (w + 1) → Lambda)
    (hρ : rhoRow w W ⬝ᵥ (fun i => algebraMap Lambda LambdaField (y i)) = 0)
    {m : ℕ} (hm : Prof.span P + 1 ≤ m) :
    ∃ D : DerOn LambdaField, LocDer P.schur D ∧
      FSmall P.schur (D (algebraMap Lambda LambdaField P.schur)) ∧
      IsVariation D m jtSeries
        (PowerSeries.X ^ p * ofVec w (fun i => algebraMap Lambda LambdaField (y i))) := by
  have hdc : MvPolynomial.pderiv (⟨Prof.span P, hw0⟩ : ℕ+) P.schur = c :=
    pderiv_linear _ hfe hcL hr
  have hgl : ∀ i, FLoc P.schur (coeff i ((PowerSeries.X : LambdaField⟦X⟧) ^ p *
      ofVec w (fun i => algebraMap Lambda LambdaField (y i)))) := by
    intro i
    rw [coeff_X_pow_mul']
    split_ifs with h1
    · simp only [ofVec, coeff_mk]
      split_ifs with h2
      · exact FLoc.algebraMap' hf _
      · exact FLoc.zero hf
    · exact FLoc.zero hf
  obtain ⟨D, hD⟩ := direction_of_varDer hf hfe hc hcL hr hS m p
    (fun i => algebraMap Lambda LambdaField (y i))
    ((PowerSeries.X : LambdaField⟦X⟧) ^ p * ofVec w (fun i => algebraMap Lambda LambdaField (y i)))
    (by rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul])
    (fun l hl => by rw [coeff_X_pow_mul', if_neg (by omega)])
    (fun i => by
      rw [coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left]
      simp only [ofVec, coeff_mk, dif_pos i.2])
    (fun k _ _ => floc_coeff_mul hf (floc_coeff_jt hf) hgl k)
    (fun D hvar => by
      have h1 := chi_value P hw0
      rw [hdc] at h1
      rw [← h1]
      rw [deriv_chi_board hspan (Prof.isPaddedInverse_properPaddedInverse P) D
        (fun i => algebraMap Lambda LambdaField (y i)) (fun k hk => hvar k (by omega))]
      rw [← hρ]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [rhoRow]
      rw [hW (w - i) (by omega)])
  exact ⟨D, hD.1, hD.2.1, hD.2.2.1⟩

end SkewRestorationClock.Cell
