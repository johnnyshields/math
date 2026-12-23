/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedRead1.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.OrderedMotion3
import SkewRestorationClock.Domino.LevelReading

/-!
# Reading products of cyclic operators on a monomial as signed levels

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`sec:individual`, `lem:ordered-step`): "Read input `j`, output `i = j + n - T`" in
`eq:ordered-motion`, giving `eq:ordered-terms`.

* `coeff_cycApply_X_pow_lt`: for `r < p`, `[z^k] M z^r` is the coefficient of `t^{k / p}` in the
  entry `(k mod p, r)`.
* `sLevel_matD`: the signed level of an entrywise derivative is the derivative of the level.
* `read_leftMul`: `[z^m] M_{A e} B z^j = Σ_{a ≤ m} A_{a - ℓ}(ℓ) B_{m - a - j}(j)`.
* `read_rightMul`: `[z^m] A M_{B e} z^j = Σ_{k < m + p} B_{k - ℓ}(ℓ) A_{m - j - k}(j + k)`.
* `read_mid`: `[z^m] A M_e B z^j = Σ_{k < m + p} B_{k - j}(j) A_{m - ℓ - k}(ℓ + k)`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem coeff_cycApply_X_pow_lt (hp : 0 < p) (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) {r : ℕ}
    (hr : r < p) (k : ℕ) :
    coeff k (cycApply P (X ^ r)) = coeff (k / p) (P ⟨k % p, Nat.mod_lt _ hp⟩ ⟨r, hr⟩) := by
  have h2 : phaseVec p (X ^ r : LambdaField⟦X⟧) = fun l => if l = (⟨r, hr⟩ : Fin p) then 1 else 0 := by
    funext l
    have := phase_X_pow (K := LambdaField) (p := p) ⟨r, hr⟩ l
    simpa [phaseVec] using this
  unfold cycApply
  rw [h2]
  simp only [ofPhases, coeff_mk, hp, ↓reduceDIte]
  congr 2
  simp [Matrix.mulVec, dotProduct]

theorem sLevel_matD (hp : 0 < p) (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (v : ℤ) (i : ℕ) :
    sLevel (matD (serDer D) M) v i = D (sLevel M v i) := by
  unfold sLevel
  split_ifs with h
  · rw [coeff_cycApply_X_pow_lt hp _ (Nat.mod_lt _ hp),
      coeff_cycApply_X_pow_lt hp _ (Nat.mod_lt _ hp)]
    simp only [matD_apply, serDer_apply, coeff_serD]
  · exact (map_zero D).symm

/-- `[z^m] M_{A e} B z^j`. -/
theorem read_leftMul (hp : 0 < p) (A B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (ℓ j m : ℕ) :
    coeff m (cycApply (phaseMat p (cycApply A (X ^ ℓ)) * B) (X ^ j)) =
      ∑ a ∈ range (m + 1), sLevel A ((a : ℤ) - ℓ) ℓ * sLevel B (((m - a : ℕ) : ℤ) - j) j := by
  rw [cycApply_mulMat, cycApply_phaseMat hp, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_cycApply_monomial hp, coeff_cycApply_monomial hp]

/-- `[z^m] A M_{B e} z^j`. -/
theorem read_rightMul (hp : 0 < p) (A B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (ℓ j m : ℕ) :
    coeff m (cycApply (A * phaseMat p (cycApply B (X ^ ℓ))) (X ^ j)) =
      ∑ k ∈ range (m + p),
        sLevel B ((k : ℤ) - ℓ) ℓ * sLevel A ((m : ℤ) - ((j + k : ℕ) : ℤ)) (j + k) := by
  rw [cycApply_mulMat, cycApply_phaseMat hp, mul_comm, coeff_cycApply_series hp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_cycApply_monomial hp]

/-- `[z^m] A M_e B z^j`, `e = z^ℓ`. -/
theorem read_mid (hp : 0 < p) (A B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (ℓ j m : ℕ) :
    coeff m (cycApply (A * phaseMat p (X ^ ℓ) * B) (X ^ j)) =
      ∑ k ∈ range (m + p),
        sLevel B ((k : ℤ) - j) j * sLevel A ((m : ℤ) - ((ℓ + k : ℕ) : ℤ)) (ℓ + k) := by
  rw [cycApply_mulMat, cycApply_mulMat, cycApply_phaseMat hp, coeff_cycApply_series hp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_cycApply_monomial hp]

end SkewRestorationClock.Domino
