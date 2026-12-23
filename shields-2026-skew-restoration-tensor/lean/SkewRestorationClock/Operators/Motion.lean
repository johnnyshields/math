/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Motion.lean (proper square)
import SkewRestorationClock.Operators.Variation

/-!
# The motion of the projection

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`, `eq:motion`).

A variation `∂_f` of the letters is a derivation `D` of the coefficient field `K` with
`D H = H f` on the proper letters, that is, `D h_n = [z^n] (H f)` for `n < m`.  For a padded
inverse `L` of the selected square of `M_H` (columns `C`, rows `I`; column zero and row `m`
absent) and `U = 1 - L H`, `V = H U`, `P = M_{1/U} L M_V` the file proves

* `partial_log_unit`: `∂_f log U = -P f`, i.e. `U⁻¹ D U` has the coefficient vector `-P f`
  (degrees `0, …, m`);
* `partial_proj`: `∂_f P = [M_{P f}, P] + P M_f (1 - P)`, entrywise derivative of the matrix `P`.

Both use `D L = -L M_{H f} L` (`projection_variation`).  The statements hold with the paper's
hypotheses and no others: `H(0) = 1` is not needed, only `0 ∉ C` (so `U(0) = 1`), `m ∉ I` (the
last row is absent), and the variation hypothesis in degrees below `m`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix Finset

section Agreement

variable {K : Type*} [Field K] {m : ℕ}

/-- Products of series agreeing below a bound agree below that bound. -/
theorem coeff_mul_congr {B : ℕ} {f f' g g' : K⟦X⟧} (hf : ∀ k, k < B → coeff k f = coeff k f')
    (hg : ∀ k, k < B → coeff k g = coeff k g') {n : ℕ} (hn : n < B) :
    coeff n (f * g) = coeff n (f' * g') := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

end Agreement

section Motion

variable {K : Type*} [Field K] (D : Derivation ℤ K K) {m : ℕ}
  {H f : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

/-- Hypotheses of the variation: `D H = H f` in the proper degrees `0, …, m - 1`. -/
def IsVariation (D : Derivation ℤ K K) (m : ℕ) (H f : K⟦X⟧) : Prop :=
  ∀ n, n < m → coeff n (serD D H) = coeff n (H * f)

/-- Rows `I` of the Toeplitz matrix involve only the coefficients of degree below `m` when the
last row is absent. -/
theorem lt_of_mem (hlast : Fin.last m ∉ I) {i : Fin (m + 1)} (hi : i ∈ I) : (i : ℕ) < m := by
  have : i ≠ Fin.last m := fun h => hlast (h ▸ hi)
  simpa using Fin.val_lt_last this

variable (hL : IsPaddedInverse (mulMat m H) L C I) (hlast : Fin.last m ∉ I)
include hL hlast

/-- **`∂_f L = -L M_{H f} L`** (proof of `lem:paired`). -/
theorem projection_variation (hD : IsVariation D m H f) :
    matD D L = -(L * mulMat m (H * f) * L) := by
  refine hL.matD_eq_of_agree D fun i hi c _ => ?_
  rw [matD_mulMat, mulMat_apply, mulMat_apply]
  have hi' := lt_of_mem hlast hi
  split_ifs with h
  · rw [coeff_serD]
    simpa using hD _ (by omega)
  · rfl

omit hL hlast in
theorem coeffVec_sub (f g : K⟦X⟧) : coeffVec m (f - g) = coeffVec m f - coeffVec m g := by
  ext i; simp [coeffVec]

/-- The vector form of `D (L H)`: `D (L H) = L (H f (1 - L H))`. -/
theorem vec_derivative (hD : IsVariation D m H f) :
    (fun j => D ((L *ᵥ coeffVec m H) j)) =
      L *ᵥ coeffVec m (H * f * (1 - ofVec m (L *ᵥ coeffVec m H))) := by
  have hmv := matD_mulVec D L (coeffVec m H)
  have hu : L *ᵥ coeffVec m H = coeffVec m (ofVec m (L *ᵥ coeffVec m H)) :=
    (coeffVec_ofVec _).symm
  have h1 : matD D L *ᵥ coeffVec m H =
      -(L *ᵥ coeffVec m (H * f * ofVec m (L *ᵥ coeffVec m H))) := by
    rw [projection_variation D hL hlast hD, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    congr 2
    rw [hu, mulMat_mulVec, ← hu]
  have h2 : (L *ᵥ fun i => D (coeffVec m H i)) = L *ᵥ coeffVec m (H * f) := by
    refine mulVec_congr_of_rows hL.col_eq_zero fun i hi => ?_
    simpa [coeffVec] using hD _ (lt_of_mem hlast hi)
  rw [hmv, h1, h2, mul_sub, mul_one, coeffVec_sub, Matrix.mulVec_sub]
  abel

/-- **`D U = -L M_V f`** (proof of `lem:paired`), as a coefficient vector. -/
theorem coeffVec_serD_unitU (hD : IsVariation D m H f) :
    coeffVec m (serD D (unitU m L H)) = -(L *ᵥ coeffVec m (H * f * unitU m L H)) := by
  have := vec_derivative D hL hlast hD
  unfold unitU
  rw [serD_sub, serD_one, zero_sub, serD_ofVec, ← this]
  ext i; simp [coeffVec]

/-- **`∂_f log U = -P f`** (`eq:motion`), as coefficient vectors in degrees `0, …, m`. -/
theorem partial_log_unit (hD : IsVariation D m H f) :
    coeffVec m ((unitU m L H)⁻¹ * serD D (unitU m L H)) = -(projOp m L H *ᵥ coeffVec m f) := by
  rw [← mulMat_mulVec, coeffVec_serD_unitU D hL hlast hD, Matrix.mulVec_neg,
    show H * f * unitU m L H = (H * unitU m L H) * f by ring, ← mulMat_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rfl

/-- The series with coefficient vector `P f` in degrees `0, …, m`. -/
noncomputable def projSeries (m : ℕ) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H f : K⟦X⟧) :
    K⟦X⟧ := ofVec m (projOp m L H *ᵥ coeffVec m f)

/-- The log derivative of `U` agrees with `-P f` through degree `m`. -/
theorem coeff_log_unit (hD : IsVariation D m H f) {n : ℕ} (hn : n ≤ m) :
    coeff n ((unitU m L H)⁻¹ * serD D (unitU m L H)) = -coeff n (projSeries m L H f) := by
  have h := congrFun (partial_log_unit D hL hlast hD) ⟨n, by omega⟩
  simp only [coeffVec, Pi.neg_apply] at h
  rw [h, projSeries, coeff_ofVec_of_lt _ (by omega)]

omit hL hlast in
/-- A product `a * b` agrees through degree `n` with `a * b'` when `b` and `b'` do. -/
theorem coeff_mul_congr_right {a b b' : K⟦X⟧} {N : ℕ} (hb : ∀ k, k ≤ N → coeff k b = coeff k b')
    {n : ℕ} (hn : n ≤ N) : coeff n (a * b) = coeff n (a * b') :=
  coeff_mul_congr (B := N + 1) (fun _ _ => rfl) (fun k hk => hb k (by omega)) (by omega)

/-- **`∂_f P = [M_{P f}, P] + P M_f (1 - P)`** (`eq:motion`): entrywise derivative of the matrix
`P`.  The hypotheses are `0 ∉ C` (so `U(0) = 1`), `m ∉ I` (the last row is absent) and
`D H = H f` in the proper degrees. -/
theorem partial_proj (h0 : 0 ∉ C) (hD : IsVariation D m H f) :
    matD D (projOp m L H) =
      (mulMat m (projSeries m L H f) * projOp m L H - projOp m L H * mulMat m (projSeries m L H f))
        + projOp m L H * mulMat m f * (1 - projOp m L H) := by
  set U := unitU m L H with hUdef
  have hU : constantCoeff U ≠ 0 := by
    rw [hUdef, constantCoeff_unitU L H (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  set Pf := projSeries m L H f with hPf
  set q := U⁻¹ * serD D U with hq
  have hq' : ∀ n, n ≤ m → coeff n q = -coeff n Pf := fun n hn => coeff_log_unit D hL hlast hD hn
  set A := mulMat m U⁻¹ with hA
  set B := mulMat m (H * U) with hB
  have hP : projOp m L H = A * L * B := rfl
  -- derivative of `A`
  have hDA : matD D A = A * mulMat m Pf := by
    rw [hA, matD_mulMat, ← mulMat_mul]
    apply mulMat_congr
    intro n hn
    rw [serD_inv D hU, map_neg, show U⁻¹ * U⁻¹ * serD D U = U⁻¹ * q by rw [hq]; ring,
      coeff_mul_congr_right (b' := -Pf) (N := m) (fun k hk => by rw [hq' k hk, map_neg]) hn,
      mul_neg, map_neg, neg_neg]
  -- derivative of `B`, seen from the left through `L`
  have hsU : serD D U = U * q := by
    rw [hq, ← mul_assoc, PowerSeries.mul_inv_cancel _ hU, one_mul]
  have hcoef : ∀ n, n < m → coeff n (serD D (H * U)) = coeff n (H * U * (f - Pf)) := by
    intro n hn
    rw [serD_mul, map_add,
      coeff_mul_congr (f' := H * f) (g := U) (g' := U) (B := m) hD (fun _ _ => rfl) hn, hsU,
      show H * (U * q) = (H * U) * q by ring,
      coeff_mul_congr_right (a := H * U) (b := q) (b' := -Pf) (N := m)
        (fun k hk => by rw [hq' k hk, map_neg]) hn.le, ← map_add]
    congr 1
    ring
  have hDB : L * matD D B = L * (B * (mulMat m f - mulMat m Pf)) := by
    refine mul_eq_of_rows hL.col_eq_zero fun i hi j => ?_
    rw [hB, matD_mulMat, ← mulMat_sub, ← mulMat_mul, mulMat_apply, mulMat_apply]
    have hi' := lt_of_mem hlast hi
    split_ifs with h
    · exact hcoef _ (by omega)
    · rfl
  have hDL := projection_variation D hL hlast hD
  have hAMp : A * mulMat m Pf = mulMat m Pf * A := mulMat_comm _ _
  have hAMf : A * mulMat m f = mulMat m f * A := mulMat_comm _ _
  have hBA : B * A = mulMat m H := mulMat_mul_inv_mul H U hU
  have hHf : mulMat m (H * f) = B * A * mulMat m f := by rw [hBA, mulMat_mul]
  have hBMfA : B * A * mulMat m f = B * mulMat m f * A := by
    rw [Matrix.mul_assoc, hAMf, ← Matrix.mul_assoc]
  have e1 : A * mulMat m Pf * L * B = mulMat m Pf * (A * L * B) := by
    rw [hAMp]; simp only [Matrix.mul_assoc]
  have e2 : A * (L * mulMat m (H * f) * L) * B = (A * L * B) * mulMat m f * (A * L * B) := by
    rw [hHf, hBMfA]; simp only [Matrix.mul_assoc]
  have e3 : A * (L * (B * (mulMat m f - mulMat m Pf))) =
      (A * L * B) * mulMat m f - (A * L * B) * mulMat m Pf := by
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
  rw [hP, matD_mul D (A * L) B, matD_mul D A L, hDA, hDL, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc A L (matD D B), hDB, e1, e2, e3, Matrix.mul_sub,
    Matrix.mul_one]
  abel

end Motion

end SkewRestorationClock.Operators
