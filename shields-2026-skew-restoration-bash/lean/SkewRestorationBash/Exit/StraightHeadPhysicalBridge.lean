/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PhysicalRawShift
import SkewRestorationBash.Exit.StraightHeadPhysicalLogDeriv
import SkewRestorationBash.Exit.StraightHeadCentralIdentities

/-!
# From the physical raw field to polynomials in the raws

The physical field `CohField` is the fraction field of `CohRing = ℚ[H₀, H₁, …]`, with the raw
letters `h_k = H_k` for `k ≥ 1`.  The derivative `letterDeriv t` restricts on `CohRing` to the
partial derivative `pderiv t`, and the physical Toeplitz entries are the images of the
polynomial entries `h_0 = 1`, `h_k = H_k` (`k > 0`), `h_k = 0` (`k < 0`).  Since the fraction
field map is injective, an identity between physical determinants and their derivatives pulls back
to an identity of polynomials.

No instance with non-empty central boards was found to test the paired identity numerically: among
pure-cell composites with an ordinary mark in a nontrivial Schur class, the smallest has area 15,
and there every central board is empty.  The hypotheses of the theorems below (integrality, unit
coefficients, positivity at a rational point) are therefore checked on the boards themselves, not
through such an instance.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField CohRing cohLetters letterOf)
open SkewCoframeRigidity.FixedCap (letterDeriv letterDeriv_mul letterDeriv_one
  letterDeriv_apply_letter letterDeriv_eq_zero_of_mem)

/-- The embedding of the coherent ring into the physical raw field. -/
noncomputable abbrev physEval : CohRing →+* CohField := algebraMap CohRing CohField

theorem physEval_injective : Function.Injective physEval :=
  IsFractionRing.injective CohRing CohField

/-- The polynomial raws with the physical conventions `h_0 = 1`, `h_k = H_k` for `k > 0`. -/
noncomputable def hGen (k : ℕ) : CohRing := if k = 0 then 1 else MvPolynomial.X k

theorem physEval_hGen (k : ℕ) : physEval (hGen k) = physicalLetters k := by
  unfold hGen physicalLetters cohLetters
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk]

theorem physEval_letterOf (n : ℤ) : physEval (letterOf hGen n) = letterOf physicalLetters n := by
  unfold letterOf
  by_cases hn : n < 0
  · simp [hn]
  · simp [hn, physEval_hGen]

/-- The partial derivative in a letter restricts to `pderiv` on the coherent ring. -/
theorem letterDeriv_physEval (t : ℕ) (p : CohRing) :
    letterDeriv t (physEval p) = physEval (MvPolynomial.pderiv t p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.pderiv_C, map_zero]
    apply letterDeriv_eq_zero_of_mem
    have : physEval (MvPolynomial.C a) = (a : CohField) := by
      have h1 : physEval (MvPolynomial.C a) = algebraMap ℚ CohField a := by
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      rw [h1]
      exact eq_ratCast (algebraMap ℚ CohField) a
    rw [this]
    exact SubfieldClass.ratCast_mem _ a
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p n hp =>
    rw [map_mul, letterDeriv_mul, hp, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
    have hX : physEval (MvPolynomial.X n) = cohLetters n := rfl
    rw [hX, letterDeriv_apply_letter, MvPolynomial.pderiv_X]
    by_cases h : n = t
    · subst h; simp [Pi.single_apply]; ring
    · simp [Pi.single_apply, h, Ne.symm h]
      ring

/-- The polynomial board on the rows `rows` and columns `cols`, with the physical conventions. -/
noncomputable def polyBoard {I : Type*} (rows cols : I → ℕ) : Matrix I I CohRing :=
  Matrix.of fun a b => letterOf hGen ((rows a : ℤ) - (cols b : ℤ))

/-- The physical board is the image of the polynomial board. -/
theorem physical_board_eq_map {n : ℕ} {I : Type*} (rows cols : I ↪ Fin n) :
    (physicalRawMatrix n).submatrix rows cols =
      (polyBoard (fun a => (rows a).val) (fun b => (cols b).val)).map physEval := by
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.map_apply, polyBoard, Matrix.of_apply,
    physical_raw_matrix_apply, physEval_letterOf]

/-- The physical board determinant is the image of the polynomial board determinant. -/
theorem physical_board_det_eq {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (rows cols : I ↪ Fin n) :
    ((physicalRawMatrix n).submatrix rows cols).det =
      physEval (polyBoard (fun a => (rows a).val) (fun b => (cols b).val)).det := by
  rw [physical_board_eq_map, RingHom.map_det, RingHom.mapMatrix_apply]

/-- An identity between physical logarithmic derivatives pulls back to polynomials. -/
theorem polynomial_logeq_of_physical (P Q D : CohRing) (t : ℕ)
    (h : physEval (P * Q) * letterDeriv t (physEval (D * D)) =
      physEval (D * D) * letterDeriv t (physEval (P * Q))) :
    (P * Q) * MvPolynomial.pderiv t (D * D) = (D * D) * MvPolynomial.pderiv t (P * Q) := by
  apply physEval_injective
  rw [letterDeriv_physEval, letterDeriv_physEval] at h
  simpa only [map_mul] using h

/-- The polynomial board does not involve the coherent variable `H₀`. -/
theorem pderiv_zero_det_polyBoard {I : Type*} [Fintype I] [DecidableEq I] (rows cols : I → ℕ) :
    MvPolynomial.pderiv 0 (polyBoard rows cols).det = 0 := by
  rw [Matrix.derivation_det_eq_trace]
  have : (polyBoard rows cols).map (MvPolynomial.pderiv (R := ℚ) (0 : ℕ)) = 0 := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.map_apply, polyBoard, Matrix.of_apply, Matrix.zero_apply, letterOf]
    by_cases hn : ((rows a : ℤ) - (cols b : ℤ)) < 0
    · simp [hn]
    · simp only [hn, if_false, hGen]
      by_cases hk : ((rows a : ℤ) - (cols b : ℤ)).toNat = 0
      · simp [hk]
      · simp only [hk, if_false, MvPolynomial.pderiv_X]
        simp [Pi.single_apply]
        omega
  rw [this]
  simp

/-- The paired determinant identity for polynomial determinants, from the physical
logarithmic-derivative identity in every positive raw. -/
theorem central_det_identity_physical (P Q D : CohRing) (hPQ : P * Q ≠ 0) (hD : D * D ≠ 0)
    (h0 : MvPolynomial.pderiv 0 (P * Q) = 0) (hD0 : MvPolynomial.pderiv 0 (D * D) = 0)
    (hphys : ∀ t : ℕ, 0 < t → physEval (P * Q) * letterDeriv t (physEval (D * D)) =
      physEval (D * D) * letterDeriv t (physEval (P * Q)))
    (hint : ∀ m, ∃ z : ℤ, (P * Q).coeff m = z) (hintD : ∀ m, ∃ z : ℤ, (D * D).coeff m = z)
    (hone : ∃ m, (P * Q).coeff m = 1) (honeD : ∃ m, (D * D).coeff m = 1)
    (hnn : ∀ m, 0 ≤ (P * Q).coeff m) : P * Q = D * D := by
  apply central_det_identity_of_log_derivs P Q D hPQ hD _ hint hintD hone honeD hnn
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [h0, hD0]
    ring
  · exact polynomial_logeq_of_physical P Q D t (hphys t (Nat.pos_of_ne_zero ht))

/-- A polynomial with integer coefficients. -/
def IntPoly (P : CohRing) : Prop :=
  ∃ P' : MvPolynomial ℕ ℤ, MvPolynomial.map (Int.castRingHom ℚ) P' = P

theorem IntPoly.mul {P Q : CohRing} (hP : IntPoly P) (hQ : IntPoly Q) : IntPoly (P * Q) := by
  obtain ⟨P', rfl⟩ := hP
  obtain ⟨Q', rfl⟩ := hQ
  exact ⟨P' * Q', by rw [map_mul]⟩

theorem IntPoly.coeff {P : CohRing} (hP : IntPoly P) (m : ℕ →₀ ℕ) : ∃ z : ℤ, P.coeff m = z := by
  obtain ⟨P', rfl⟩ := hP
  exact ⟨P'.coeff m, by rw [MvPolynomial.coeff_map]; simp⟩

/-- The determinant of a polynomial board has integer coefficients. -/
theorem polyBoard_det_intPoly {I : Type*} [Fintype I] [DecidableEq I] (rows cols : I → ℕ) :
    IntPoly (polyBoard rows cols).det := by
  let hZ : ℕ → MvPolynomial ℕ ℤ := fun k => if k = 0 then 1 else MvPolynomial.X k
  let BZ : Matrix I I (MvPolynomial ℕ ℤ) :=
    Matrix.of fun a b => letterOf hZ ((rows a : ℤ) - (cols b : ℤ))
  refine ⟨BZ.det, ?_⟩
  have : (MvPolynomial.map (Int.castRingHom ℚ)).mapMatrix BZ = polyBoard rows cols := by
    refine Matrix.ext fun a b => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, polyBoard, Matrix.of_apply, BZ, letterOf]
    by_cases hn : ((rows a : ℤ) - (cols b : ℤ)) < 0
    · simp [hn]
    · simp only [hn, if_false, hZ, hGen]
      by_cases hk : ((rows a : ℤ) - (cols b : ℤ)).toNat = 0
      · simp [hk]
      · simp [hk]
        split_ifs <;> simp
  rw [← this, ← RingHom.map_det]

/-- The paired determinant identity from the physical logarithmic-derivative identity, with
integrality automatic, unit coefficients, and the sign fixed by positivity at a rational point. -/
theorem central_det_identity_physical_pos (P Q D : CohRing) (hP : IntPoly P) (hQ : IntPoly Q)
    (hD' : IntPoly D) (hPQ : P * Q ≠ 0) (hD : D * D ≠ 0)
    (h0 : MvPolynomial.pderiv 0 (P * Q) = 0) (hD0 : MvPolynomial.pderiv 0 (D * D) = 0)
    (hphys : ∀ t : ℕ, 0 < t → physEval (P * Q) * letterDeriv t (physEval (D * D)) =
      physEval (D * D) * letterDeriv t (physEval (P * Q)))
    (hone : ∃ m, (P * Q).coeff m = 1 ∨ (P * Q).coeff m = -1)
    (honeD : ∃ m, (D * D).coeff m = 1 ∨ (D * D).coeff m = -1)
    (a : ℕ → ℚ) (hPa : 0 < MvPolynomial.eval a (P * Q))
    (hDa : 0 < MvPolynomial.eval a (D * D)) : P * Q = D * D := by
  apply central_det_identity_of_log_derivs_pos P Q D hPQ hD _ (hP.mul hQ).coeff (hD'.mul hD').coeff
    hone honeD a hPa hDa
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [h0, hD0]
    ring
  · exact polynomial_logeq_of_physical P Q D t (hphys t (Nat.pos_of_ne_zero ht))

