/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedCoefficientBirth
import SkewCoframeRigidity.Unshifted.Exclusion.Shift
import Mathlib.Algebra.Polynomial.Expand

/-!
# Coherent scalar poles via a parity embedding

The coherent coordinate `H₀` is independent, whereas the physical letter at zero is
one. The parity embedding sends `H_i` to the original odd letter `h_{2i+1}`. On beta
lists, rows become odd and columns even, so an unavailable negative letter never
becomes the fixed unit. This is an injective transport for the coefficient algebra,
not a substitute chart for the original diagram.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open CornerGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity.Coframe

private def birthParityPair {n : ℕ} (P : Profile n) : Profile.BetaPair n where
  xi i := 2 * P.xi i + 1
  zeta j := 2 * P.zeta j
  xi_strictAnti := fun i j h => by
    change 2 * P.xi j + 1 < 2 * P.xi i + 1
    have := P.xi_strictAnti h
    omega
  zeta_strictAnti := fun i j h => by
    change 2 * P.zeta j < 2 * P.zeta i
    have := P.zeta_strictAnti h
    omega
  zeta_last := by rw [P.zeta_last, mul_zero]
  zeta_le_xi_succ := fun i => by have := P.zeta_le_xi_succ i; omega
  xi_last_pos := by have := P.xi_pos (Fin.last n); omega

/-- The coherent-to-physical parity adapter on every literal flag. -/
def birthParityProfile {n : ℕ} (P : Profile n) : Profile n :=
  Profile.ofBetaPair (birthParityPair P)

@[simp] theorem birth_parity_xi {n : ℕ} (P : Profile n) (i : Fin (n + 1)) :
    (birthParityProfile P).xi i = 2 * P.xi i + 1 := by
  exact congrArg (fun B : Profile.BetaPair n => B.xi i)
    (Profile.equivBetaPair.right_inv (birthParityPair P))

@[simp] theorem birth_parity_zeta {n : ℕ} (P : Profile n) (i : Fin (n + 1)) :
    (birthParityProfile P).zeta i = 2 * P.zeta i := by
  exact congrArg (fun B : Profile.BetaPair n => B.zeta i)
    (Profile.equivBetaPair.right_inv (birthParityPair P))

/-- Reflecting around the new true span `2*S+1` again gives odd rows and even
columns, exactly the parity transport of the original opposite reading. -/
theorem birth_parity_rotate {n : ℕ} (P : Profile n) :
    (birthParityProfile P).rotate = birthParityProfile P.rotate := by
  let A := (birthParityProfile P).rotate
  let B := birthParityProfile P.rotate
  have hx (i : Fin (n + 1)) : A.xi i = B.xi i := by
    change (birthParityProfile P).rotate.xi i = (birthParityProfile P.rotate).xi i
    simp only [Profile.xi_rotate, birth_parity_xi, birth_parity_zeta]
    ring
  have hy (i : Fin (n + 1)) : A.zeta i = B.zeta i := by
    change (birthParityProfile P).rotate.zeta i = (birthParityProfile P.rotate).zeta i
    simp only [Profile.zeta_rotate, birth_parity_xi, birth_parity_zeta]
    ring
  apply Profile.ext
  · funext i
    have ha := A.xi_sub_zeta i
    have hb := B.xi_sub_zeta i
    rw [hx i, hy i] at ha
    exact_mod_cast ha.symm.trans hb
  · funext i
    have ha := A.xi_succ_sub_zeta_castSucc i
    have hb := B.xi_succ_sub_zeta_castSucc i
    rw [hx i.succ, hy i.castSucc] at ha
    exact_mod_cast ha.symm.trans hb

/-- The actual injective odd index, including `0 ↦ 1`. -/
def birthOddIndex (i : ℕ) : ℕ+ := ⟨2 * i + 1, by omega⟩

private theorem birthOddIndex_injective : Function.Injective birthOddIndex := by
  intro i j h
  have hn := congrArg (fun k : ℕ+ => (k : ℕ)) h
  change 2 * i + 1 = 2 * j + 1 at hn
  omega

/-- All occurrences of every coherent raw use the same odd physical index. -/
noncomputable def birthOddPolynomial : CohRing →+* Lambda :=
  (MvPolynomial.rename birthOddIndex).toRingHom

private theorem birthOddPolynomial_injective : Function.Injective birthOddPolynomial :=
  MvPolynomial.rename_injective _ birthOddIndex_injective

/-- Coherent fractions, with their actual nonzero denominators, embed in the full
physical field. It is not specialization at any chosen values. -/
noncomputable def birthOddField : CohField →+* actualField :=
  IsFractionRing.lift (g := originalMap.comp birthOddPolynomial)
    (originalMap_injective.comp birthOddPolynomial_injective)

theorem birth_odd_field_injective : Function.Injective birthOddField := birthOddField.injective

@[simp] theorem birth_odd_field_letters (j : ℕ) :
    birthOddField (cohLetters j) = originalMap (MvPolynomial.X (birthOddIndex j)) := by
  unfold birthOddField cohLetters
  rw [IsFractionRing.lift_algebraMap]
  change originalMap (MvPolynomial.rename birthOddIndex (MvPolynomial.X j)) = _
  rw [MvPolynomial.rename_X]

/-- Every full matrix coefficient is preserved, even across a tight negative
raw: `2*(-1)+1=-1`, not zero. Physical `h₀=1` is never changed. -/
theorem birth_odd_field_letter (z : ℤ) :
    birthOddField (letterOf cohLetters z) = originalMap (hh (2 * z + 1)) := by
  by_cases hz : z < 0
  · rw [letterOf_of_neg _ hz, map_zero, hh_of_neg (by omega), map_zero]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hz)
    rw [letterOf_of_nonneg _ (Int.natCast_nonneg j), birth_odd_field_letters]
    have he : 2 * (j : ℤ) + 1 = (birthOddIndex j : ℤ) := by
      change 2 * (j : ℤ) + 1 = ((2 * j + 1 : ℕ) : ℤ)
      push_cast
      ring
    rw [Int.toNat_natCast, he, hh_pnat]

private def birthParityBeta {n : ℕ} (P : Profile n) :=
  profileBetaDiagram (⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩ : SkewGluing.Profile n)

private theorem parity_beta_flags {n : ℕ} (P : Profile n) (i : Fin (n + 1)) :
    (birthParityBeta P).row i = P.xi i ∧ (birthParityBeta P).col i = P.zeta i :=
  ⟨rfl, rfl⟩

private theorem parity_properMatrix_map {n : ℕ} (P : Profile n) :
    properMatrixOf physicalCoframeLetters (birthParityBeta (birthParityProfile P)) =
      (properMatrixOf cohLetters (birthParityBeta P)).map birthOddField := by
  ext i j
  change letterOf physicalCoframeLetters ((birthParityProfile P).xi i.succ -
    (birthParityProfile P).zeta j.castSucc) =
    birthOddField (letterOf cohLetters (P.xi i.succ - P.zeta j.castSucc))
  rw [birth_parity_xi, birth_parity_zeta, birth_odd_field_letter]
  rw [letterOf_physical]
  congr 2
  ring

private theorem parity_topVec_map {n : ℕ} (P : Profile n) :
    topVecOf physicalCoframeLetters (birthParityBeta (birthParityProfile P)) =
      fun i => birthOddField (topVecOf cohLetters (birthParityBeta P) i) := by
  funext i
  change letterOf physicalCoframeLetters ((birthParityProfile P).xi i.succ -
    (birthParityProfile P).zeta (Fin.last n)) =
    birthOddField (letterOf cohLetters (P.xi i.succ - P.zeta (Fin.last n)))
  rw [(birthParityProfile P).zeta_last, P.zeta_last, sub_zero, sub_zero, birth_parity_xi,
    birth_odd_field_letter, letterOf_physical]
  rfl

/-- The exact proper determinant of the transformed profile is the faithful image
of its entire coherent proper determinant. Neither inverse is singular. -/
theorem birth_parity_proper_det {n : ℕ} (P : Profile n) :
    let T := properMatrixOf cohLetters (birthParityBeta P)
    let U := properMatrixOf physicalCoframeLetters (birthParityBeta (birthParityProfile P))
    U.det = birthOddField T.det ∧ U.det ≠ 0 ∧ T.det ≠ 0 := by
  intro T U
  have hm : U = T.map birthOddField := parity_properMatrix_map P
  have he : U.det = birthOddField T.det := by
    rw [hm]
    exact (birthOddField.map_det T).symm
  have hU : U.det ≠ 0 := by
    let Q := birthParityProfile P
    have hM : U = (jtMatrix (fun j : Fin n => Q.xi j.succ)
        (fun j => Q.zeta j.castSucc)).map originalMap := by
      ext i j
      exact letterOf_physical (Q.xi i.succ - Q.zeta j.castSucc)
    rw [hM]
    change (originalMap.mapMatrix (jtMatrix _ _)).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ originalMap_injective).mpr Q.minor_ne_zero
  exact ⟨he, hU, fun hT => hU (by rw [he, hT, map_zero])⟩

private theorem birth_parity_coframe_vec {n : ℕ} (P : Profile n) :
    coframeVecOf physicalCoframeLetters (birthParityBeta (birthParityProfile P)) =
      fun j => birthOddField (coframeVecOf cohLetters (birthParityBeta P) j) := by
  funext j
  unfold coframeVecOf
  rw [parity_properMatrix_map, parity_topVec_map, SkewCoframeRigidity.Unshifted.matrix_inv_map]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.neg_apply, map_neg, map_sum, map_mul]

private theorem parity_col_pos {n : ℕ} (P : Profile n) (i : Fin n) :
    colPos (birthParityBeta (birthParityProfile P)) i = 2 * colPos (birthParityBeta P) i := by
  change ((birthParityProfile P).zeta i.castSucc -
    (birthParityProfile P).zeta (Fin.last n)).toNat =
      2 * (P.zeta i.castSucc - P.zeta (Fin.last n)).toNat
  rw [(birthParityProfile P).zeta_last, P.zeta_last, sub_zero, sub_zero, birth_parity_zeta]
  have h := P.zeta_nonneg i.castSucc
  omega

/-- Exact coframe transport: the external creation coefficient stays one, the
proper outputs use the same faithful fractions, and only the series degree doubles. -/
theorem birth_parity_coframe {n : ℕ} (P : Profile n) :
    physicalCoframe (birthParityBeta (birthParityProfile P)) =
      Polynomial.expand actualField 2
        ((coframeOf cohLetters (birthParityBeta P)).map birthOddField) := by
  unfold physicalCoframe coframeOf
  rw [birth_parity_coframe_vec]
  rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum, map_add, map_one, map_sum]
  apply congrArg (fun f : Polynomial actualField => 1 + f)
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    map_mul, Polynomial.expand_C, map_pow, Polynomial.expand_X, parity_col_pos, pow_mul]

section NormalOrder

open IsDedekindDomain.HeightOneSpectrum WithZero

private noncomputable def birthPhysicalUnitChart :
    actualField →+* FractionRing (Polynomial (OtherField (1 : ℕ+))) :=
  IsFractionRing.lift (g := (algebraMap _ _).comp (splitOverField 1))
    ((IsFractionRing.injective _ _).comp (splitOverField_injective 1))

/-- The original physical valuation at `h₁`, the image of the genuine
coherent unit. The fixed physical letter at zero is not varied. -/
noncomputable def birthPhysicalUnitValuation : Valuation actualField ℤᵐ⁰ :=
  ((Polynomial.idealX (OtherField (1 : ℕ+))).valuation _).comap birthPhysicalUnitChart

private theorem birth_odd_unit_valuation_polynomial (f : CohRing) :
    birthPhysicalUnitValuation (birthOddField (algebraMap CohRing CohField f)) =
      coherentUnitValuation (algebraMap CohRing CohField f) := by
  rw [birthOddField, IsFractionRing.lift_algebraMap]
  change (Polynomial.idealX (OtherField (1 : ℕ+))).valuation _
    (birthPhysicalUnitChart (originalMap (birthOddPolynomial f))) = _
  unfold birthPhysicalUnitChart originalMap
  rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, valuation_of_algebraMap]
  exact coherent_unit_valuation_of_rename birthOddIndex birthOddIndex_injective rfl f

/-- Every coherent fraction has exactly the same normal order after the
faithful odd-letter embedding, including identically zero coefficients. -/
theorem birth_odd_unit_valuation (x : CohField) :
    birthPhysicalUnitValuation (birthOddField x) = coherentUnitValuation x := by
  obtain ⟨f, g, _, rfl⟩ := IsFractionRing.div_surjective CohRing x
  simp only [map_div₀, birth_odd_unit_valuation_polynomial]

/-- In the intact product, degree `k` of the genuine coherent coframes and
degree `2*k` of the corresponding physical coframes have the same normal
order. This applies in particular to the original two directed readings. -/
theorem birth_parity_product_normal_order {n m : ℕ} (P : Profile n) (Q : Profile m)
    (k : ℕ) :
    birthPhysicalUnitValuation
      ((physicalCoframe (birthParityBeta (birthParityProfile P)) *
        physicalCoframe (birthParityBeta (birthParityProfile Q))).coeff (2 * k)) =
      coherentUnitValuation
        ((coframeOf cohLetters (birthParityBeta P) *
          coframeOf cohLetters (birthParityBeta Q)).coeff k) := by
  rw [birth_parity_coframe, birth_parity_coframe, ← map_mul, ← Polynomial.map_mul,
    Polynomial.coeff_expand_mul' (by decide : 0 < 2), Polynomial.coeff_map,
    birth_odd_unit_valuation]

end NormalOrder

end SkewRestorationBash
