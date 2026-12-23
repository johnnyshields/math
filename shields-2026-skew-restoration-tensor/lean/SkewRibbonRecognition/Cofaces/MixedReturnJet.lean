-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedReturnJet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedReturnJet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedReturnJet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.PieceSpecialize
import SkewRibbonRecognition.Comparison.SubstitutionChainFin
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The linear returned-letter coefficient

Formalizes `ph:intercept-exclusion`: in positive weight `p`, the linear returned term
of the whole mixed substitution is the clock derivative times `-R_p`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison
open SkewGluing MvPolynomial PowerSeries

section Tail
noncomputable local instance (priority := 2000) oreAlgRetDeriv {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

private theorem retDer_tail (L : LandingData) (p : ℕ) (hp : 1 ≤ p) (hpM : p ≤ L.M) :
    serDer (partialField (.inr (.inr (.inr p)) : LandingCoords L)) (returnedTail L) =
      PowerSeries.X ^ p := by
  classical
  ext n
  rw [coeff_serDer, returnedTail, map_sum, map_sum, Finset.sum_eq_single p]
  · rw [PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_X_pow]
    split_ifs with h
    · change partialField (.inr (.inr (.inr p)) : LandingCoords L) (landingR L p) = 1
      rw [show landingR L p = landingX L (.inr (.inr (.inr p))) from rfl,
        partialField_landingX, ite_eq_left rfl]
    · exact map_zero _
  · intro ℓ _ hℓ
    rw [PowerSeries.coeff_C_mul_X_pow]
    split_ifs
    · rw [show landingR L ℓ = landingX L (.inr (.inr (.inr ℓ))) from rfl,
        partialField_landingX, ite_eq_right (by simpa using hℓ.symm)]
    · exact map_zero _
  · exact fun h => (h (Finset.mem_Icc.mpr ⟨hp,hpM⟩)).elim

end Tail

set_option maxHeartbeats 1600000 in
/-- The returned-letter derivative of the degree matching that letter reads just
one clock derivative in the neutral field. -/
theorem partialField_returned_coeff_mixedTwistMap (L : LandingData) (s p : ℕ)
    (hp : 1 ≤ p) (hpM : p ≤ L.M) (x : CoordField (FineCoords L)) :
    partialField (.inr (.inr (.inr p)) : LandingCoords L)
      (PowerSeries.coeff p (mixedTwistMap L s x)) =
      -fineMap L (partialField (clockG L s) x) := by
  classical
  have hu0 := mixedCoord_unit L s
  have hglob (q : MvPolynomial (FineCoords L) ℚ) :
      mixedTwistMap L s (algebraMap _ _ q) = MvPolynomial.aeval (mixedCoord L s) q :=
    wholeSubst_algebraMap _ _ q
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have hA (q : MvPolynomial (FineCoords L) ℚ) :
      MvPolynomial.aeval (mixedCoord L s) q =
        mixedTwistMap L s (algebraMap _ _ q) := by
    rw [hglob]
    simp only [MvPolynomial.aeval_def]
    exact congrArg (fun g => MvPolynomial.eval₂Hom g (mixedCoord L s) q) (RingHom.ext_rat _ _)
  have hu : ∀ q ∈ nonZeroDivisors (MvPolynomial (FineCoords L) ℚ),
      IsUnit (MvPolynomial.aeval (mixedCoord L s) q) := by
    intro q hq
    rw [hA, hglob]
    exact hu0 q hq
  have heq : mixedTwistMap L s = wholeSubst (MvPolynomial.aeval (mixedCoord L s)) hu :=
    IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (FineCoords L) ℚ))
      (RingHom.ext fun q => by
        change mixedTwistMap L s (algebraMap _ _ q) =
          wholeSubst (MvPolynomial.aeval (mixedCoord L s)) hu (algebraMap _ _ q)
        rw [wholeSubst_algebraMap, hA])
  let c : LandingCoords L := .inr (.inr (.inr p))
  let D := serDer (partialField c)
  have hC (a : CoordField (LandingCoords L)) : D (PowerSeries.C a) = PowerSeries.C (partialField c a) := by
    ext n
    rw [show D = serDer (partialField c) from rfl, coeff_serDer, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs <;> simp
  have hf (j : FineCoords L) : D (mixedCoord L s j) =
      if j = clockG L s then -(PowerSeries.X ^ p) else 0 := by
    have hn : c ≠ fineEmb L j := fun h =>
      (mem_range_fineEmb L (fineEmb L j)).mp ⟨j,rfl⟩ p h.symm
    unfold mixedCoord
    rw [map_sub, hC, partialField_coordElt, ite_eq_right hn, map_zero, zero_sub]
    split_ifs with hj
    · rw [show D (returnedTail L) = PowerSeries.X ^ p from retDer_tail L p hp hpM]
    · rw [map_zero, neg_zero]
  have hconst (q : ℚ) : D (algebraMap ℚ (PowerSeries (CoordField (LandingCoords L))) q) = 0 := by
    rw [PowerSeries.algebraMap_apply, hC, (partialField c).map_algebraMap, map_zero]
  have hleib (a b : PowerSeries (CoordField (LandingCoords L))) : D (a*b) = a*D b + b*D a := by
    exact (Derivation.leibniz D a b)
  have hchain := derivation_wholeSubst_fin_fun D (fun a b => map_add D a b) hleib hconst
    (mixedCoord L s) hu {clockG L s}
    (fun j hj => by rw [hf, ite_eq_right (by simpa using hj)]) x
  rw [← heq] at hchain
  rw [Finset.sum_singleton, hf, ite_eq_left rfl, mul_neg] at hchain
  have he := congrArg (PowerSeries.coeff p) hchain
  change PowerSeries.coeff p (serDer (partialField c) (mixedTwistMap L s x)) = _ at he
  rw [coeff_serDer, map_neg, mul_comm, PowerSeries.coeff_X_pow_mul', ite_eq_left (le_rfl : p ≤ p),
    Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_mixedTwistMap] at he
  exact he

noncomputable def epsLetters (L : LandingData) :
    MvPolynomial ℕ+ (CoordField (FineCoords L)) →+* Polynomial (CoordField (LandingCoords L)) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (fineMap L))
    (fun ℓ : ℕ+ => Polynomial.X * Polynomial.C (landingR L ℓ))

private theorem epsLetters_coeff_one_weighted (L : LandingData) (i : ℕ+)
    (P : MvPolynomial ℕ+ (CoordField (FineCoords L))) (hP : P.IsWeightedHomogeneous retWt i) :
    (epsLetters L P).coeff 1 = fineMap L (P.coeff (Finsupp.single i 1)) * landingR L i := by
  classical
  induction hP using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ip iq =>
    rw [map_add, Polynomial.coeff_add, ip, iq]
    change _ = fineMap L (p.coeff _ + q.coeff _) * landingR L i
    rw [map_add, add_mul]
  | monomial d a hd =>
    by_cases hdeg : d.degree = 1
    · have hm : d ∈ {m : ℕ+ →₀ ℕ | m.degree = 1} := hdeg
      rw [← Finsupp.range_single_one] at hm
      obtain ⟨j, rfl⟩ := hm
      have hji : j = i := Subtype.ext (by rwa [Finsupp.weight_single, one_smul] at hd)
      subst j
      change (MvPolynomial.eval₂ (Polynomial.C.comp (fineMap L))
        (fun ℓ : ℕ+ => Polynomial.X * Polynomial.C (landingR L ℓ))
        (monomial (Finsupp.single i 1) a)).coeff 1 = _
      rw [MvPolynomial.eval₂_monomial, Finsupp.prod_single_index (by simp)]
      simp only [RingHom.comp_apply, pow_one, MvPolynomial.coeff_monomial]
      rw [mul_left_comm, ← map_mul, mul_comm Polynomial.X, Polynomial.coeff_C_mul_X]
      simp
    · have hn : d ≠ Finsupp.single i 1 := fun h => hdeg (by simp [h])
      rw [MvPolynomial.coeff_monomial, ite_eq_right hn, map_zero, zero_mul]
      change (MvPolynomial.eval₂ (Polynomial.C.comp (fineMap L))
        (fun ℓ : ℕ+ => Polynomial.X * Polynomial.C (landingR L ℓ)) (monomial d a)).coeff 1 = 0
      rw [MvPolynomial.eval₂_monomial]
      simp only [RingHom.comp_apply, mul_pow, Finsupp.prod_mul]
      rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
      simp only [Finsupp.prod, ← map_pow, ← map_prod, ← Finsupp.degree_apply]
      rw [mul_comm (Polynomial.X ^ d.degree), ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right (Ne.symm hdeg)]

private theorem returned_der_eval (L : LandingData) (i : ℕ+)
    (P : MvPolynomial ℕ+ (CoordField (FineCoords L))) :
    partialField (.inr (.inr (.inr (i : ℕ))) : LandingCoords L)
        (P.eval₂ (fineMap L) (returnedLetters L)) =
      (pderiv i P).eval₂ (fineMap L) (returnedLetters L) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂_C, returned_der_fine, pderiv_C, MvPolynomial.eval₂_zero]
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p j hp =>
    let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hp, pderiv_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    have h : partialField (.inr (.inr (.inr (i : ℕ))) : LandingCoords L)
          (returnedLetters L j) = (pderiv i (X j : MvPolynomial ℕ+ (CoordField (FineCoords L)))).eval₂
            (fineMap L) (returnedLetters L) := by
      change partialField _ (landingX L (.inr (.inr (.inr (j : ℕ))))) = _
      rw [partialField_landingX]
      by_cases hij : i = j
      · subst j; simp
      · have hval : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Subtype.ext h)
        simp [hval, Ne.symm hij]
    rw [h]
    ring

theorem epsLetters_repPoly_coeff_one (L : LandingData) (s p : ℕ)
    (hp : 1 ≤ p) (hpM : p ≤ L.M) (x : CoordField (FineCoords L)) :
    (epsLetters L (repPoly L s x p)).coeff 1 =
      -fineMap L (partialField (clockG L s) x) * landingR L p := by
  classical
  let i : ℕ+ := ⟨p, hp⟩
  obtain ⟨hP, hPe⟩ := repPoly_spec (L := L) s x p
  let P := repPoly L s x p
  have hD := hP.pderiv (i := i) (n' := 0) (by simp [retWt, i])
  have hconst : pderiv i P = MvPolynomial.C (P.coeff (Finsupp.single i 1)) := by
    ext d
    by_cases h : d = 0
    · subst d; simp [coeff_pderiv]
    · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm h), hD.coeff_eq_zero]
      intro hz
      obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
        by_contra! hz'
        exact h (by ext j; simpa using hz' j)
      have hle := Finsupp.le_weight_of_ne_zero' retWt hj
      rw [hz] at hle
      exact (Nat.not_le_of_gt j.pos) hle
  have hread := returned_der_eval L i P
  rw [hPe, hconst, MvPolynomial.eval₂_C] at hread
  change partialField (.inr (.inr (.inr p)) : LandingCoords L)
    (PowerSeries.coeff p (mixedTwistMap L s x)) = _ at hread
  rw [partialField_returned_coeff_mixedTwistMap L s p hp hpM] at hread
  rw [epsLetters_coeff_one_weighted L i P hP, ← hread]
  rfl

end SkewRibbonRecognition.Comparison
