-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedTwistGraded.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedTwistGraded.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedTwistGraded.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.GradedSeries
import SkewRibbonRecognition.Comparison.LandingMixed5Whole
import SkewRibbonRecognition.Cofaces.MixedThetaTwist
import SkewRibbonRecognition.Comparison.CoarseIndependence

/-!
# The substituted fine field is graded by the returned letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` (the whole moving
substitution, graded by `wt_c(H_i) = i`): for every element `x` of the fine field, the
coefficient `[u^q]` of `ψ(x)`, `ψ = mixedTwistMap`, is the value at the returned coordinates
`R_1, …, R_M` of a weighted homogeneous polynomial of weight `q` over the fine field
(`wt R_ℓ = ℓ`).  Inverses are retained: each denominator has nonzero constant term.

* `graded_returnedTail`, `graded_mixedCoord`, `graded_mixedTwistMap`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries MvPolynomial SkewRibbonRecognition

variable {L : LandingData}

/-- The returned letters `R_ℓ`, `ℓ ≥ 1`. -/
noncomputable def returnedLetters (L : LandingData) : ℕ+ → CoordField (LandingCoords L) :=
  fun ℓ => landingR L ℓ

/-- The weight `ℓ` of the letter `R_ℓ`. -/
def retWt : ℕ+ → ℕ := fun ℓ => ℓ

theorem graded_returnedTail :
    Graded (fineMap L) retWt (returnedLetters L) (returnedTail L) := by
  unfold returnedTail
  refine graded_sum _ _ fun ℓ hℓ => ?_
  intro q
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs with h
  · have hl := Finset.mem_Icc.mp hℓ
    subst h
    have := Sq_letter (f := fineMap L) (wt := retWt) (R := returnedLetters L) ⟨q, by omega⟩
    simpa [returnedLetters, retWt] using this
  · simpa using Sq_zero (f := fineMap L) (wt := retWt) (R := returnedLetters L) q

open Classical in
theorem graded_mixedCoord (s : ℕ) (c : FineCoords L) :
    Graded (fineMap L) retWt (returnedLetters L) (mixedCoord L s c) := by
  unfold mixedCoord
  apply graded_sub
  · have := graded_C (f := fineMap L) (wt := retWt) (R := returnedLetters L) (coordElt c)
    rwa [fineMap_coordElt] at this
  · split_ifs
    · exact graded_returnedTail
    · intro q; simpa using Sq_zero (f := fineMap L) (wt := retWt) (R := returnedLetters L) q

theorem graded_aeval_mixedCoord (s : ℕ) (p : MvPolynomial (FineCoords L) ℚ) :
    Graded (fineMap L) retWt (returnedLetters L) (MvPolynomial.aeval (mixedCoord L s) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    have e : algebraMap ℚ (PowerSeries (CoordField (LandingCoords L))) a
        = PowerSeries.C (fineMap L (a : CoordField (FineCoords L))) := by
      rw [PowerSeries.algebraMap_apply, map_ratCast]
      congr 1
    rw [e]
    exact graded_C _
  | add p q hp hq => rw [map_add]; exact graded_add hp hq
  | mul_X p c hp => rw [map_mul, MvPolynomial.aeval_X]; exact graded_mul hp (graded_mixedCoord s c)

/-- **The returned letters are algebraically independent over the fine field.** -/
theorem returnedLetters_independent :
    Function.Injective (MvPolynomial.eval₂ (fineMap L) (returnedLetters L)) := by
  classical
  letI : Algebra (CoordField (FineCoords L)) (CoordField (LandingCoords L)) :=
    (fineMap L).toAlgebra
  have hbase := algebraicIndependent_coordElt_compl (fineEmb L)
    (fun i => fineMap_coordElt L i)
  have hcomp := hbase.comp (fun i : ℕ+ =>
    (⟨.inr (.inr (.inr (i : ℕ))), (by
      intro hmem
      exact (mem_range_fineEmb L _).mp hmem (i : ℕ) rfl)⟩ :
        ↥(Set.range (fineEmb L))ᶜ)) (by
    intro a b h
    have := congrArg Subtype.val h
    simp only [Sum.inr.injEq] at this
    exact PNat.coe_injective this)
  intro P Q h
  apply hcomp
  exact h

/-- **`[u^q] ψ(x)` is a weighted homogeneous polynomial of weight `q` in the returned letters.** -/
theorem graded_mixedTwistMap (s : ℕ) (x : CoordField (FineCoords L)) :
    Graded (fineMap L) retWt (returnedLetters L) (mixedTwistMap L s x) := by
  have hpoly : ∀ p : MvPolynomial (FineCoords L) ℚ,
      Graded (fineMap L) retWt (returnedLetters L)
        (mixedTwistMap L s (algebraMap (MvPolynomial (FineCoords L) ℚ) _ p)) := fun p => by
    unfold mixedTwistMap
    rw [wholeSubst_algebraMap]
    exact graded_aeval_mixedCoord s p
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (FineCoords L) ℚ) x
  have hbne : algebraMap (MvPolynomial (FineCoords L) ℚ) (CoordField (FineCoords L)) b ≠ 0 := by
    have : b ≠ 0 := nonZeroDivisors.ne_zero hb
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr this
  set bb := algebraMap (MvPolynomial (FineCoords L) ℚ) (CoordField (FineCoords L)) b with hbb
  have hc : PowerSeries.constantCoeff (mixedTwistMap L s bb) = fineMap L bb :=
    constantCoeff_mixedTwistMap s bb
  have hinv : mixedTwistMap L s (bb⁻¹) = (mixedTwistMap L s bb)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one]
    · rw [← map_mul, inv_mul_cancel₀ hbne, map_one]
    · rw [hc]; exact (map_ne_zero_iff _ (fineMap L).injective).mpr hbne
  rw [div_eq_mul_inv, map_mul, hinv]
  exact graded_mul (hpoly a) (graded_inv (hpoly b) _ hc)

/-- **`T_n(H_R)` is a sum of its weight components.**  The weight-`p` component of `T_n(H_R)` is
`[u^p] ψ(T_{n-p}(ϑ))`, a weighted homogeneous polynomial of weight `p` in the returned letters
over the fine field. -/
theorem mixedThetaRecord_graded (s t : ℕ) (hmix : L.μ.case.IsMixed)
    (hs : s ∈ lowGPositions L t) (hr : L.μ.period.toNat ≠ 0) {k : ℕ} (B₀ C₀ : Fin k → ℕ)
    (σ : Fin k) (β : ℕ)
    (hl : MixedWholeLists L (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hBβ : ∀ b, (B₀ b : ℤ) - β < (L.μ.period.toNat : ℤ)) (n : ℕ) :
    mixedThetaRecord L s t L.μ.period.toNat B₀ C₀ σ β n
      = ∑ p ∈ Finset.range (n + 1), PowerSeries.coeff p (mixedTwistMap L s
          (PowerSeries.coeff (n - p) (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β : ℤ)))) ∧
      ∀ p, PowerSeries.coeff p (mixedTwistMap L s
          (PowerSeries.coeff (n - p) (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β : ℤ))))
        ∈ Sq (fineMap L) retWt (returnedLetters L) p := by
  refine ⟨?_, fun p => graded_mixedTwistMap s _ p⟩
  rw [mixedThetaRecord_eq_twist s t hmix hs hr B₀ C₀ σ β hl hD hBβ n]
  set Tm : ℕ → CoordField (FineCoords L) := fun m => PowerSeries.coeff m
    (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) σ (β : ℤ)) with hTm
  have hr := Finset.sum_range_reflect
    (fun m => PowerSeries.coeff (n - m) (mixedTwistMap L s (Tm m))) (n + 1)
  rw [← hr]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have e1 : n + 1 - 1 - j = n - j := by omega
  have e2 : n - (n - j) = j := by omega
  simp only [e1, e2, hTm]

/-- **Weight components of the substituted data are independent.**  A vanishing sum of weight
components `y_p ∈ Sq p` (distinct weights `p`) has every component zero. -/
theorem weight_components_eq_zero (S : Finset ℕ) (y : ℕ → CoordField (LandingCoords L))
    (hy : ∀ p ∈ S, y p ∈ Sq (fineMap L) retWt (returnedLetters L) p) (h : ∑ p ∈ S, y p = 0) :
    ∀ p ∈ S, y p = 0 :=
  Sq_sum_eq_zero returnedLetters_independent S y hy h

end SkewRibbonRecognition.Comparison
