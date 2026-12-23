-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedArrayGraded.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedArrayGraded.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedArrayGraded.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedTwistGraded
import SkewRibbonRecognition.Cofaces.MixedBaselineJ
import SkewRibbonRecognition.Comparison.LandingFirstRespArray

/-!
# The mixed coarse array is graded by the returned letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("the ungraded
complete prefixes `C(a,D)`, `J_b`"): the difference of the two coarse adjugates, evaluated at the
actual mixed point, `ΔA(j,k)`, is the value at the returned letters `R_ℓ` (weight `ℓ`) of a
weighted homogeneous polynomial of weight `|V| - (j - k)` over the fine field.  Hence the prefix
sums `C(a,D)` have weight `|V| - D`, and `J_b = ∑_D C(b,D) H_{D+b-1}` has weight `|V| + b - 1`.

* `landingEvMix_Sq`: the evaluation `landingEvMix` sends a weighted homogeneous coherent
  polynomial of weight `d` into `Sq d`.
* `mixedArray_Sq`: `ΔA(j,k) ∈ Sq (|V| - j + k)`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries MvPolynomial SkewGluing Endpoints SkewRibbonRecognition

variable {L : LandingData}

/-- The weights of the coherent coordinates in `ℕ`: `0` at `ρ`, `ℓ` at `x_ℓ`. -/
def coordWt : Option ℕ+ → ℕ
  | none => 0
  | some ℓ => (ℓ : ℕ)

theorem landingEvMix_C (s : ℕ) (a : ℚ) :
    landingEvMix L s (MvPolynomial.C a) = fineMap L (a : CoordField (FineCoords L)) := by
  have h := congrArg (fun g : ℚ →+* CoordField (LandingCoords L) => g a)
    (RingHom.ext_rat ((landingEvMix L s).comp (MvPolynomial.C : ℚ →+* CoordRing))
      ((fineMap L).comp (Rat.castHom (CoordField (FineCoords L)))))
  exact h

theorem landingEvMix_gen_Sq (s : ℕ) (o : Option ℕ+) :
    landingEvMix L s (MvPolynomial.X o) ∈
      Sq (fineMap L) retWt (returnedLetters L) (coordWt o) := by
  cases o with
  | none =>
    have h := Sq_const (f := fineMap L) (wt := retWt) (R := returnedLetters L)
      (-(coordElt (clockG L s) : CoordField (FineCoords L)))
    have e : -landingX L (.inr (.inr (.inl (.inr s)))) =
        fineMap L (-(coordElt (clockG L s))) := by
      rw [map_neg, fineMap_coordElt, fineEmb_clockG]; rfl
    rw [landingEvMix_rho, e]
    exact h
  | some ℓ =>
    rw [landingEvMix_x]
    exact Sq_letter (f := fineMap L) (wt := retWt) (R := returnedLetters L) ℓ

/-- **A weighted homogeneous coherent polynomial evaluates into the weight component.** -/
theorem landingEvMix_Sq (s : ℕ) (p : CoordRing) (d : ℤ)
    (hp : IsWeightedHomogeneous coordWeight p d) :
    landingEvMix L s p ∈ Sq (fineMap L) retWt (returnedLetters L) d.toNat := by
  classical
  have hwt : ∀ m : Option ℕ+ →₀ ℕ, Finsupp.weight coordWeight m =
      ((m.sum fun o e => e * coordWt o : ℕ) : ℤ) := fun m => by
    rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
    push_cast
    refine Finset.sum_congr rfl fun o _ => ?_
    cases o <;> simp [coordWeight, coordWt]
  by_cases hd : d < 0
  · have : p = 0 := by
      ext m
      by_contra hm
      have := hp hm
      rw [hwt] at this
      omega
    rw [this, map_zero]
    exact Sq_zero _
  · rw [p.as_sum, map_sum]
    have hsum : ∀ m ∈ p.support, landingEvMix L s (MvPolynomial.monomial m (p.coeff m)) ∈
        Sq (fineMap L) retWt (returnedLetters L) d.toNat := by
      intro m hm
      have hmd := hp (MvPolynomial.mem_support_iff.mp hm)
      rw [hwt] at hmd
      have hm' : (m.sum fun o e => e * coordWt o) = d.toNat := by omega
      rw [MvPolynomial.monomial_eq, map_mul, landingEvMix_C, map_finsuppProd]
      have h0 := Sq_const (f := fineMap L) (wt := retWt) (R := returnedLetters L)
        (p.coeff m : CoordField (FineCoords L))
      have h1 := Sq_prod (f := fineMap L) (wt := retWt) (R := returnedLetters L) m.support
        (fun o => landingEvMix L s (MvPolynomial.X o) ^ m o) (fun o => m o * coordWt o)
        (fun o _ => Sq_pow (landingEvMix_gen_Sq s o) (m o))
      have := Sq_mul h0 h1
      rw [← hm', Finsupp.sum]
      simpa [Finsupp.prod] using this
    exact Sq_sum _ _ hsum

/-- **`ΔA(j,k)` is the value of a weighted homogeneous polynomial of weight `|V| - (j - k)`.** -/
theorem mixedArray_Sq (s : ℕ) (j k : ℕ) :
    mixedArray L s j k ∈ Sq (fineMap L) retWt (returnedLetters L)
      (arrayWeight L ((j : ℤ) - k)).toNat := by
  classical
  unfold mixedArray evalOne
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  refine Sq_sum _ _ fun i _ => ?_
  rw [one_pow, mul_one]
  have h := gradeDiff_weighted (landing_schur_eq L) i (j : ℤ) k
  have hmem := landingEvMix_Sq (L := L) s _ _ h
  have e : arrayWeight L ((j : ℤ) - k) = areaOf (betaDiagramOf (cellProfile L.V).2) - j + k := by
    unfold arrayWeight landingArea; ring
  rw [e]
  have e2 : (absAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ) -
      absAdj (cellProfile L.V').2 (j : ℤ) (k : ℤ)).coeff i =
      gradeDiff i (cellProfile L.V).2 (cellProfile L.V').2 (j : ℤ) k := by
    unfold gradeDiff gradeAdj
    rw [Polynomial.coeff_sub]
  rw [e2]
  exact hmem

theorem coordRing_homog_neg_zero (p : CoordRing) (d : ℤ)
    (hp : IsWeightedHomogeneous coordWeight p d) (hd : d < 0) : p = 0 := by
  ext m
  by_contra hm
  have h := hp hm
  rw [Finsupp.weight_apply, Finsupp.sum] at h
  have : 0 ≤ ∑ o ∈ m.support, m o • coordWeight o :=
    Finset.sum_nonneg fun o _ => by
      cases o <;> simp [coordWeight]
  omega

/-- A negative weight kills the array entry. -/
theorem mixedArray_eq_zero_of_neg (s : ℕ) (j k : ℕ) (h : arrayWeight L ((j : ℤ) - k) < 0) :
    mixedArray L s j k = 0 := by
  classical
  unfold mixedArray evalOne
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hh := gradeDiff_weighted (landing_schur_eq L) i (j : ℤ) k
  have e : arrayWeight L ((j : ℤ) - k) = areaOf (betaDiagramOf (cellProfile L.V).2) - j + k := by
    unfold arrayWeight landingArea; ring
  have h0 := coordRing_homog_neg_zero _ _ hh (by rw [← e]; exact h)
  have e2 : (absAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ) -
      absAdj (cellProfile L.V').2 (j : ℤ) (k : ℤ)).coeff i =
      gradeDiff i (cellProfile L.V).2 (cellProfile L.V').2 (j : ℤ) k := by
    unfold gradeDiff gradeAdj
    rw [Polynomial.coeff_sub]
  rw [one_pow, mul_one, e2, h0, map_zero]

/-- **`J_b` is the value of a weighted homogeneous polynomial of weight `|V| + b - 1`.** -/
theorem jacobiForm_Sq (s : ℕ) (b : ℕ) :
    jacobiForm (mixedArray L s) (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M b
      ∈ Sq (fineMap L) retWt (returnedLetters L) (landingArea L + b - 1).toNat := by
  classical
  unfold jacobiForm
  refine Sq_sum _ _ fun j _ => Sq_sum _ _ fun k _ => ?_
  beta_reduce
  by_cases hneg : arrayWeight L ((j : ℤ) - k) < 0
  · rw [mixedArray_eq_zero_of_neg s j k hneg, zero_mul]; exact Sq_zero _
  by_cases hl : (1 : ℤ) ≤ (j : ℤ) - k + b - 1
  · have hA := mixedArray_Sq (L := L) s j k
    have hR : landingR L ((j : ℤ) - k + b - 1).toNat ∈
        Sq (fineMap L) retWt (returnedLetters L) ((j : ℤ) - k + b - 1).toNat := by
      have := Sq_letter (f := fineMap L) (wt := retWt) (R := returnedLetters L)
        (⟨((j : ℤ) - k + b - 1).toNat, by omega⟩ : ℕ+)
      simpa [returnedLetters, retWt] using this
    have hind : (((if k < b then 1 else 0) - (if (L.M : ℤ) - b < j then 1 else 0) :
        CoordField (LandingCoords L))) ∈ Sq (fineMap L) retWt (returnedLetters L) 0 := by
      have : ((if k < b then 1 else 0) - (if (L.M : ℤ) - b < j then 1 else 0) :
          CoordField (LandingCoords L)) =
          fineMap L (((if k < b then 1 else 0) - (if (L.M : ℤ) - b < j then 1 else 0) :
            CoordField (FineCoords L))) := by
        split_ifs <;> simp
      rw [this]; exact Sq_const _
    have := Sq_mul hA (Sq_mul hind hR)
    rw [if_pos hl]
    have e : (arrayWeight L ((j : ℤ) - k)).toNat + (0 + ((j : ℤ) - k + b - 1).toNat)
        = (landingArea L + b - 1).toNat := by
      unfold arrayWeight at *
      omega
    rwa [e] at this
  · rw [if_neg hl, mul_zero, mul_zero]; exact Sq_zero _

/-- A negative weight kills `J_b`. -/
theorem jacobiForm_eq_zero_of_neg (s : ℕ) (b : ℕ) (h : landingArea L + b - 1 < 0) :
    jacobiForm (mixedArray L s) (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M b
      = 0 := by
  classical
  unfold jacobiForm
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  beta_reduce
  by_cases hneg : arrayWeight L ((j : ℤ) - k) < 0
  · rw [mixedArray_eq_zero_of_neg s j k hneg, zero_mul]
  by_cases hl : (1 : ℤ) ≤ (j : ℤ) - k + b - 1
  · exfalso
    unfold arrayWeight at hneg
    omega
  · rw [if_neg hl, mul_zero, mul_zero]

end SkewRibbonRecognition.Comparison
