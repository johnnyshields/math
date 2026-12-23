-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SubstitutionChainFin.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SubstitutionChainFin.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SubstitutionChainFin.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SubstitutionChain

/-!
# The chain rule through the whole substitution, for a finitely supported variation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` ("the already
supplied coefficient two", the chain rule on the first matrix): `derivation_wholeSubst_fin` is
`derivation_wholeSubst` for an index set that need not be finite, when the derivation `D` of the
target kills the substituted value of every coordinate outside a finite set `S`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

variable {ι T : Type*} [CommRing T] [Algebra ℚ T]

theorem derivation_aeval_fin (D : Derivation ℚ T T) (f : ι → T) (S : Finset ι)
    (hf : ∀ c, c ∉ S → D (f c) = 0) (p : MvPolynomial ι ℚ) :
    D (aeval f p) = ∑ i ∈ S, aeval f (pderiv i p) * D (f i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Derivation.map_algebraMap]
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [smul_eq_mul, pderiv_mul, pderiv_X, map_add, map_mul, aeval_X, add_mul,
      Finset.sum_add_distrib, Pi.single_apply]
    have key : ∑ i ∈ S, aeval f p * (aeval f (if j = i then (1 : MvPolynomial ι ℚ) else 0)) *
        D (f i) = aeval f p * D (f j) := by
      by_cases hj : j ∈ S
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro h; exact absurd hj h
      · rw [hf j hj, mul_zero]
        refine Finset.sum_eq_zero fun i hi => ?_
        have : j ≠ i := fun h => hj (h ▸ hi)
        simp [this]
    rw [key, Finset.mul_sum]
    have : ∑ x ∈ S, aeval f ((pderiv x) p) * f j * D (f x) =
        ∑ x ∈ S, f j * (aeval f ((pderiv x) p) * D (f x)) :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [this]
    ring

/-- **The chain rule through the whole substitution, finitely supported variation.** -/
theorem derivation_wholeSubst_fin (f : ι → T)
    (hf : ∀ s ∈ nonZeroDivisors (MvPolynomial ι ℚ), IsUnit (aeval f s)) (D : Derivation ℚ T T)
    (S : Finset ι) (hS : ∀ c, c ∉ S → D (f c) = 0) (x : CoordField ι) :
    D (wholeSubst (aeval f) hf x)
      = ∑ i ∈ S, wholeSubst (aeval f) hf (partialField i x) * D (f i) := by
  classical
  set w := wholeSubst (aeval f) hf with hw
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℚ) x
  set ι' := algebraMap (MvPolynomial ι ℚ) (CoordField ι) with hι
  set x := ι' a / ι' b with hx
  have hbne : ι' b ≠ 0 := by
    have : b ≠ 0 := nonZeroDivisors.ne_zero hb
    exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ι ℚ) (CoordField ι))).mpr this
  have hxb : x * ι' b = ι' a := by rw [hx]; field_simp
  have hpoly : ∀ p : MvPolynomial ι ℚ,
      D (w (ι' p)) = ∑ i ∈ S, w (partialField i (ι' p)) * D (f i) := by
    intro p
    rw [hw, wholeSubst_algebraMap, derivation_aeval_fin D f S hS]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialField_algebraMap, wholeSubst_algebraMap]
  have hu : IsUnit (w (ι' b)) := by
    rw [hw, wholeSubst_algebraMap]; exact hf _ hb
  have h1 : D (w (ι' a)) = ∑ i ∈ S, w (partialField i (ι' a)) * D (f i) := hpoly a
  have h2 : D (w (ι' b)) = ∑ i ∈ S, w (partialField i (ι' b)) * D (f i) := hpoly b
  have h3 : ∀ i, partialField i (ι' a)
      = x * partialField i (ι' b) + ι' b * partialField i x := by
    intro i
    have := congrArg (partialField i) hxb
    rw [Derivation.leibniz] at this
    simp only [smul_eq_mul] at this
    linear_combination (-1 : CoordField ι) * this
  have key : w (ι' b) * (D (w x) - ∑ i ∈ S, w (partialField i x) * D (f i)) = 0 := by
    have e1 : D (w (ι' a)) = D (w x * w (ι' b)) := by rw [← hxb, map_mul]
    rw [Derivation.leibniz] at e1
    simp only [smul_eq_mul] at e1
    have e2 : ∑ i ∈ S, w (partialField i (ι' a)) * D (f i)
        = w x * D (w (ι' b)) + w (ι' b) * ∑ i ∈ S, w (partialField i x) * D (f i) := by
      rw [h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h3, map_add, map_mul, map_mul]; ring
    rw [h1] at e1
    linear_combination (-1 : T) * e1 + e2
  obtain ⟨u, hu'⟩ := hu
  have := congrArg (fun y => (↑u⁻¹ : T) * y) key
  simp only [mul_zero] at this
  rw [← hu', ← mul_assoc] at this
  exact sub_eq_zero.mp (by simpa using this)


/-! ### The same, for a plain additive function satisfying the Leibniz rule -/

section Plain

variable (D : T → T) (hadd : ∀ a b, D (a + b) = D a + D b)
  (hleib : ∀ a b, D (a * b) = a * D b + b * D a) (hconst : ∀ q : ℚ, D (algebraMap ℚ T q) = 0)

include hadd hleib hconst

theorem derivation_aeval_fin_fun (f : ι → T) (S : Finset ι)
    (hf : ∀ c, c ∉ S → D (f c) = 0) (p : MvPolynomial ι ℚ) :
    D (aeval f p) = ∑ i ∈ S, aeval f (pderiv i p) * D (f i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, hconst]
    simp
  | add p q hp hq =>
    simp only [map_add, hadd, hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, hleib, hp]
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, aeval_X, add_mul,
      Finset.sum_add_distrib, Pi.single_apply, smul_eq_mul]
    have key : ∑ i ∈ S, aeval f p * (aeval f (if j = i then (1 : MvPolynomial ι ℚ) else 0)) *
        D (f i) = aeval f p * D (f j) := by
      by_cases hj : j ∈ S
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro h; exact absurd hj h
      · rw [hf j hj, mul_zero]
        refine Finset.sum_eq_zero fun i hi => ?_
        have : j ≠ i := fun h => hj (h ▸ hi)
        simp [this]
    rw [key, Finset.mul_sum]
    have : ∑ x ∈ S, aeval f ((pderiv x) p) * f j * D (f x) =
        ∑ x ∈ S, f j * (aeval f ((pderiv x) p) * D (f x)) :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [this]
    ring

theorem derivation_wholeSubst_fin_fun (f : ι → T)
    (hf : ∀ s ∈ nonZeroDivisors (MvPolynomial ι ℚ), IsUnit (aeval f s))
    (S : Finset ι) (hS : ∀ c, c ∉ S → D (f c) = 0) (x : CoordField ι) :
    D (wholeSubst (aeval f) hf x)
      = ∑ i ∈ S, wholeSubst (aeval f) hf (partialField i x) * D (f i) := by
  classical
  set w := wholeSubst (aeval f) hf with hw
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℚ) x
  set ι' := algebraMap (MvPolynomial ι ℚ) (CoordField ι) with hι
  set x := ι' a / ι' b with hx
  have hbne : ι' b ≠ 0 := by
    have : b ≠ 0 := nonZeroDivisors.ne_zero hb
    exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ι ℚ) (CoordField ι))).mpr this
  have hxb : x * ι' b = ι' a := by rw [hx]; field_simp
  have hpoly : ∀ p : MvPolynomial ι ℚ,
      D (w (ι' p)) = ∑ i ∈ S, w (partialField i (ι' p)) * D (f i) := by
    intro p
    rw [hw, wholeSubst_algebraMap, derivation_aeval_fin_fun D hadd hleib hconst f S hS]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialField_algebraMap, wholeSubst_algebraMap]
  have hu : IsUnit (w (ι' b)) := by
    rw [hw, wholeSubst_algebraMap]; exact hf _ hb
  have h1 : D (w (ι' a)) = ∑ i ∈ S, w (partialField i (ι' a)) * D (f i) := hpoly a
  have h2 : D (w (ι' b)) = ∑ i ∈ S, w (partialField i (ι' b)) * D (f i) := hpoly b
  have h3 : ∀ i, partialField i (ι' a)
      = x * partialField i (ι' b) + ι' b * partialField i x := by
    intro i
    have := congrArg (partialField i) hxb
    rw [Derivation.leibniz] at this
    simp only [smul_eq_mul] at this
    linear_combination (-1 : CoordField ι) * this
  have key : w (ι' b) * (D (w x) - ∑ i ∈ S, w (partialField i x) * D (f i)) = 0 := by
    have e1 : D (w (ι' a)) = D (w x * w (ι' b)) := by rw [← hxb, map_mul]
    rw [hleib] at e1
    have e2 : ∑ i ∈ S, w (partialField i (ι' a)) * D (f i)
        = w x * D (w (ι' b)) + w (ι' b) * ∑ i ∈ S, w (partialField i x) * D (f i) := by
      rw [h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h3, map_add, map_mul, map_mul]; ring
    rw [h1] at e1
    linear_combination (-1 : T) * e1 + e2
  obtain ⟨u, hu'⟩ := hu
  have := congrArg (fun y => (↑u⁻¹ : T) * y) key
  simp only [mul_zero] at this
  rw [← hu', ← mul_assoc] at this
  exact sub_eq_zero.mp (by simpa using this)

end Plain

end SkewRibbonRecognition.Comparison
