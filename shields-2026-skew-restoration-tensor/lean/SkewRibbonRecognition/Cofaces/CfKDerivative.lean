-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CfKDerivative.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CfKDerivative.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CfKDerivative.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.RowRecordGen

/-!
# The derivative of the left coframe along a derivation of the letter field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`) and appendix "Cofaces, two-copy
identities, and native residues" (`app:cofaces`, `ph:coface-data`): differentiating the defining
relation of the left coframe `cfK` along a `ℚ`-derivation of the letter field, with only the
nonvanishing of the one square Jacobi-Trudi determinant of the profile as hypothesis.

* `cofaceGK_derivative_det`: `D G = -T⁻¹ (D b + (D T) G)`.
* `cfK_derivative_relation`: `∑_{x ≠ N} h_{x-y} D cfK_x = -∑_x D h_{x-y} cfK_x`.
* `cfK_derivative_succ`: the explicit formula for `D cfK` at the rows of the profile.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section Gen

variable {K : Type*} [Field K] [Algebra ℚ K] (hk : ℤ → K)

variable {n : ℕ}

/-- **The derivative of the right coframe.** `T D G = -(D b + (D T) G)`, solved by `T⁻¹`. -/
theorem cofaceGK_derivative_det (D : Derivation ℚ K K) (Q : Profile n)
    (hdet : (jtK hk (properRows Q) (properCols Q)).det ≠ 0) :
    (fun j => D (cofaceGK hk Q j)) =
      -((jtK hk (properRows Q) (properCols Q))⁻¹ *ᵥ fun i =>
        D (hk (properRows Q i)) +
          ∑ j, D (hk (properRows Q i - properCols Q j)) * cofaceGK hk Q j) := by
  have hu : IsUnit (jtK hk (properRows Q) (properCols Q)).det := isUnit_iff_ne_zero.mpr hdet
  have hrel : (jtK hk (properRows Q) (properCols Q)) *ᵥ (fun j => D (cofaceGK hk Q j)) =
      -fun i => D (hk (properRows Q i)) +
          ∑ j, D (hk (properRows Q i - properCols Q j)) * cofaceGK hk Q j := by
    funext i
    have h := congrArg D (cofaceGK_relation_det hk Q hdet i)
    rw [map_neg, map_sum] at h
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h
    simp only [Matrix.mulVec, dotProduct, jtK, Matrix.of_apply, Pi.neg_apply]
    have e : ∀ x, cofaceGK hk Q x * D (hk (properRows Q i - properCols Q x)) =
        D (hk (properRows Q i - properCols Q x)) * cofaceGK hk Q x := fun x => mul_comm _ _
    simp only [e] at h
    linear_combination h
  have := congrArg (fun v => (jtK hk (properRows Q) (properCols Q))⁻¹ *ᵥ v) hrel
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at this
  rw [this, Matrix.mulVec_neg]

/-- **The derivative of the left null-vector relation**, summed over the rows of the profile
other than the normalized one. -/
theorem cfK_derivative_relation (D : Derivation ℚ K K) (P : Profile n)
    (hdet : (jtK hk (properRows P.rotate) (properCols P.rotate)).det ≠ 0) (k : Fin n) :
    ∑ x ∈ (Finset.univ.image P.xi).erase (P.xi 0),
        hk (x - P.zeta k.castSucc) * D (cfK hk P x) =
      -∑ x ∈ Finset.univ.image P.xi, D (hk (x - P.zeta k.castSucc)) * cfK hk P x := by
  classical
  have h := congrArg D (cfK_relation_det hk P hdet k)
  rw [map_zero, map_sum] at h
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h
  have h0 : P.xi 0 ∈ Finset.univ.image P.xi := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [← Finset.add_sum_erase _ _ h0] at h
  rw [← Finset.add_sum_erase _ _ h0] at h
  rw [← Finset.add_sum_erase _ _ h0]
  rw [cfK_xi_zero, Derivation.map_one_eq_zero] at h
  simp only [cfK_xi_zero, one_mul, mul_zero, zero_add] at h ⊢
  have e : ∀ x ∈ (Finset.univ.image P.xi).erase (P.xi 0),
      cfK hk P x * D (hk (x - P.zeta k.castSucc)) =
        D (hk (x - P.zeta k.castSucc)) * cfK hk P x := fun x _ => mul_comm _ _
  rw [Finset.sum_congr rfl e] at h
  linear_combination h

/-- **The explicit derivative of the left coframe** at the non-normalized rows `ξ_{j+1}` of the
profile: `D cf = -T⁻¹ (D b + (D T) G)` for the coframe `G` of the rotated profile and its
square Jacobi-Trudi matrix `T`. -/
theorem cfK_derivative_succ (D : Derivation ℚ K K) (P : Profile n)
    (hdet : (jtK hk (properRows P.rotate) (properCols P.rotate)).det ≠ 0) (j : Fin n) :
    D (cfK hk P (P.xi j.succ)) =
      -(((jtK hk (properRows P.rotate) (properCols P.rotate))⁻¹ *ᵥ fun i =>
        D (hk (properRows P.rotate i)) +
          ∑ l, D (hk (properRows P.rotate i - properCols P.rotate l)) *
            cofaceGK hk P.rotate l) j.rev) := by
  rw [cfK_xi_succ]
  exact congrFun (cofaceGK_derivative_det hk D P.rotate hdet) j.rev

/-- `D cfK` at the normalized row vanishes. -/
theorem cfK_derivative_xi_zero (D : Derivation ℚ K K) (P : Profile n) :
    D (cfK hk P (P.xi 0)) = 0 := by
  rw [cfK_xi_zero, Derivation.map_one_eq_zero]

/-- The explicit derivative of `cfK` as a function of the row: `0` off the non-normalized rows of
the profile, and the `T⁻¹` formula of `cfK_derivative_succ` on them. -/
noncomputable def cfKDer (D : Derivation ℚ K K) (P : Profile n) (x : ℤ) : K :=
  open Classical in
  if hx : ∃ j : Fin n, P.xi j.succ = x then
    -(((jtK hk (properRows P.rotate) (properCols P.rotate))⁻¹ *ᵥ fun i =>
        D (hk (properRows P.rotate i)) +
          ∑ l, D (hk (properRows P.rotate i - properCols P.rotate l)) *
            cofaceGK hk P.rotate l) hx.choose.rev)
  else 0

/-- **The derivative of the left coframe at every row.** -/
theorem cfK_derivative (D : Derivation ℚ K K) (P : Profile n)
    (hdet : (jtK hk (properRows P.rotate) (properCols P.rotate)).det ≠ 0) (x : ℤ) :
    D (cfK hk P x) = cfKDer hk D P x := by
  classical
  unfold cfKDer
  by_cases hx : ∃ j : Fin n, P.xi j.succ = x
  · rw [dif_pos hx]
    conv_lhs => rw [← hx.choose_spec]
    exact cfK_derivative_succ hk D P hdet _
  · rw [dif_neg hx]
    have hne : x ≠ P.xi 0 → cfK hk P x = 0 := fun h => by
      unfold cfK; rw [if_neg h, dif_neg hx]
    by_cases h0 : x = P.xi 0
    · subst h0; exact cfK_derivative_xi_zero hk D P
    · rw [hne h0, map_zero]

/-- The quotient rule for the ratio `-cf_x / cf_y` of two left-coframe entries. -/
theorem cfK_ratio_derivative (D : Derivation ℚ K K) (P : Profile n)
    (hdet : (jtK hk (properRows P.rotate) (properCols P.rotate)).det ≠ 0) (x y : ℤ) :
    D (-cfK hk P x / cfK hk P y) =
      (cfK hk P y)⁻¹ ^ 2 *
        (-(cfKDer hk D P x) * cfK hk P y + cfK hk P x * cfKDer hk D P y) := by
  rw [Derivation.leibniz_div, map_neg, cfK_derivative hk D P hdet, cfK_derivative hk D P hdet]
  simp only [smul_eq_mul]
  ring

end Gen

end SkewRibbonRecognition
