-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/DiscreteSpecialization.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/DiscreteSpecialization.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import Mathlib.Basic.Real.Basic
import SkewMarkedFactor.MomentCuts
import SkewMarkedFactor.RibbonNonvanishing

/-!
# Fractional alphabets and beta moments

«Discrete interiors at a common period» (`sec:discrete`, `lem:negative-specialization`) of
`shields-2026-skew-marked-factor.tex`.

The alphabet specialization `p_j ↦ x` is carried out over any `ℚ`-algebra `K`
(`specAlgOver`), so that the same proofs serve the rational chart (`specAlg`, which is
`specAlgOver` at `K = ℚ`) and the real alphabet (`specAlgReal`).
-/

namespace SkewMarkedFactor
open SkewGluing SkewGluing.Plan MvPolynomial

noncomputable section

/-- The real alphabet specialization `p_j ↦ x`, `x : ℝ`. -/
def specAlgReal (x : ℝ) : Lambda →ₐ[ℚ] ℝ := specAlgOver x

/-- The rational specialization is the `K = ℚ` case of `specAlgOver`. -/
theorem specAlg_eq_specAlgOver (x : ℚ) : specAlg x = specAlgOver x := rfl

theorem specAlgReal_apply (x : ℝ) (Q : Lambda) : specAlgReal x Q = specAlgOver x Q := rfl

section Generic

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Algebra ℚ K]

/-- The real alphabet sends every power sum `p_k`, `k > 0`, to `x`. -/
theorem specAlgReal_pPoly (x : ℝ) {k : ℕ} (hk : 0 < k) : specAlgReal x (pPoly k) = x :=
  specAlgOver_pPoly x hk

private theorem hSpecOver_rec (x : K) (n : ℕ) :
    ((n : K) + 1) * PowerSeries.coeff (n + 1) (hSpecOver x) =
      ((n : K) + x) * PowerSeries.coeff n (hSpecOver x) := by
  have h := congrArg (PowerSeries.coeff n) (hSpecOver_ode x)
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative,
    ← PowerSeries.smul_eq_C_mul, map_smul] at h
  rcases n with _ | n
  · simp at h ⊢
    linarith
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at h
    push_cast at h ⊢
    simp only [smul_eq_mul] at h
    linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem coeff_hSpecOver (x : K) (n : ℕ) :
    PowerSeries.coeff n (hSpecOver x) = specAlgOver x (hPos n) := by
  simp [hSpecOver, hSeries, PowerSeries.coeff_map]

/-- The complete generator at the negative fractional alphabet is the corresponding
normalized beta moment times `-x`, over any ordered `ℚ`-field. -/
theorem specAlgOver_hPos_negative (x : K) (n : ℕ) :
    specAlgOver (-x) (hPos (n + 1)) = -x * fractionalMoment x n := by
  induction n with
  | zero =>
    have h := hSpecOver_rec (-x) 0
    simp only [Nat.cast_zero, zero_add, one_mul, coeff_hSpecOver, hPos_zero, map_one,
      mul_one] at h
    simpa only [fractionalMoment, mul_one] using h
  | succ n ih =>
    have h := hSpecOver_rec (-x) (n + 1)
    rw [coeff_hSpecOver, coeff_hSpecOver, ih] at h
    have hn : (0 : K) < (n : K) + 2 := by positivity
    rw [fractionalMoment]
    rw [← mul_div_assoc]
    apply (eq_div_iff hn.ne').2
    push_cast at h
    nlinarith

/-- The real alphabet at `-x`: the complete generator `h_{n+1}` is `-x` times the
normalized beta moment. -/
theorem specAlgReal_hPos_negative (x : ℝ) (n : ℕ) :
    specAlgReal (-x) (hPos (n + 1)) = -x * fractionalMoment x n :=
  specAlgOver_hPos_negative x n

end Generic

/-- The complete generator at the negative fractional alphabet is the corresponding
normalized beta moment times `-x`. -/
theorem spec_hPos_negative (x : ℚ) (n : ℕ) :
    specAlg (-x) (hPos (n + 1)) = -x * fractionalMoment x n :=
  specAlgOver_hPos_negative x n

end

end SkewMarkedFactor
