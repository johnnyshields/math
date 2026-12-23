/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoarseIndependence.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.CoarseTriangular
import SkewRestorationClock.Grid.TriangularIndependent

/-!
# The coarse letters of a row strip are algebraically independent

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "The
`c_j`, `j > 0`, are independent by the coframe coordinates on a sufficiently long strip".

For the row strip `ω ∘ R` of span `N` with `σ_s ≠ 0`, the coarse letters `c_1, …, c_{N-1}`,
`c_i = σ_{ip+s} / σ_s`, are algebraically independent over `ℚ` (`coarse_algIndep`): the letter
derivation `∂_{h_{(j+1)p+w}}` kills `c_1, …, c_j` and not `c_{j+1}` (`coarse_deriv`), and a triangular
family is independent (`algebraicIndepOn_of_triangular`).  The consequence for polynomials is
`coarse_aeval_injective`: the evaluation of `ℚ[x_1, …, x_{N-1}]` at `c_1, …, c_{N-1}` is injective.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Grid PowerSeries

variable {ω : MarkedInner} {s t p : ℕ} {R : Diagram} {N : ℕ} {c : LambdaField⟦X⟧}

instance : CharZero LambdaField := inferInstance

theorem coarse_algIndep (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))) :
    AlgebraicIndepOn ℚ (fun i => coeff (i + 1) c) (Set.Iio (N - 1)) := by
  have hp0 : 0 < p := by omega
  let D : ℕ → DerOn LambdaField := fun j =>
    extendDer (letterDer ((j + 1) * p + ω.width))
  have hDk : ∀ j k, D j (coeff k jtSeries) = if k = (j + 1) * p + ω.width then 1 else 0 := by
    intro j k
    have := congrArg (coeff k) (serD_letterDer ((j + 1) * p + ω.width) (by positivity))
    rw [coeff_serD, coeff_X_pow] at this
    exact this
  refine algebraicIndepOn_of_triangular (N - 1) (fun i => coeff (i + 1) c) D ?_ ?_
  · intro j hj i hi
    have hiN : i + 1 < N := by omega
    obtain ⟨h1, h2⟩ := coarse_deriv hω hp hf hph hR hspR hRrow hσ hHc (j := i + 1) (by omega) hiN
      (D j) (fun k hk => by
        rw [hDk]; rw [if_neg]; nlinarith)
    rw [hDk, if_neg (by nlinarith)] at h1
    exact (mul_eq_zero.mp h1).resolve_left h2
  · intro j hj
    have hjN : j + 1 < N := by omega
    obtain ⟨h1, h2⟩ := coarse_deriv hω hp hf hph hR hspR hRrow hσ hHc (j := j + 1) (by omega) hjN
      (D j) (fun k hk => by
        rw [hDk]; rw [if_neg]; omega)
    rw [hDk, if_pos rfl] at h1
    intro h
    rw [h, mul_zero] at h1
    exact zero_ne_one h1

/-- **The evaluation at the coarse letters is injective on `ℚ[x_1, …, x_{N-1}]`.** -/
theorem coarse_aeval_injective (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))) :
    Function.Injective (MvPolynomial.aeval (fun i : Fin (N - 1) => coeff ((i : ℕ) + 1) c) :
      MvPolynomial (Fin (N - 1)) ℚ →ₐ[ℚ] LambdaField) := by
  have h := coarse_algIndep hω hp hf hph hR hspR hRrow hσ hHc
  have h2 := h.comp (fun i : Fin (N - 1) => (⟨(i : ℕ), by simp [Set.mem_Iio]⟩ : Set.Iio (N - 1)))
    (fun a b hab => Fin.ext (by simpa using congrArg Subtype.val hab))
  exact h2

end SkewRestorationClock.Strip
