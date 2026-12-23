/-
# Peeling one contour off the polycircle integral

The `k`-fold contour integral `circleIntegralPow` of `ContourAndreief` is an
iterated integral in disguise: its angular measure is `Measure.pi`, so Fubini
splits off the first variable and leaves a `k`-fold integral of the same shape
inside a single `circleIntegral`,
\[
  \int\cdots\int_{|t_a|=\rho}F(t)\,dt_0\cdots dt_k
  =\oint_{|t|=\rho}\Bigl(\int\cdots\int_{|s_a|=\rho}F(t,s)\,ds_1\cdots ds_k\Bigr)dt .
\]
No Jacobian or normalizing constant appears: the definition already carries one
factor `circleMap 0 ρ θ_a * I` per variable, and the split distributes them.

This is what lets an argument treat one variable at a time with the others
frozen on their contours — the slot-wise view of the `k`-fold deformation in
§6 of `../shields-2026-exterior-sinc-hierarchies.tex`.  Integrability of the
joint integrand is the only hypothesis, and `CircleIntegrablePow.of_continuousOn`
supplies it from continuity on the polycircle.

Sorry-free and axiom-clean.
-/
import ExtSinc.ContourTail

open scoped Real BigOperators
open MeasureTheory Complex Set

namespace ExtSinc

section Peel

private theorem angleMeasure_succ_eq (k : ℕ) :
    angleMeasure (k + 1)
      = Measure.pi fun _ : Fin (k + 1) => (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * π)) :=
  rfl

/-- Splitting the first of `k + 1` angular variables off the product measure. -/
private theorem measurePreserving_angleMeasure_succ (k : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0)
      (angleMeasure (k + 1))
      (((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * π))).prod (angleMeasure k)) := by
  rw [angleMeasure_succ_eq]
  exact measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) => (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * π))) 0

/-- Consing an angle commutes with wrapping the angles onto the circle. -/
private theorem circleMap_cons {k : ℕ} (ρ : ℝ) (θ₀ : ℝ) (θ : Fin k → ℝ) :
    (fun a => circleMap 0 ρ ((Fin.cons θ₀ θ : Fin (k + 1) → ℝ) a))
      = (Fin.cons (circleMap 0 ρ θ₀) fun a => circleMap 0 ρ (θ a) : Fin (k + 1) → ℂ) := by
  funext a
  refine Fin.cases ?_ ?_ a <;> simp

/-- **Fubini for the polycircle: peeling one variable.**  The `(k+1)`-fold
contour integral over `|t_a| = ρ` is the one-variable contour integral, over the
same circle, of the `k`-fold contour integral in the remaining variables.  The
peeled variable is `Fin.cons`ed back on in position `0`; the other slots are
reached through `circleIntegralPow_comp_perm`. -/
theorem circleIntegralPow_succ {k : ℕ} (ρ : ℝ) (F : (Fin (k + 1) → ℂ) → ℂ)
    (hF : CircleIntegrablePow (k + 1) ρ F) :
    circleIntegralPow (k + 1) ρ F
      = ∮ t in C(0, ρ), circleIntegralPow k ρ fun s => F (Fin.cons t s) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0 with he
  set Φ : (Fin (k + 1) → ℝ) → ℂ := fun θ =>
    (∏ a, circleMap 0 ρ (θ a) * I) * F fun a => circleMap 0 ρ (θ a) with hΦ
  have hmp := measurePreserving_angleMeasure_succ k
  have hsymm : ∀ x : ℝ × (Fin k → ℝ), e.symm x = Fin.cons x.1 x.2 := by
    intro x
    simp [he, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hint : Integrable (fun x : ℝ × (Fin k → ℝ) => Φ (e.symm x))
      ((((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * π)))).prod (angleMeasure k)) :=
    (hmp.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  have htransport : ∫ x : ℝ × (Fin k → ℝ), Φ (e.symm x)
        ∂(((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * π)))).prod (angleMeasure k)
      = ∫ θ, Φ θ ∂angleMeasure (k + 1) := hmp.symm.integral_comp' Φ
  -- the peeled integrand, evaluated
  have hslice : ∀ (θ₀ : ℝ) (θ : Fin k → ℝ),
      Φ (Fin.cons θ₀ θ)
        = circleMap 0 ρ θ₀ * I
          * ((∏ a, circleMap 0 ρ (θ a) * I)
            * F (Fin.cons (circleMap 0 ρ θ₀) fun a => circleMap 0 ρ (θ a) :
                Fin (k + 1) → ℂ)) := by
    intro θ₀ θ
    have hp : (∏ a : Fin (k + 1), circleMap 0 ρ ((Fin.cons θ₀ θ : Fin (k + 1) → ℝ) a) * I)
        = circleMap 0 ρ θ₀ * I * ∏ a : Fin k, circleMap 0 ρ (θ a) * I := by
      rw [Fin.prod_univ_succ]
      simp
    change (∏ a : Fin (k + 1), circleMap 0 ρ ((Fin.cons θ₀ θ : Fin (k + 1) → ℝ) a) * I)
        * F (fun a => circleMap 0 ρ ((Fin.cons θ₀ θ : Fin (k + 1) → ℝ) a)) = _
    rw [hp, circleMap_cons ρ θ₀ θ, mul_assoc]
  have hfubini : ∫ θ, Φ θ ∂angleMeasure (k + 1)
      = ∫ θ₀, circleMap 0 ρ θ₀ * I
          * circleIntegralPow k ρ (fun s => F (Fin.cons (circleMap 0 ρ θ₀) s))
          ∂(volume : Measure ℝ).restrict (Set.Ioc 0 (2 * π)) := by
    rw [← htransport, MeasureTheory.integral_prod _ hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ₀ => ?_)
    change ∫ y : Fin k → ℝ, Φ (e.symm (θ₀, y)) ∂angleMeasure k
        = circleMap 0 ρ θ₀ * I
          * circleIntegralPow k ρ fun s => F (Fin.cons (circleMap 0 ρ θ₀) s)
    rw [show circleIntegralPow k ρ (fun s => F (Fin.cons (circleMap 0 ρ θ₀) s))
          = ∫ θ : Fin k → ℝ, (∏ a, circleMap 0 ρ (θ a) * I)
              * F (Fin.cons (circleMap 0 ρ θ₀) fun a => circleMap 0 ρ (θ a) : Fin (k + 1) → ℂ)
            ∂angleMeasure k from rfl,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only [hsymm]
    exact hslice θ₀ θ
  rw [show circleIntegralPow (k + 1) ρ F = ∫ θ, Φ θ ∂angleMeasure (k + 1) from rfl,
    hfubini, circleIntegral,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp [deriv_circleMap, smul_eq_mul]

/-- The peel carries no stray constant: on a product integrand it reproduces
`circleIntegralPow_prod`, whose value is fixed independently by Fubini for
`Measure.pi`.  Peeling `f 0` off `∏_{a} \oint f_a` has to leave exactly the
remaining `k` one-variable integrals. -/
theorem circleIntegralPow_succ_prod {k : ℕ} (ρ : ℝ) (f : Fin (k + 1) → ℂ → ℂ)
    (hf : CircleIntegrablePow (k + 1) ρ fun t => ∏ a, f a (t a)) :
    (∮ t in C(0, ρ), f 0 t * ∏ a : Fin k, ∮ z in C(0, ρ), f a.succ z)
      = ∏ a : Fin (k + 1), ∮ z in C(0, ρ), f a z := by
  have h := circleIntegralPow_succ ρ (fun t => ∏ a, f a (t a)) hf
  rw [circleIntegralPow_prod ρ f] at h
  have hinner : ∀ t : ℂ,
      circleIntegralPow k ρ (fun s => ∏ a : Fin (k + 1), f a ((Fin.cons t s : Fin (k + 1) → ℂ) a))
        = f 0 t * ∏ a : Fin k, ∮ z in C(0, ρ), f a.succ z := by
    intro t
    have hcons : (fun s : Fin k → ℂ =>
          ∏ a : Fin (k + 1), f a ((Fin.cons t s : Fin (k + 1) → ℂ) a))
        = fun s : Fin k → ℂ => f 0 t * ∏ a : Fin k, f a.succ (s a) := by
      funext s
      rw [Fin.prod_univ_succ]
      simp
    rw [hcons, circleIntegralPow_const_mul, circleIntegralPow_prod]
  rw [h]
  congr 1
  funext t
  exact (hinner t).symm

end Peel

end ExtSinc
