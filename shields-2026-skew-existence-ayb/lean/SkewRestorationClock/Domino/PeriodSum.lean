/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PeriodSum.lean (cited clock)
import SkewRestorationClock.Domino.PeriodMotion

/-!
# The common sum of the period projections, up to the scalar at degree zero

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:period-sum`, `eq:period-sum`, the step "differentiating the common paired
product").

Let `u, u*` be the strip signals of the two readings of the source and `ũ, ũ*` those of the mate,
over the same series `H = 𝓗` of the letters (the two parents have the same Schur function, hence
the same `𝓗`).  The paired product `W = H u u*` is common through degree `m` (`lem:paired`, the
hypothesis `hW`).  Taking the logarithmic variation of `W`, the term of `H` cancels, so
`u⁻¹ ∂u + (u*)⁻¹ ∂u* ≡ ũ⁻¹ ∂ũ + (ũ*)⁻¹ ∂ũ*` through degree `m`.  By `eq:period-motion` this
reads

`(P + P') f - (Q + Q') f = κ · 1`,  `κ = c + c* - c̃ - c̃*`,  `c = ∂a / a` (`period_sum_defect`):

the sum of the projections is common on every positive-order input up to the scalar at physical
degree zero, which the paper then fixes from the genuine input `z^{p+i}` and the scalar property
of `P 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix Finset

variable {K : Type*} [Field K]

/-- The inverse respects agreement through a degree. -/
theorem coeff_inv_congr {a b : K⟦X⟧} (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0)
    {m : ℕ} (h : ∀ n, n ≤ m → coeff n a = coeff n b) {n : ℕ} (hn : n ≤ m) :
    coeff n a⁻¹ = coeff n b⁻¹ := by
  have e : a⁻¹ - b⁻¹ = a⁻¹ * b⁻¹ * (b - a) := by
    have h1 : a⁻¹ * b⁻¹ * b = a⁻¹ := by rw [mul_assoc, PowerSeries.inv_mul_cancel b hb, mul_one]
    have h2 : a⁻¹ * b⁻¹ * a = b⁻¹ := by
      rw [mul_comm a⁻¹ b⁻¹, mul_assoc, PowerSeries.inv_mul_cancel a ha, mul_one]
    rw [mul_sub, h1, h2]
  have hdvd : (X : K⟦X⟧) ^ (m + 1) ∣ b - a := by
    rw [X_pow_dvd_iff]
    intro k hk
    rw [map_sub, h k (by omega)]
    ring
  have : (X : K⟦X⟧) ^ (m + 1) ∣ a⁻¹ - b⁻¹ := by
    rw [e]; exact Dvd.dvd.mul_left hdvd _
  have := X_pow_dvd_iff.mp this n (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this

/-- The logarithmic derivative is additive on products of units. -/
theorem log_deriv_mul (D : Derivation ℤ K K) {a b : K⟦X⟧} (ha : constantCoeff a ≠ 0)
    (hb : constantCoeff b ≠ 0) :
    (a * b)⁻¹ * serD D (a * b) = a⁻¹ * serD D a + b⁻¹ * serD D b := by
  rw [serD_mul, PowerSeries.mul_inv_rev]
  have h1 : b⁻¹ * a⁻¹ * (serD D a * b) = a⁻¹ * serD D a := by
    calc b⁻¹ * a⁻¹ * (serD D a * b) = (b⁻¹ * b) * (a⁻¹ * serD D a) := by ring
      _ = a⁻¹ * serD D a := by rw [PowerSeries.inv_mul_cancel b hb, one_mul]
  have h2 : b⁻¹ * a⁻¹ * (a * serD D b) = b⁻¹ * serD D b := by
    calc b⁻¹ * a⁻¹ * (a * serD D b) = (a⁻¹ * a) * (b⁻¹ * serD D b) := by ring
      _ = b⁻¹ * serD D b := by rw [PowerSeries.inv_mul_cancel a ha, one_mul]
  rw [mul_add, h1, h2]

variable (D : Derivation ℤ K K) {m : ℕ} {H f : K⟦X⟧}

/-- **The common paired product gives a common log-variation.**  If `H u u'` and `H ũ ũ'` agree
through degree `m` and `H`, `u`, `u'`, `ũ`, `ũ'` have nonzero constant terms, then
`u⁻¹ ∂u + u'⁻¹ ∂u' ≡ ũ⁻¹ ∂ũ + ũ'⁻¹ ∂ũ'` through degree `m`. -/
theorem logvar_sum_congr {u u' ũ ũ' : K⟦X⟧} (hH : constantCoeff H ≠ 0)
    (hu : constantCoeff u ≠ 0) (hu' : constantCoeff u' ≠ 0) (hũ : constantCoeff ũ ≠ 0)
    (hũ' : constantCoeff ũ' ≠ 0) (hW : ∀ n, n ≤ m → coeff n (H * (u * u')) = coeff n (H * (ũ * ũ')))
    {n : ℕ} (hn : n ≤ m) :
    coeff n (u⁻¹ * serD D u + u'⁻¹ * serD D u') = coeff n (ũ⁻¹ * serD D ũ + ũ'⁻¹ * serD D ũ') := by
  have hW0 : constantCoeff (H * (u * u')) ≠ 0 := by
    rw [map_mul, map_mul]; exact mul_ne_zero hH (mul_ne_zero hu hu')
  have hW0' : constantCoeff (H * (ũ * ũ')) ≠ 0 := by
    rw [map_mul, map_mul]; exact mul_ne_zero hH (mul_ne_zero hũ hũ')
  -- log-variation of `W` is the sum of those of `H`, `u`, `u'`
  have hlogW := log_deriv_mul D hH (by rw [map_mul]; exact mul_ne_zero hu hu')
  have hlogW' := log_deriv_mul D hH (by rw [map_mul]; exact mul_ne_zero hũ hũ')
  rw [log_deriv_mul D hu hu'] at hlogW
  rw [log_deriv_mul D hũ hũ'] at hlogW'
  have hWagree : ∀ k, k ≤ m →
      coeff k (serD D (H * (u * u'))) = coeff k (serD D (H * (ũ * ũ'))) := by
    intro k hk
    rw [coeff_serD, coeff_serD, hW k hk]
  have hq : coeff n ((H * (u * u'))⁻¹ * serD D (H * (u * u'))) =
      coeff n ((H * (ũ * ũ'))⁻¹ * serD D (H * (ũ * ũ'))) := by
    refine coeff_mul_congr (B := m + 1) (fun k hk => coeff_inv_congr hW0 hW0' hW (by omega))
      (fun k hk => hWagree k (by omega)) (by omega)
  have e1 : u⁻¹ * serD D u + u'⁻¹ * serD D u' =
      (H * (u * u'))⁻¹ * serD D (H * (u * u')) - H⁻¹ * serD D H := by
    rw [hlogW]; ring
  have e2 : ũ⁻¹ * serD D ũ + ũ'⁻¹ * serD D ũ' =
      (H * (ũ * ũ'))⁻¹ * serD D (H * (ũ * ũ')) - H⁻¹ * serD D H := by
    rw [hlogW']; ring
  rw [e1, e2, map_sub, map_sub, hq]

/-- **`eq:period-sum` on positive-order inputs, up to the scalar at degree zero.**  Let
`P, P', Q, Q'` be the projections of the source, the turned source, the mate and the turned
mate, each from its own padded inverse and strip signal; the paired products `H u u'`,
`H ũ ũ'` are common through degree `m`.  Then `(P + P') f - (Q + Q') f` is the constant series
`κ = c + c' - c̃ - c̃'` with `c = ∂a / a` the logarithmic variation of the restored seats, through degree `m`. -/
theorem period_sum_defect {L₁ L₂ L₃ L₄ : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C₁ C₂ C₃ C₄ I₁ I₂ I₃ I₄ : Finset (Fin (m + 1))} {u u' ũ ũ' : K⟦X⟧}
    (hD : IsVariation D m H f) (hH : constantCoeff H ≠ 0)
    (hL₁ : IsPaddedInverse (mulMat m H) L₁ C₁ I₁) (hL₂ : IsPaddedInverse (mulMat m H) L₂ C₂ I₂)
    (hL₃ : IsPaddedInverse (mulMat m H) L₃ C₃ I₃) (hL₄ : IsPaddedInverse (mulMat m H) L₄ C₄ I₄)
    (hl₁ : Fin.last m ∉ I₁) (hl₂ : Fin.last m ∉ I₂) (hl₃ : Fin.last m ∉ I₃)
    (hl₄ : Fin.last m ∉ I₄)
    (hS₁ : IsStripSignal m C₁ I₁ H u) (hS₂ : IsStripSignal m C₂ I₂ H u')
    (hS₃ : IsStripSignal m C₃ I₃ H ũ) (hS₄ : IsStripSignal m C₄ I₄ H ũ')
    (hW : ∀ n, n ≤ m → coeff n (H * (u * u')) = coeff n (H * (ũ * ũ'))) {n : ℕ} (hn : n ≤ m) :
    coeff n ((stripPf m L₁ H u f + stripPf m L₂ H u' f) -
        (stripPf m L₃ H ũ f + stripPf m L₄ H ũ' f)) =
      coeff n (PowerSeries.C (D (constantCoeff u) / constantCoeff u +
        D (constantCoeff u') / constantCoeff u' - D (constantCoeff ũ) / constantCoeff ũ -
          D (constantCoeff ũ') / constantCoeff ũ')) := by
  have h := logvar_sum_congr D hH hS₁.const_ne hS₂.const_ne hS₃.const_ne hS₄.const_ne hW hn
  rw [map_add, map_add, strip_log_derivative D hL₁ hl₁ hD hS₁ n hn,
    strip_log_derivative D hL₂ hl₂ hD hS₂ n hn, strip_log_derivative D hL₃ hl₃ hD hS₃ n hn,
    strip_log_derivative D hL₄ hl₄ hD hS₄ n hn] at h
  simp only [map_sub, map_add] at h ⊢
  linear_combination -h

/-- **`eq:period-sum` on positive-order inputs, scalar at zero included.**  Suppose in addition
that each of the four strip projections is translation equivariant on the direction `f` of
positive order: for `0 ≤ n` with `n + p ≤ m`, the coefficient of degree `n + p` of the output on
the input `X^p f` is the coefficient of degree `n` of the output on `f` (`K⟦t⟧`-linearity,
`t = X^p`).  Then `(P + P') f = (Q + Q') f` through degree `m`.  The equivariance of the strip
projections is an explicit hypothesis; it is not derived here. -/
theorem period_sum_of_translation (D' : Derivation ℤ K K) {p : ℕ} (hp : 0 < p) (hpm : p ≤ m)
    {L₁ L₂ L₃ L₄ : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C₁ C₂ C₃ C₄ I₁ I₂ I₃ I₄ : Finset (Fin (m + 1))} {u u' ũ ũ' : K⟦X⟧}
    (hD : IsVariation D m H f) (hD' : IsVariation D' m H (X ^ p * f)) (hH : constantCoeff H ≠ 0)
    (hL₁ : IsPaddedInverse (mulMat m H) L₁ C₁ I₁) (hL₂ : IsPaddedInverse (mulMat m H) L₂ C₂ I₂)
    (hL₃ : IsPaddedInverse (mulMat m H) L₃ C₃ I₃) (hL₄ : IsPaddedInverse (mulMat m H) L₄ C₄ I₄)
    (hl₁ : Fin.last m ∉ I₁) (hl₂ : Fin.last m ∉ I₂) (hl₃ : Fin.last m ∉ I₃)
    (hl₄ : Fin.last m ∉ I₄)
    (hS₁ : IsStripSignal m C₁ I₁ H u) (hS₂ : IsStripSignal m C₂ I₂ H u')
    (hS₃ : IsStripSignal m C₃ I₃ H ũ) (hS₄ : IsStripSignal m C₄ I₄ H ũ')
    (hW : ∀ n, n ≤ m → coeff n (H * (u * u')) = coeff n (H * (ũ * ũ')))
    (hT₁ : coeff p (stripPf m L₁ H u (X ^ p * f)) = coeff 0 (stripPf m L₁ H u f))
    (hT₂ : coeff p (stripPf m L₂ H u' (X ^ p * f)) = coeff 0 (stripPf m L₂ H u' f))
    (hT₃ : coeff p (stripPf m L₃ H ũ (X ^ p * f)) = coeff 0 (stripPf m L₃ H ũ f))
    (hT₄ : coeff p (stripPf m L₄ H ũ' (X ^ p * f)) = coeff 0 (stripPf m L₄ H ũ' f))
    {n : ℕ} (hn : n ≤ m) :
    coeff n ((stripPf m L₁ H u f + stripPf m L₂ H u' f) -
        (stripPf m L₃ H ũ f + stripPf m L₄ H ũ' f)) = 0 := by
  have hp' := period_sum_defect D' hD' hH hL₁ hL₂ hL₃ hL₄ hl₁ hl₂ hl₃ hl₄ hS₁ hS₂ hS₃ hS₄ hW hpm
  have hn' := period_sum_defect D hD hH hL₁ hL₂ hL₃ hL₄ hl₁ hl₂ hl₃ hl₄ hS₁ hS₂ hS₃ hS₄ hW hn
  simp only [coeff_C, hp.ne', ite_false, map_sub, map_add, hT₁, hT₂, hT₃,
    hT₄] at hp'
  simp only [coeff_C, map_sub, map_add] at hn' ⊢
  by_cases hn0 : n = 0
  · subst hn0
    linear_combination hp'
  · rw [hn']
    simp [hn0]

end SkewRestorationClock.Domino
