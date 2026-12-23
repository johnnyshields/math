-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed4Cross.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed4Cross.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed4Cross.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed3Two

/-!
# The mixed crossings with the neutral premise at the fixed rows

Formalizes `shields-2026-skew-ribbon-recognition.tex`, proof of `ph:finite-block` (`ph:one`,
`ph:two`) at a mixed finer.  The raised values of the column record vanish at the base point only
at the fixed rows the baseline reads (`ev_rawRaised_zero`), so the premise on the numerator is
required at the raised fixed rows `Q + (q r + b)` and not at every position.  This file restates
the mixed pulse variations and crossings with exactly that premise.

* `mixed_pulse_one_gen'`, `mixed_pulse_two_gen'`: the first and second variations of the mixed
  entry under general pulses.
* `mixed_numer_one'`, `mixed_den_one'`: the one-wave crossing of either pulse kind.
* `mixed_pulse_crossing_one_kind'`, `mixed_pulse_crossing_two_kind'`: the one- and two-wave live
  crossings for either pulse kind on the mixed baseline.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Gen

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K]
  {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The mixed one-wave crossing under a general pulse.**  At the base point, the first variation
of `∑_p X_p π_p` is the row `X` read against the single raised row the numerator pulse meets, minus
the omitted denominator part. -/
theorem mixed_pulse_one_gen' (ev : Kc →+* K) (d : Derivation ℚ Kc Kc) (P G H : Kc⟦X⟧)
    (hGH : G * H = P) (eP eG : ℕ) (ρ γ : Kc)
    (hP : ∀ m', d (coeff m' P) = if m' = eP then ρ else 0)
    (hG : ∀ m', d (coeff m' G) = if m' = eG then γ else 0) (yc : m → ℕ) (yf : n → ℕ)
    (hinj : Function.Injective (colVal yc yf)) (c : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0)
    (hY : ∀ m', coeff m' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (X : n → Kc) (xf : n → ℕ) (Q : ℕ)
    (hneutral : ∀ p, c ≤ Q + xf p → ev (coeff (Q + xf p - c) P) = 0) :
    ev (d (∑ p, X p * rawRaised H G c yc yf k₀ (Q + xf p)))
      = ∑ p, ev (X p) * ((if Q + xf p = c + eP then ev ρ else 0)
          - (if c + eG ∈ srcCols yc yf then 0 else ev γ * ev (hEntry H (Q + xf p) (c + eG)))) := by
  rw [mixed_der_one ev d X _ (fun p => ev_rawRaised_zero ev G H P hGH yc yf hinj c k₀ hcoarse hY _
    (hneutral p))]
  exact Finset.sum_congr rfl fun p _ => by
    rw [show d (rawRaised H G c yc yf k₀ (Q + xf p)) = _ from
      (by exact (rfl : d (rawRaised H G c yc yf k₀ (Q + xf p)) = d _))]
    rw [rawRaised, ev_der_raised_gen ev d P G H hGH eP eG ρ γ hP hG yc yf hinj c _ k₀ hcoarse hY]

/-- **The mixed two-wave crossing under general pulses.** -/
theorem mixed_pulse_two_gen' (ev : Kc →+* K) (d d' : Derivation ℚ Kc Kc) (P G H : Kc⟦X⟧)
    (hGH : G * H = P) (eP eG eP' eG' : ℕ) (ρ γ ρ' γ' : Kc)
    (hP : ∀ m', d (coeff m' P) = if m' = eP then ρ else 0)
    (hG : ∀ m', d (coeff m' G) = if m' = eG then γ else 0)
    (hP' : ∀ m', d' (coeff m' P) = if m' = eP' then ρ' else 0)
    (hG' : ∀ m', d' (coeff m' G) = if m' = eG' then γ' else 0)
    (hρ : d' ρ = 0) (hγ : d' γ = 0) (yc : m → ℕ) (yf : n → ℕ)
    (hinj : Function.Injective (colVal yc yf)) (c : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0)
    (hY : ∀ m', coeff m' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (X : n → Kc) (xf : n → ℕ) (Q : ℕ)
    (hneutral : ∀ p, c ≤ Q + xf p → ev (coeff (Q + xf p - c) P) = 0) :
    ev (d' (d (∑ p, X p * rawRaised H G c yc yf k₀ (Q + xf p))))
      = ∑ p, (ev (d' (X p)) * ((if Q + xf p = c + eP then ev ρ else 0)
            - (if c + eG ∈ srcCols yc yf then 0 else ev γ * ev (hEntry H (Q + xf p) (c + eG))))
          + ev (d (X p)) * ((if Q + xf p = c + eP' then ev ρ' else 0)
            - (if c + eG' ∈ srcCols yc yf then 0 else ev γ' * ev (hEntry H (Q + xf p) (c + eG'))))
          + ev (X p) * (-((if c + eG ∈ srcCols yc yf then 0
              else ev γ * ev (d' (hEntry H (Q + xf p) (c + eG))))
            + (if c + eG' ∈ srcCols yc yf then 0
              else ev γ' * ev (d (hEntry H (Q + xf p) (c + eG'))))))) := by
  rw [mixed_der_two ev d d' X _ (fun p => ev_rawRaised_zero ev G H P hGH yc yf hinj c k₀ hcoarse
    hY _ (hneutral p))]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 := ev_der_raised_gen ev d P G H hGH eP eG ρ γ hP hG yc yf hinj c (Q + xf p) k₀ hcoarse hY
  have h1' := ev_der_raised_gen ev d' P G H hGH eP' eG' ρ' γ' hP' hG' yc yf hinj c (Q + xf p) k₀
    hcoarse hY
  have h2 := ev_der_der_raised_gen ev d d' P G H hGH eP eG eP' eG' ρ γ ρ' γ' hP hG hG' hρ hγ yc yf
    hinj c (Q + xf p) k₀ hcoarse hY
  simp only [rawRaised] at *
  rw [h1, h1', h2]


end Gen
end SkewRibbonRecognition.Comparison
