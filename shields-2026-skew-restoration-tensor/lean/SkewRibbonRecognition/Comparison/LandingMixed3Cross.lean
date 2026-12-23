-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed3Cross.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed3Cross.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed3Cross.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.TwoKindCrossing
import SkewRibbonRecognition.Comparison.LandingMixed3Row

/-!
# The pulse crossing on the mixed square baseline

Formalizes `shields-2026-skew-ribbon-recognition.tex`, proof of `ph:finite-block`, the one- and
two-wave equations at a mixed finer.  The rows of the mixed source are all fixed, and its columns
are the square baseline `D_s` with some columns `j r + s` replaced by coarse columns `k r + t`.
The coarse-coarse block of the ordinary compression is therefore the entry
`(D⁻¹ (T_Q - D_Q D⁻¹ T))_{(j,σ), k}` of the column record `(e_k; u)`, `T + D u = 0`, against the
baseline row `(j, σ)` of `D⁻¹`, that is `∑_p (D⁻¹)_{(j,σ),p} π_p` with `π_p` the raised value of
the record at the fixed row `p`.

* `rawRaised`: the raised value of the column record.
* `mixedCompress`, `mixedCompress_record`: the entry as a matrix product, and as `∑_p X_p π_p` for
  a null record.
* `mixed_pulse_one_gen`, `mixed_pulse_two_gen`: at a base point where every raised value vanishes,
  the first and second variations of the entry under general numerator and denominator pulses,
  with the row of `D⁻¹` varying only through its own entries.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K]
  {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The raised value of the column record `(e_{k₀}; u)`, `u_q = [z^{y_q}] (z^c G)`, at the row
`N`. -/
noncomputable def rawRaised (H G : Kc⟦X⟧) (c : ℕ) (yc : m → ℕ) (yf : n → ℕ) (k₀ : m) (N : ℕ) : Kc :=
  hEntry H N (yc k₀) + ∑ q, hEntry H N (yf q) * shiftCoeff G c (yf q)

omit [Algebra ℚ Kc] [DecidableEq n] in
/-- **The raised values of the base point record vanish at the fixed rows.** -/
theorem ev_rawRaised_zero (ev : Kc →+* K) (G H P : Kc⟦X⟧) (hGP : G * H = P) (yc : m → ℕ)
    (yf : n → ℕ) (hinj : Function.Injective (colVal yc yf)) (c : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0)
    (hY : ∀ m', coeff m' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = c + m') (N : ℕ)
    (hneutral : c ≤ N → ev (coeff (N - c) P) = 0) :
    ev (rawRaised H G c yc yf k₀ N) = 0 := by
  have hcoarse' : ∀ k, shiftCoeff (PowerSeries.map ev G) c (yc k) = if k = k₀ then 1 else 0 :=
      fun k => by
    have := congrArg ev (hcoarse k)
    simp only [shiftCoeff] at this ⊢
    split_ifs at this ⊢ <;> simp_all
  have hev : ∀ N y, ev (hEntry H N y) = hEntry (PowerSeries.map ev H) N y := fun N y => by
    simp only [hEntry]; split_ifs <;> simp
  have hevS : ∀ y, ev (shiftCoeff G c y) = shiftCoeff (PowerSeries.map ev G) c y := fun y => by
    simp only [shiftCoeff]; split_ifs <;> simp
  simp only [rawRaised, map_add, map_sum, map_mul, hev, hevS]
  rw [ev_sum_columns ev G H yc yf hinj c _ k₀ hcoarse' hY, ← map_mul, hGP]
  split_ifs with h
  · rw [coeff_map]; exact hneutral h
  · rfl

omit [Algebra ℚ Kc] in
/-- **The mixed compression** `D⁻¹ (T_Q - D_Q D⁻¹ T)` of the square baseline `D` against the
coarse columns `T`, with raised blocks `D_Q`, `T_Q`. -/
def mixedCompress (Dinv DQ : Matrix n n Kc) (T TQ : Matrix n m Kc) : Matrix n m Kc :=
  Dinv * (TQ - DQ * Dinv * T)

omit [Algebra ℚ Kc] [DecidableEq m] in
/-- **The mixed compression of a null record is the row of `D⁻¹` against the raised values.**
If `T + D u = 0` and `D⁻¹ D = 1`, the entry at the baseline row `a` and the coarse column `k` is
`∑_p (D⁻¹)_{a p} (T_Q + D_Q u)_p`. -/
theorem mixedCompress_record (D Dinv DQ : Matrix n n Kc) (T TQ : Matrix n m Kc)
    (hD : Dinv * D = 1) (k : m) (u : n → Kc) (hu : ∀ p, T p k + ∑ q, D p q * u q = 0) (a : n) :
    mixedCompress Dinv DQ T TQ a k
      = ∑ p, Dinv a p * (TQ p k + ∑ q, DQ p q * u q) := by
  unfold mixedCompress
  have hT : (fun x => T x k) = -(D *ᵥ u) := by
    funext p
    simpa [mulVec, dotProduct] using eq_neg_of_add_eq_zero_left (hu p)
  have hDT : ∀ p, (Dinv * T) p k = -u p := by
    intro p
    have := congrFun (congrArg (Dinv *ᵥ ·) hT) p
    simp only [mulVec_neg, mulVec_mulVec, hD, one_mulVec, Pi.neg_apply] at this
    simpa [mulVec, dotProduct, mul_apply] using this
  have e1 : (DQ * Dinv * T) = DQ * (Dinv * T) := Matrix.mul_assoc _ _ _
  have e2 : ∀ p, (DQ * Dinv * T) p k = -∑ q, DQ p q * u q := by
    intro p
    rw [e1, mul_apply]
    simp only [hDT, mul_neg, Finset.sum_neg_distrib]
  rw [mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [Matrix.sub_apply, e2, sub_neg_eq_add]

omit [DecidableEq m] [DecidableEq n] in
/-- **The first variation of the mixed entry at a base point.**  If every raised value vanishes at
the base point, `ev (d (∑_p X_p π_p)) = ∑_p ev X_p ev (d π_p)`. -/
theorem mixed_der_one (ev : Kc →+* K) (d : Derivation ℚ Kc Kc) (X π : n → Kc)
    (h0 : ∀ p, ev (π p) = 0) :
    ev (d (∑ p, X p * π p)) = ∑ p, ev (X p) * ev (d (π p)) := by
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, h0, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun p _ => by ring

omit [DecidableEq m] [DecidableEq n] in
/-- **The second variation of the mixed entry at a base point.** -/
theorem mixed_der_two (ev : Kc →+* K) (d d' : Derivation ℚ Kc Kc) (X π : n → Kc)
    (h0 : ∀ p, ev (π p) = 0) :
    ev (d' (d (∑ p, X p * π p)))
      = ∑ p, (ev (d' (X p)) * ev (d (π p)) + ev (d (X p)) * ev (d' (π p))
          + ev (X p) * ev (d' (d (π p)))) := by
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, h0, mul_zero, zero_mul,
    zero_add, add_zero]
  exact Finset.sum_congr rfl fun p _ => by ring


/-- **The mixed one-wave crossing under a general pulse.**  At the base point, the first variation
of `∑_p X_p π_p` is the row `X` read against the single raised row the numerator pulse meets, minus
the omitted denominator part. -/
theorem mixed_pulse_one_gen (ev : Kc →+* K) (d : Derivation ℚ Kc Kc) (P G H : Kc⟦X⟧)
    (hGH : G * H = P) (eP eG : ℕ) (ρ γ : Kc)
    (hP : ∀ m', d (coeff m' P) = if m' = eP then ρ else 0)
    (hG : ∀ m', d (coeff m' G) = if m' = eG then γ else 0) (yc : m → ℕ) (yf : n → ℕ)
    (hinj : Function.Injective (colVal yc yf)) (c : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0)
    (hY : ∀ m', coeff m' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (hneutral : ∀ N, c ≤ N → ev (coeff (N - c) P) = 0) (X : n → Kc) (xf : n → ℕ) (Q : ℕ) :
    ev (d (∑ p, X p * rawRaised H G c yc yf k₀ (Q + xf p)))
      = ∑ p, ev (X p) * ((if Q + xf p = c + eP then ev ρ else 0)
          - (if c + eG ∈ srcCols yc yf then 0 else ev γ * ev (hEntry H (Q + xf p) (c + eG)))) := by
  rw [mixed_der_one ev d X _ (fun p => ev_rawRaised_zero ev G H P hGH yc yf hinj c k₀ hcoarse hY _
    (hneutral _))]
  exact Finset.sum_congr rfl fun p _ => by
    rw [show d (rawRaised H G c yc yf k₀ (Q + xf p)) = _ from
      (by exact (rfl : d (rawRaised H G c yc yf k₀ (Q + xf p)) = d _))]
    rw [rawRaised, ev_der_raised_gen ev d P G H hGH eP eG ρ γ hP hG yc yf hinj c _ k₀ hcoarse hY]

/-- **The mixed two-wave crossing under general pulses.** -/
theorem mixed_pulse_two_gen (ev : Kc →+* K) (d d' : Derivation ℚ Kc Kc) (P G H : Kc⟦X⟧)
    (hGH : G * H = P) (eP eG eP' eG' : ℕ) (ρ γ ρ' γ' : Kc)
    (hP : ∀ m', d (coeff m' P) = if m' = eP then ρ else 0)
    (hG : ∀ m', d (coeff m' G) = if m' = eG then γ else 0)
    (hP' : ∀ m', d' (coeff m' P) = if m' = eP' then ρ' else 0)
    (hG' : ∀ m', d' (coeff m' G) = if m' = eG' then γ' else 0)
    (hρ : d' ρ = 0) (hγ : d' γ = 0) (yc : m → ℕ) (yf : n → ℕ)
    (hinj : Function.Injective (colVal yc yf)) (c : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0)
    (hY : ∀ m', coeff m' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (hneutral : ∀ N, c ≤ N → ev (coeff (N - c) P) = 0) (X : n → Kc) (xf : n → ℕ) (Q : ℕ) :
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
    hY _ (hneutral _))]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 := ev_der_raised_gen ev d P G H hGH eP eG ρ γ hP hG yc yf hinj c (Q + xf p) k₀ hcoarse hY
  have h1' := ev_der_raised_gen ev d' P G H hGH eP' eG' ρ' γ' hP' hG' yc yf hinj c (Q + xf p) k₀
    hcoarse hY
  have h2 := ev_der_der_raised_gen ev d d' P G H hGH eP eG eP' eG' ρ γ ρ' γ' hP hG hG' hρ hγ yc yf
    hinj c (Q + xf p) k₀ hcoarse hY
  simp only [rawRaised] at *
  rw [h1, h1', h2]

end SkewRibbonRecognition.Comparison
