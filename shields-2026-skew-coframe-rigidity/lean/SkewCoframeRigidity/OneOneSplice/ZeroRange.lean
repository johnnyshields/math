/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.FixedCap.ZeroRange

/-!
# The descent of the zero range for an arbitrary cap polynomial

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Two caps at a literal `11`-splice»
(`sc:11-two-cap`, `sc:11-zero-range`).  The observation `[z^N] H C (G_B - G_{B'}) = 0` for a
cap polynomial `C` with constant term one whose coefficients use only letters below `ℓ` forces
`G_B - G_{B'}` to vanish through degree `N - L` for every letter `h_L` above `ℓ` and above every
remaining row of both diagrams.  The proof is the downward induction on `L` of the fixed-cap
zero range, with the cap `leftCoframe K` and the degree `span B + span K` replaced by an
arbitrary polynomial `C` and degree `N ≥ span B`.  Sorry-free.
-/

namespace SkewCoframeRigidity.OneOneSplice

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Polynomial
open scoped Polynomial Matrix

variable {n : ℕ}

/-- **One step of the descent of the zero range for an arbitrary cap.**  If the difference
`Q = G_B - G_{B'}` vanishes through degree `N - L - 1`, the observation extends this to degree
`N - L`, for every letter `h_L` above the remaining rows and above the letters of `C`. -/
theorem zeroRange_gen_step {B B' : BetaDiagram (n + 1)} (hBc : B.Connected)
    (hB'c : B'.Connected) {q : ℕ} (hcB : CutAt B q) (hcB' : CutAt B' q)
    (hrow : ∀ i : Fin n, i.val < q → rowPos B i = rowPos B' i)
    (hcol : ∀ j : Fin n, j.val < q → colPos B j = colPos B' j) (L : ℕ)
    (hlow : ∀ i : Fin n, q ≤ i.val → rowPos B i < L ∧ rowPos B' i < L)
    (C : CohField[X]) (hC0 : C.coeff 0 = 1) (hCL : ∀ s, C.coeff s ∈ letterField L) (N : ℕ)
    (hN : span B ≤ N)
    (hZ : ∀ j, j + (L + 1) ≤ N → (coframe B - coframe B').coeff j = 0)
    (hO : PowerSeries.coeff N (letterSeries *
      ((C * (coframe B - coframe B') : CohField[X]) : PowerSeries CohField)) = 0) :
    ∀ j, j + L ≤ N → (coframe B - coframe B').coeff j = 0 := by
  have hd : dCoframe L B = dCoframe L B' := by
    refine dCoframe_eq hBc hB'c hcB hcB' hrow hcol L hlow fun i hi hL => ?_
    have h1 := rowPos_lt_span B i
    have := hZ (rowPos B i - L) (by omega)
    rwa [Polynomial.coeff_sub, sub_eq_zero] at this
  set Q : CohField[X] := coframe B - coframe B' with hQ
  have hdQ : dSeries L (Q : PowerSeries CohField) = 0 := by
    rw [hQ, Polynomial.coe_sub, dSeries_sub]
    exact sub_eq_zero.2 hd
  have hdC : dSeries L (C : PowerSeries CohField) = 0 := by
    ext s
    rw [coeff_dSeries, Polynomial.coeff_coe, map_zero]
    exact letterDeriv_eq_zero_of_mem (hCL s)
  have hdCQ : dSeries L ((C * Q : CohField[X]) : PowerSeries CohField) = 0 := by
    rw [Polynomial.coe_mul, dSeries_mul, hdC, hdQ]; simp
  intro j hj
  have hN' := congrArg (letterDeriv L) hO
  rw [map_zero, letterDeriv_coeff_mul, dSeries_letterSeries, hdCQ, mul_zero, map_zero, add_zero,
    PowerSeries.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_coe] at hN'
  by_cases hj' : j + (L + 1) ≤ N
  · exact hZ j hj'
  · have hjN : j = N - L := by omega
    subst hjN
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, N - L)] at hN'
    · rw [hC0, one_mul] at hN'
      exact hN'
    · rintro ⟨i, l⟩ hil hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hil
      have hi : i ≠ 0 := fun h => hne (by rw [h] at hil ⊢; simp only [zero_add] at hil; rw [hil])
      rw [hZ l (by omega), mul_zero]
    · intro h; exact absurd (by simp) h

/-- **The descent of the zero range** (`sc:11-zero-range`).  If the observation
`[z^N] H C Q = 0` holds, `C` has constant term one and letters below `ℓ`, and `h_L` lies above
every remaining row of both diagrams and above `ℓ`, then `Q = G_B - G_{B'}` vanishes through
degree `N - L`. -/
theorem zeroRange_gen {B B' : BetaDiagram (n + 1)} (hBc : B.Connected) (hB'c : B'.Connected)
    {q : ℕ} (hcB : CutAt B q) (hcB' : CutAt B' q)
    (hrow : ∀ i : Fin n, i.val < q → rowPos B i = rowPos B' i)
    (hcol : ∀ j : Fin n, j.val < q → colPos B j = colPos B' j) (t : ℕ)
    (hlow : ∀ i : Fin n, q ≤ i.val → rowPos B i ≤ t ∧ rowPos B' i ≤ t)
    (C : CohField[X]) (hC0 : C.coeff 0 = 1) (ℓ : ℕ) (hCℓ : ∀ s, C.coeff s ∈ letterField ℓ)
    (N : ℕ) (hN : span B ≤ N)
    (hO : PowerSeries.coeff N (letterSeries *
      ((C * (coframe B - coframe B') : CohField[X]) : PowerSeries CohField)) = 0)
    (L : ℕ) (hLt : t < L) (hLℓ : ℓ ≤ L) :
    ∀ j, j + L ≤ N → (coframe B - coframe B').coeff j = 0 := by
  have key : ∀ d L : ℕ, L + d = N + 1 → t < L → ℓ ≤ L →
      ∀ j, j + L ≤ N → (coframe B - coframe B').coeff j = 0 := by
    intro d
    induction d with
    | zero => intro L hL _ _ j hj; omega
    | succ d ih =>
      intro L hL hLt hLℓ
      refine zeroRange_gen_step hBc hB'c hcB hcB' hrow hcol L
        (fun i hi => ⟨by have := (hlow i hi).1; omega, by have := (hlow i hi).2; omega⟩)
        C hC0 (fun s => letterField_mono hLℓ (hCℓ s)) N hN
        (ih (L + 1) (by omega) (by omega) (by omega)) hO
  by_cases h : L ≤ N + 1
  · exact key (N + 1 - L) L (by omega) hLt hLℓ
  · intro j hj; omega

end SkewCoframeRigidity.OneOneSplice
