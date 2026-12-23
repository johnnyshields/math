-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/MatrixPowersAlgebra.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/MatrixPowersAlgebra.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/MatrixPowersAlgebra.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The coframe-pair algebra of the mixed matrix-power lemma

Formalizes `shields-2026-skew-ribbon-recognition.tex`, «The mixed finite block»
(`ph:matrix-powers`, Appendix C.3): the finite algebra that turns the two cutoff equations at
`b = 1` into the sum and product of the clipped coframe pair.

For polynomials `G, G', C, C'` of degree below `M` and a series `Hp = H̄^p` with constant
coefficient one, put `A = [Hp C]_{<M}` and `A' = [Hp C']_{<M}`.

* `matrixPowers_sum`: the whole ungraded equations at the cutoffs `d = 1, …, M - 1` are exactly
  the equality `G + A = G' + A'` (the constant terms agree because `G`, `C` have constant
  coefficient one).
* `matrixPowers_product`: the equalities of the coefficients of degrees `0, …, 2M - 2` of
  `G A - G' A'` give the product equality, since both products have degree at most `2M - 2`.
* `matrixPowers_dichotomy`: in the domain `K[z]`, a common sum and product give `G = G'` and
  `A = A'`, or `G = A'` and `G' = A`.

Sorry-free.  The chart-side input, that the cutoff equations of the mixed finite block take this
form with `L_D = κ (C - C')_{M-D}` and `R_D^{bd} = κ (G - G')_{M-D}`, is not formalized here.
-/

namespace SkewRibbonRecognition.Completion

open Polynomial PowerSeries

variable {K : Type*} [CommRing K]

/-- The clipped product `[Hp C]_{<M}` of the coframe with the power of the normalized clock. -/
noncomputable def clipProd (M : ℕ) (Hp : K⟦X⟧) (C : K[X]) : K[X] :=
  PowerSeries.trunc M (Hp * (C : K⟦X⟧))

theorem coeff_clipProd (M : ℕ) (Hp : K⟦X⟧) (C : K[X]) (n : ℕ) :
    (clipProd M Hp C).coeff n = if n < M then PowerSeries.coeff n (Hp * (C : K⟦X⟧)) else 0 := by
  unfold clipProd
  rw [PowerSeries.coeff_trunc]

/-- **The sum equation.**  The cutoff equations
`(G - G')_{M-d} + [u^{M-d}] Hp (C - C') = 0`, `1 ≤ d < M`, together with the common constant
coefficient of the two coframes, give `G + [Hp C]_{<M} = G' + [Hp C']_{<M}` once all four
polynomials have degree below `M`. -/
theorem matrixPowers_sum {M : ℕ} {Hp : K⟦X⟧} (hHp : PowerSeries.coeff 0 Hp = 1)
    {G G' C C' : K[X]} (hG : G.natDegree < M) (hG' : G'.natDegree < M)
    (hG0 : G.coeff 0 = G'.coeff 0) (hC0 : C.coeff 0 = C'.coeff 0)
    (hcut : ∀ d, 1 ≤ d → d < M →
      (G - G').coeff (M - d) + PowerSeries.coeff (M - d) (Hp * ((C - C' : K[X]) : K⟦X⟧)) = 0) :
    G + clipProd M Hp C = G' + clipProd M Hp C' := by
  ext n
  simp only [Polynomial.coeff_add, coeff_clipProd]
  by_cases hn : n < M
  · simp only [hn, ite_true]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have h1 : PowerSeries.coeff 0 (Hp * (C : K⟦X⟧)) = C.coeff 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hHp]; simp
      have h2 : PowerSeries.coeff 0 (Hp * (C' : K⟦X⟧)) = C'.coeff 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hHp]; simp
      rw [h1, h2, hG0, hC0]
    · have := hcut (M - n) (by omega) (by omega)
      rw [show M - (M - n) = n by omega, Polynomial.coeff_sub, Polynomial.coe_sub,
        mul_sub, map_sub] at this
      have e : G.coeff n + PowerSeries.coeff n (Hp * (C : K⟦X⟧)) =
          G'.coeff n + PowerSeries.coeff n (Hp * (C' : K⟦X⟧)) := by linear_combination this
      exact e
  · simp only [hn, ite_false, add_zero]
    have a1 := Polynomial.coeff_eq_zero_of_natDegree_lt (p := G) (n := n) (by omega)
    have a2 := Polynomial.coeff_eq_zero_of_natDegree_lt (p := G') (n := n) (by omega)
    rw [a1, a2]

/-- The clipped product has degree below `M`. -/
theorem natDegree_clipProd_lt {M : ℕ} (hM : 0 < M) (Hp : K⟦X⟧) (C : K[X]) :
    (clipProd M Hp C).natDegree < M := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  exact PowerSeries.natDegree_trunc_lt _ _

/-- **The product equation.**  Polynomials of degree below `M` have a product of degree at most
`2M - 2`, so agreement of the coefficients of degrees `0, …, 2M - 2` is equality of the products. -/
theorem matrixPowers_product {M : ℕ} (hM : 0 < M) {P Q P' Q' : K[X]}
    (hP : P.natDegree < M) (hQ : Q.natDegree < M) (hP' : P'.natDegree < M)
    (hQ' : Q'.natDegree < M)
    (hcoef : ∀ n, n ≤ 2 * M - 2 → (P * Q).coeff n = (P' * Q').coeff n) : P * Q = P' * Q' := by
  ext n
  by_cases hn : n ≤ 2 * M - 2
  · exact hcoef n hn
  · have h1 : (P * Q).natDegree < n := by
      have := Polynomial.natDegree_mul_le (p := P) (q := Q); omega
    have h2 : (P' * Q').natDegree < n := by
      have := Polynomial.natDegree_mul_le (p := P') (q := Q'); omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, Polynomial.coeff_eq_zero_of_natDegree_lt h2]

/-- **The dichotomy.**  Two pairs with the same sum and the same product in an integral domain
are equal as unordered pairs. -/
theorem matrixPowers_dichotomy {R : Type*} [CommRing R] [IsDomain R] {G A G' A' : R}
    (hs : G + A = G' + A') (hp : G * A = G' * A') :
    (G = G' ∧ A = A') ∨ (G = A' ∧ A = G') := by
  have h : (G - G') * (G - A') = 0 := by
    have : A = G' + A' - G := by linear_combination hs
    rw [this] at hp
    linear_combination (-1 : R) * hp
  rcases mul_eq_zero.mp h with h | h
  · left
    have h1 : G = G' := sub_eq_zero.mp h
    exact ⟨h1, by linear_combination hs - h1⟩
  · right
    have h1 : G = A' := sub_eq_zero.mp h
    exact ⟨h1, by linear_combination hs - h1⟩

end SkewRibbonRecognition.Completion
