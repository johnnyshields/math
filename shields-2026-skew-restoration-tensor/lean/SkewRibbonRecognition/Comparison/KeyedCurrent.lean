-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/KeyedCurrent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/KeyedCurrent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/KeyedCurrent.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Derivation.Basic
import SkewRibbonRecognition.Comparison.EffectiveCurrent
import SkewRibbonRecognition.Comparison.WholeSubstitution
import SkewRibbonRecognition.Comparison.Defs

/-!
# The keyed effective current, the inverse variation and units of the substitution

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:effective-current`, `ph:finite-block`).

* `trace_adjugate_mul_keyed`: for a coarse matrix indexed by the rows and columns of a profile,
  `tr (adj S · W) = ∑_{i,j} 𝒜(ξ_i, ζ_j) W_{i j}`, with `𝒜 = keyedAdj` the adjugate keyed by the beta
  values (zero at an absent flag).  With `effective_current_adjugate` this is the keyed form
  `∑_{j,k} Δ𝒜(j,k) (W K_Q U)_{j,k} = 0` of `ph:effective-current` (`keyed_effective_current`).
* `derivation_inv`: the inverse variation `d(D⁻¹) = -D⁻¹ (dD) D⁻¹`, entrywise, for a matrix
  over a commutative ring with a derivation and an invertible determinant.
* `isUnit_substAt`: the substitution `x_i ↦ f_i` of power series over a field sends every nonzero
  polynomial to a unit when the constant coefficients of the `f_i` are algebraically independent
  over `ℚ`; this is the hypothesis of `wholeSubst` and `derivation_wholeSubst`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix SkewGluing

section Keyed

variable {n : ℕ}

theorem keyedAdj_beta (P : Profile n) (i j : Fin (n + 1)) :
    keyedAdj P (P.xi i) (P.zeta j) = adjugate (jtMatrix P 0) j i := by
  classical
  have hx : ∃ i', P.xi i' = P.xi i := ⟨i, rfl⟩
  have hy : ∃ j', P.zeta j' = P.zeta j := ⟨j, rfl⟩
  unfold keyedAdj
  rw [dif_pos hx, dif_pos hy]
  have h1 : hx.choose = i := P.xi_strictAnti.injective hx.choose_spec
  have h2 : hy.choose = j := P.zeta_strictAnti.injective hy.choose_spec
  rw [h1, h2]

/-- The keyed trace: `tr (adj S · W) = ∑_{i,j} 𝒜(ξ_i, ζ_j) W_{i j}` for the coarse matrix of a
profile. -/
theorem trace_adjugate_mul_keyed (P : Profile n) (W : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda) :
    trace (adjugate (jtMatrix P 0) * W) = ∑ i, ∑ j, keyedAdj P (P.xi i) (P.zeta j) * W i j := by
  simp only [trace, diag, mul_apply, keyedAdj_beta]
  rw [Finset.sum_comm]

/-- **`ph:effective-current`, keyed form.**  For two coarse profiles on the same flag positions,
with Schur complements `jtMatrix P 0`, `jtMatrix P' 0` inverted by `S'`, `S''` and of equal
determinant, equal compressed traces `tr (S'·W) = tr (S''·W)` give
`∑_{i,j} (𝒜_V - 𝒜_{V'})(ξ_i, ζ_j) W_{i j} = 0`. -/
theorem keyed_effective_current (P P' : Profile n) (hxi : P.xi = P'.xi) (hzeta : P.zeta = P'.zeta)
    (S' S'' W : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda)
    (hS : jtMatrix P 0 * S' = 1) (hT : jtMatrix P' 0 * S'' = 1)
    (hdet : (jtMatrix P 0).det = (jtMatrix P' 0).det)
    (h : trace (S' * W) = trace (S'' * W)) :
    ∑ i, ∑ j, (keyedAdj P (P.xi i) (P.zeta j) - keyedAdj P' (P.xi i) (P.zeta j)) * W i j = 0 := by
  have e := effective_current_adjugate (jtMatrix P 0) S' S'' (jtMatrix P' 0) _ hS hT rfl
    hdet.symm W h
  rw [Matrix.sub_mul, trace_sub, trace_adjugate_mul_keyed, trace_adjugate_mul_keyed,
    ← Finset.sum_sub_distrib] at e
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hxi, hzeta, sub_mul]

end Keyed

section InverseVariation

variable {R : Type*} [CommRing R] [Algebra ℚ R] {m : Type*} [Fintype m] [DecidableEq m]

/-- The entrywise image of a matrix under a derivation. -/
def derMatrix (d : Derivation ℚ R R) (A : Matrix m m R) : Matrix m m R :=
  A.map d

theorem derMatrix_mul (d : Derivation ℚ R R) (A B : Matrix m m R) :
    derMatrix d (A * B) = derMatrix d A * B + A * derMatrix d B := by
  ext i j
  simp only [derMatrix, map_apply, mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype m] in
theorem derMatrix_one (d : Derivation ℚ R R) : derMatrix d (1 : Matrix m m R) = 0 := by
  ext i j
  simp only [derMatrix, map_apply, one_apply, Matrix.zero_apply]
  split_ifs <;> simp

/-- **The inverse variation** `d(D⁻¹) = -D⁻¹ (dD) D⁻¹`. -/
theorem derivation_inv (d : Derivation ℚ R R) (D : Matrix m m R) (hD : IsUnit D.det) :
    derMatrix d D⁻¹ = -(D⁻¹ * derMatrix d D * D⁻¹) := by
  have h1 : D⁻¹ * D = 1 := nonsing_inv_mul D hD
  have h2 : D * D⁻¹ = 1 := mul_nonsing_inv D hD
  have e := congrArg (derMatrix d) h1
  rw [derMatrix_mul, derMatrix_one] at e
  have e' : derMatrix d D⁻¹ * D * D⁻¹ = -(D⁻¹ * derMatrix d D) * D⁻¹ := by
    rw [eq_neg_of_add_eq_zero_left e]
  rw [Matrix.mul_assoc, h2, Matrix.mul_one] at e'
  rw [e', Matrix.neg_mul]

end InverseVariation

section Units

open MvPolynomial PowerSeries

variable {ι : Type*} {K : Type*} [Field K] [Algebra ℚ K]

theorem constantCoeff_substAt (f : ι → PowerSeries K) (s : MvPolynomial ι ℚ) :
    constantCoeff (substAt f s) = aeval (fun i => constantCoeff (f i)) s := by
  unfold substAt
  induction s using MvPolynomial.induction_on with
  | C a => simp [aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, hp]

/-- **The substitution sends nonzero polynomials to units**, when the constant coefficients of the
substituted power series are algebraically independent over `ℚ`. -/
theorem isUnit_substAt (f : ι → PowerSeries K)
    (hind : AlgebraicIndependent ℚ fun i => constantCoeff (f i)) :
    ∀ s ∈ nonZeroDivisors (MvPolynomial ι ℚ), IsUnit (substAt f s) := by
  intro s hs
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hc : constantCoeff (substAt f s) = aeval (fun i => constantCoeff (f i)) s :=
    constantCoeff_substAt f s
  have hne : aeval (fun i => constantCoeff (f i)) s ≠ 0 := by
    intro h0
    exact hs0 (hind (by rw [h0, map_zero]))
  rw [PowerSeries.isUnit_iff_constantCoeff, hc]
  exact hne.isUnit

end Units

end SkewRibbonRecognition.Comparison
