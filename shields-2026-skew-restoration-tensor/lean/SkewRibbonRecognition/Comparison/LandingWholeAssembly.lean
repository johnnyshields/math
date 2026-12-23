-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWholeAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWholeAssembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWholeAssembly.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# From the cutoff equations to the diagonal gradient equation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`: the
step from the cutoff-`a` equation
`∑_D C_{a,D} F_{D+a,i}(H_R) + ∂_i S_a = 0` (`ph:ordinary-gradient`) and the whole response
`F_n = [u^{n-1}](A(R(u)) x + b(R(u)))` with `A_PP = C_PP / R_0`, `A_GG = R_0 C_GG` and constant
`A_PG`, to the diagonal form `diag(H_a C_PP, J_a C_GG) x + Φ_a + ∇S_a = 0`, where
`H_a = ∑_D C_{a,D} U_{D+a-1}`, `J_a = ∑_D C_{a,D} R_{D+a-1}` and `Φ_a = ∑_D C_{a,D} b_{D+a}`.

The whole response enters through its coefficient matrices `WholeMatrix` at orders `n ≥ 2`: the
`PG` block is constant in `u` and so contributes only at order one.  The theorem
`gradient_of_cutoff` does not use that the weights `c` come from a coarse array; it consumes any
finite family of orders and weights.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Finset

variable {K : Type*} [CommRing K] {ιP ιG : Type*} [Fintype ιP] [Fintype ιG]

/-- The coefficient matrix of the whole response `[u^{n-1}] (A(R(u)) x)` at an order `n ≥ 2`:
`U_{n-1} C_PP` on the numerator block, `R_{n-1} C_GG` on the denominator block, and zero on the
constant mixed blocks.  `U` and `R` are the coefficient sequences of `1/R(u)` and `R(u)`. -/
def WholeMatrix (C : ιP ⊕ ιG → ιP ⊕ ιG → K) (U R : ℕ → K) (n : ℕ) : ιP ⊕ ιG → ιP ⊕ ιG → K :=
  Sum.elim (fun p => Sum.elim (fun p' => U (n - 1) * C (.inl p) (.inl p')) (fun _ => 0))
    (fun g => Sum.elim (fun _ => 0) (fun g' => R (n - 1) * C (.inr g) (.inr g')))

/-- The diagonal matrix `diag(H C_PP, J C_GG)` of `ph:gradient`. -/
def DiagMatrix (C : ιP ⊕ ιG → ιP ⊕ ιG → K) (H J : K) : ιP ⊕ ιG → ιP ⊕ ιG → K :=
  Sum.elim (fun p => Sum.elim (fun p' => H * C (.inl p) (.inl p')) (fun _ => 0))
    (fun g => Sum.elim (fun _ => 0) (fun g' => J * C (.inr g) (.inr g')))

omit [Fintype ιP] [Fintype ιG] in
/-- The cutoff-weighted sum of the whole coefficient matrices is the diagonal matrix of
`H_a = ∑ c_n U_{n-1}` and `J_a = ∑ c_n R_{n-1}`. -/
theorem sum_wholeMatrix (C : ιP ⊕ ιG → ιP ⊕ ιG → K) (U R : ℕ → K) (s : Finset ℕ) (c : ℕ → K)
    (i j : ιP ⊕ ιG) :
    ∑ n ∈ s, c n * WholeMatrix C U R n i j
      = DiagMatrix C (∑ n ∈ s, c n * U (n - 1)) (∑ n ∈ s, c n * R (n - 1)) i j := by
  rcases i with p | g <;> rcases j with p' | g' <;>
    simp [WholeMatrix, DiagMatrix, Finset.sum_mul, mul_assoc]

/-- **The diagonal gradient equation from the cutoff equation.**  If the whole response at the
orders `n ∈ s` is `F_{n,i} = ∑_j N_{n,i,j} x_j + b_{n,i}` with `N_n = WholeMatrix C U R n`, and the
weighted cutoff equation `∑_n c_n F_{n,i} + ∂_i S = 0` holds for every `i`, then
`∑_j diag(H C_PP, J C_GG)_{ij} x_j + Φ_i + ∂_i S = 0`, with `H = ∑ c_n U_{n-1}`,
`J = ∑ c_n R_{n-1}` and `Φ_i = ∑ c_n b_{n,i}`. -/
theorem gradient_of_cutoff (C : ιP ⊕ ιG → ιP ⊕ ιG → K) (U R : ℕ → K) (s : Finset ℕ) (c : ℕ → K)
    (x : ιP ⊕ ιG → K) (b : ℕ → ιP ⊕ ιG → K) (F : ℕ → ιP ⊕ ιG → K) (dS : ιP ⊕ ιG → K)
    (hF : ∀ n ∈ s, ∀ i, F n i = ∑ j, WholeMatrix C U R n i j * x j + b n i)
    (hcut : ∀ i, ∑ n ∈ s, c n * F n i + dS i = 0) (i : ιP ⊕ ιG) :
    ∑ j, DiagMatrix C (∑ n ∈ s, c n * U (n - 1)) (∑ n ∈ s, c n * R (n - 1)) i j * x j
      + (∑ n ∈ s, c n * b n i) + dS i = 0 := by
  have h1 : ∑ n ∈ s, c n * F n i
      = ∑ j, (∑ n ∈ s, c n * WholeMatrix C U R n i j) * x j + ∑ n ∈ s, c n * b n i := by
    rw [Finset.sum_congr rfl fun n hn => by rw [hF n hn i, mul_add, Finset.mul_sum]]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => by ring
  have := hcut i
  rw [h1] at this
  simpa only [sum_wholeMatrix] using this

omit [Fintype ιP] [Fintype ιG] in
/-- The three coefficients of the diagonal gradient equation are outside constant when the
weights, the two series coefficients and the whole constants `b` are. -/
theorem constants_of_cutoff (D : ιP ⊕ ιG → Derivation ℤ K K) (U R c : ℕ → K) (s : Finset ℕ)
    (b : ℕ → ιP ⊕ ιG → K) (hc : ∀ k n, D k (c n) = 0) (hU : ∀ k n, D k (U n) = 0)
    (hR : ∀ k n, D k (R n) = 0) (hb : ∀ k n i, D k (b n i) = 0) (k : ιP ⊕ ιG) :
    D k (∑ n ∈ s, c n * U (n - 1)) = 0 ∧ D k (∑ n ∈ s, c n * R (n - 1)) = 0 ∧
      ∀ i, D k (∑ n ∈ s, c n * b n i) = 0 := by
  have key : ∀ (f g : ℕ → K), (∀ n, D k (f n) = 0) → (∀ n, D k (g n) = 0) →
      D k (∑ n ∈ s, f n * g n) = 0 := by
    intro f g hf hg
    rw [map_sum]
    exact Finset.sum_eq_zero fun n _ => by
      rw [Derivation.leibniz, hf, hg]; simp
  exact ⟨key _ _ (hc k) (fun n => hU k _), key _ _ (hc k) (fun n => hR k _),
    fun i => key _ (fun n => b n i) (hc k) (fun n => hb k n i)⟩

end SkewRibbonRecognition.Comparison
