/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultiplePairedAction
import Shields.LinearAlgebra.Matrix.ToeplitzLower

/-!
# The packed probe identity for Toeplitz coframes

The paired action `(Q₁ + Q₂) v` of two readings on a spectator direction `v` depends only on the
product of the two gauges (`normalized_pair_direction_eq_of_fixed_product_quotient`).  When the
gauges are lower-triangular Toeplitz matrices of series, the commutation hypotheses of that theorem
are automatic, the product is the convolution, and the whole hypothesis `hprod` of the paper's
`eq:packed-intervals-P` reduces to one series statement: the product of the two actual coframes
equals the product of the two native coframes times a series whose coefficients the spectator
derivation kills.  That series is the coarse-only quotient.

Open input: the coarse-only quotient (`hser`, `hu`) — one equality of truncated series and the
vanishing of the quotient's coefficients under the derivation.
-/

open scoped Matrix

namespace SkewRestorationBash

section Toeplitz

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K]

open Shields

theorem matrixDerivative_toeplitzLower (d : Derivation R K K) (a : ℕ → K) (n : ℕ) :
    matrixDerivative d (toeplitzLower a n) = toeplitzLower (fun k => d (a k)) n := by
  refine Matrix.ext fun i j => ?_
  simp only [matrixDerivative, Matrix.map_apply, toeplitzLower_apply]
  split_ifs <;> simp

theorem toeplitzLower_congr {a b : ℕ → K} {n : ℕ} (h : ∀ k < n, a k = b k) :
    toeplitzLower a n = toeplitzLower b n := by
  refine Matrix.ext fun i j => ?_
  simp only [toeplitzLower_apply]
  split_ifs with hji
  · exact h _ (by have := i.isLt; omega)
  · rfl

theorem convCoeff_comm (a b : ℕ → K) : convCoeff a b = convCoeff b a := by
  funext k
  simp only [convCoeff]
  rw [← Finset.sum_range_reflect (fun j => b (k - j) * a j) (k + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk := Finset.mem_range_succ_iff.1 hj
  rw [show k + 1 - 1 - j = k - j from by omega, show k - (k - j) = j from by omega, mul_comm]

theorem toeplitzLower_commute (a b : ℕ → K) (n : ℕ) :
    Commute (toeplitzLower a n) (toeplitzLower b n) := by
  change toeplitzLower a n * toeplitzLower b n = toeplitzLower b n * toeplitzLower a n
  rw [toeplitzLower_mul, toeplitzLower_mul, convCoeff_comm]

/-- A series killed coefficientwise has Toeplitz matrix of zero derivative. -/
theorem matrixDerivative_toeplitzLower_eq_zero (d : Derivation R K K) (u : ℕ → K) (n : ℕ)
    (hu : ∀ k < n, d (u k) = 0) :
    matrixDerivative d (toeplitzLower u n) = 0 := by
  refine Matrix.ext fun i j => ?_
  simp only [matrixDerivative, Matrix.map_apply, toeplitzLower_apply, Matrix.zero_apply]
  split_ifs with hji
  · exact hu _ (by have := i.isLt; omega)
  · simp

variable {n : ℕ}

/-- A Toeplitz matrix commutes with the connection of every Toeplitz gauge. -/
theorem commute_connection_of_toeplitz (d : Derivation R K K) (G : (Matrix (Fin n) (Fin n) K)ˣ)
    (a b : ℕ → K) (hG : (↑G : Matrix (Fin n) (Fin n) K) = toeplitzLower a n) :
    Commute (toeplitzLower b n) (gaugeConnection d G) := by
  unfold gaugeConnection
  refine Commute.mul_right ?_ ?_
  · have h1 : Commute (toeplitzLower b n) (↑G : Matrix (Fin n) (Fin n) K) := by
      rw [hG]; exact toeplitzLower_commute _ _ _
    exact h1.units_inv_right
  · rw [hG, matrixDerivative_toeplitzLower]
    exact toeplitzLower_commute _ _ _

/-- **The packed probe identity, Toeplitz form.**  The paired normalized action of two readings
agrees with that of the two native readings on the derivative column, once the product of the two
actual coframes is the product of the two native ones times a series killed by the derivation. -/
theorem packed_pair_identity_toeplitz (d : Derivation R K K)
    (G₁ G₂ G₁' G₂' U : (Matrix (Fin n) (Fin n) K)ˣ)
    (a₁ a₂ a₁' a₂' u : ℕ → K)
    (hG₁ : (↑G₁ : Matrix (Fin n) (Fin n) K) = toeplitzLower a₁ n)
    (hG₂ : (↑G₂ : Matrix (Fin n) (Fin n) K) = toeplitzLower a₂ n)
    (hG₁' : (↑G₁' : Matrix (Fin n) (Fin n) K) = toeplitzLower a₁' n)
    (hG₂' : (↑G₂' : Matrix (Fin n) (Fin n) K) = toeplitzLower a₂' n)
    (hU : (↑U : Matrix (Fin n) (Fin n) K) = toeplitzLower u n)
    (hser : ∀ k < n, convCoeff a₁ a₂ k = convCoeff (convCoeff a₁' a₂') u k)
    (hu : ∀ k < n, d (u k) = 0)
    (h : ℕ → K) (P₁ P₂ P₁' P₂' : Matrix (Fin n) (Fin n) K) (e : Fin n → K)
    (he : columnDerivative d e = 0)
    (hP₁ : matrixDerivative d P₁ = P₁ * matrixDerivative d (toeplitzLower h n) * P₁)
    (hP₂ : matrixDerivative d P₂ = P₂ * matrixDerivative d (toeplitzLower h n) * P₂)
    (hP₁' : matrixDerivative d P₁' = P₁' * matrixDerivative d (toeplitzLower h n) * P₁')
    (hP₂' : matrixDerivative d P₂' = P₂' * matrixDerivative d (toeplitzLower h n) * P₂')
    (hR₁ : (↑G₁ : Matrix (Fin n) (Fin n) K) *ᵥ e = creationColumn P₁ (toeplitzLower h n) e)
    (hR₂ : (↑G₂ : Matrix (Fin n) (Fin n) K) *ᵥ e = creationColumn P₂ (toeplitzLower h n) e)
    (hR₁' : (↑G₁' : Matrix (Fin n) (Fin n) K) *ᵥ e = creationColumn P₁' (toeplitzLower h n) e)
    (hR₂' : (↑G₂' : Matrix (Fin n) (Fin n) K) *ᵥ e = creationColumn P₂' (toeplitzLower h n) e) :
    (normalizedInverse G₁ P₁ + normalizedInverse G₂ P₂) *ᵥ
        (matrixDerivative d (toeplitzLower h n) *ᵥ e) =
      (normalizedInverse G₁' P₁' + normalizedInverse G₂' P₂') *ᵥ
        (matrixDerivative d (toeplitzLower h n) *ᵥ e) := by
  have hprod : G₁ * G₂ = G₁' * G₂' * U := by
    apply Units.ext
    simp only [Units.val_mul]
    rw [hG₁, hG₂, hG₁', hG₂', hU, toeplitzLower_mul, toeplitzLower_mul, toeplitzLower_mul]
    exact toeplitzLower_congr hser
  have hUd : matrixDerivative d (↑U : Matrix (Fin n) (Fin n) K) = 0 := by
    rw [hU]; exact matrixDerivative_toeplitzLower_eq_zero d u n hu
  have hG12' : (↑(G₁' * G₂') : Matrix (Fin n) (Fin n) K) = toeplitzLower (convCoeff a₁' a₂') n := by
    rw [Units.val_mul, hG₁', hG₂', toeplitzLower_mul]
  have hHc : ∀ (G : (Matrix (Fin n) (Fin n) K)ˣ) (a : ℕ → K),
      (↑G : Matrix (Fin n) (Fin n) K) = toeplitzLower a n →
      Commute (↑G : Matrix (Fin n) (Fin n) K) (matrixDerivative d (toeplitzLower h n)) := by
    intro G a hG
    rw [hG, matrixDerivative_toeplitzLower]
    exact toeplitzLower_commute _ _ _
  refine normalized_pair_direction_eq_of_fixed_product_quotient d G₁ G₂ G₁' G₂' U P₁ P₂ P₁' P₂'
    (toeplitzLower h n) e hprod hUd he hP₁ hP₂ hP₁' hP₂' hR₁ hR₂ hR₁' hR₂'
    (hHc G₁ a₁ hG₁) (hHc G₂ a₂ hG₂) (hHc G₁' a₁' hG₁') (hHc G₂' a₂' hG₂') ?_ ?_ ?_
  · rw [hG₂]; exact commute_connection_of_toeplitz d G₁ a₁ a₂ hG₁
  · rw [hG₂']; exact commute_connection_of_toeplitz d G₁' a₁' a₂' hG₁'
  · rw [hU]; exact commute_connection_of_toeplitz d (G₁' * G₂') _ u hG12'

end Toeplitz

end SkewRestorationBash
