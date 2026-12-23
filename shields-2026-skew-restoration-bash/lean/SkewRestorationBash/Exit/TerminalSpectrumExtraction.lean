/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TerminalSpectrum
import SkewRestorationBash.Exit.SingleTriangularIndependence

/-!
# Divisibility in the triangular input coordinates gives a rank-one difference

The effective local input of `a12terminal:spectrum` is `V_i = ξ_i + Σ_{j<i} γ_{ij} ξ_j + c_i`, a
unit triangular affine image of the independent raws `ξ_j = h_{q+j}`.  By
`triangular_surjective` and `triangular_algebraicIndependent` the substitution `ξ ↦ V` is an
automorphism of the polynomial ring, so a divisibility of linear forms in `V` pulls back to one in
the `ξ`, where `linearForm_divisible_rank_one` applies.
-/

namespace SkewRestorationBash

open MvPolynomial

/-- **Rank one from divisibility in triangular coordinates.**  If each linear form `Σ_j M_{kj} V_j`
in the triangular family `V_n = θ_n ξ_n + q_n` is divisible, in the polynomial ring, by the form
`Σ_j r_j V_j` with `r ≠ 0`, then `M_{kj} = a_k r_j`. -/
theorem rank_one_of_triangular_divisible {K ι κ : Type*} [Field K] [LinearOrder ι] [Fintype ι]
    (θ : ι → K) (hθ : ∀ n, θ n ≠ 0) (q : ι → MvPolynomial ι K)
    (hq : ∀ n, ∀ m ∈ (q n).vars, n < m) (M : κ → ι → K) (r : ι → K) (hr : r ≠ 0)
    (hdiv : ∀ k, ∃ p : MvPolynomial ι K,
      ∑ j, C (M k j) * (C (θ j) * X j + q j) =
        p * ∑ j, C (r j) * (C (θ j) * X j + q j)) :
    ∃ a : κ → K, ∀ k j, M k j = a k * r j := by
  classical
  let V : ι → MvPolynomial ι K := fun n => C (θ n) * X n + q n
  let φ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := aeval V
  have hsurj : Function.Surjective φ := Triangular.triangular_surjective θ hθ q hq
  have hinj : Function.Injective φ := by
    have := (algebraicIndependent_iff_injective_aeval).mp (Triangular.triangular_algebraicIndependent θ hθ q hq)
    exact this
  have hφC : ∀ a : K, φ (C a) = C a := fun a => by simp [φ]
  have hφX : ∀ j, φ (X j) = V j := fun j => by simp [φ]
  choose p hp using hdiv
  choose p' hp' using fun k => hsurj (p k)
  refine linearForm_divisible_rank_one M r hr p' fun k => ?_
  apply hinj
  have hL : φ (∑ j, C (M k j) * (X j : MvPolynomial ι K)) = ∑ j, C (M k j) * V j := by
    simp only [map_sum, map_mul, hφC, hφX]
  have hR : φ (p' k * ∑ j, C (r j) * (X j : MvPolynomial ι K)) =
      p k * ∑ j, C (r j) * V j := by
    simp only [map_mul, map_sum, hφC, hφX, hp']
  rw [hL, hR]
  exact hp k

/-- The modular observation of `a12terminal:modular`, in the form the paper reads from it:
"Consequently \eqref{a12terminal:modular} says that each of these linear forms in the independent
coordinates of \(V\) is divisible by the nonzero linear form \(rV\)."  The forms are the rows of
the local coframe difference `(P_L - P_T) V`, with `V` the triangular input family. -/
def TerminalModularDivisible {K ι : Type*} [Field K] [Fintype ι] (θ : ι → K)
    (q : ι → MvPolynomial ι K) (M : ι → ι → K) (r : ι → K) : Prop :=
  ∀ k, ∃ p : MvPolynomial ι K,
    ∑ j, C (M k j) * (C (θ j) * X j + q j) = p * ∑ j, C (r j) * (C (θ j) * X j + q j)

/-- **`a12terminal:rank-one`.**  The modular observation gives `P_L = P_T + a r`: if the rows of
the difference matrix `L - T` are divisible by `rV` in the independent triangular coordinates
`V`, the difference is a column times the row `r`. -/
theorem terminal_matrix_rank_one {K ι : Type*} [Field K] [LinearOrder ι] [Fintype ι]
    (θ : ι → K) (hθ : ∀ n, θ n ≠ 0) (q : ι → MvPolynomial ι K)
    (hq : ∀ n, ∀ m ∈ (q n).vars, n < m) (T L : ι → ι → K) (r : ι → K) (hr : r ≠ 0)
    (hmod : TerminalModularDivisible θ q (fun x y => L x y - T x y) r) :
    ∃ a : ι → K, ∀ x y, L x y = T x y + a x * r y := by
  obtain ⟨a, ha⟩ := rank_one_of_triangular_divisible θ hθ q hq (fun x y => L x y - T x y) r hr hmod
  exact ⟨a, fun x y => by have := ha x y; linear_combination this⟩

end SkewRestorationBash
