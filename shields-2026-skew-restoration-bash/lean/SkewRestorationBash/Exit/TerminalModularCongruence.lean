/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TerminalSpectrumExtraction

/-!
# From the modular observation to divisibility (`a12terminal:spectrum`)

The congruence \(G_L\equiv R_Y\pmod{f,z^{q+w+1}}\) lives in a ring `A` of raws.  Pushing it forward
along the ring map `ψ : A → K[ξ]` that sends the selected raws `h_{q+j}` to the coordinates `ξ_j`
and every other raw to a scalar of `K` gives divisibility by `ψ f` in `K[ξ]`.  The anchor
coframe is the solved input `P_T V` up to a multiple of `f`, and `f` is a nonzero scalar times the
terminal residual `V_w + e_w^t H P_T V = r V`, so the difference rows are divisible by `rV`.
-/

namespace SkewRestorationBash

open MvPolynomial

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The terminal residual `V_w + (H P V)_w` is the linear form `r V` with
`r = e_w^t + e_w^t H P`. -/
theorem terminal_residual_eq_row (g : ι → MvPolynomial ι K) (H P : Matrix ι ι K) (w : ι) :
    g w + ∑ x, C (H w x) * ∑ j, C (P x j) * g j =
      ∑ j, C ((if w = j then 1 else 0) + ∑ x, H w x * P x j) * g j := by
  simp only [map_add, map_sum, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  · simp [apply_ite C]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring

/-- **The modular observation gives divisibility.**  Coefficients of `G_L - R_Y` below the modulus
lie in `(f)`; the `L`-side local coframe is `P_L V`, the anchor side is `P_T V` up to a multiple of
`ψ f`; and `ψ f` is a scalar times the terminal residual. -/
theorem terminal_modular_divisible_of_congruence {A : Type*} [CommRing A]
    (ψ : A →+* MvPolynomial ι K) (GLoc RAnc : PowerSeries A) (f : A) (N : ℕ) (pos : ι → ℕ)
    (hpos : ∀ x, pos x < N) (θ : ι → K) (q : ι → MvPolynomial ι K)
    (PL PT H : Matrix ι ι K) (w : ι) (c : K)
    (hcong : ∀ n < N, PowerSeries.coeff n GLoc - PowerSeries.coeff n RAnc ∈ Ideal.span {f})
    (hGL : ∀ x, ψ (PowerSeries.coeff (pos x) GLoc) = ∑ j, C (PL x j) * (C (θ j) * X j + q j))
    (hRY : ∀ x, ∃ e, ψ (PowerSeries.coeff (pos x) RAnc) =
      ∑ j, C (PT x j) * (C (θ j) * X j + q j) + ψ f * e)
    (hf : ψ f = C c * ((C (θ w) * X w + q w) +
      ∑ x, C (H w x) * ∑ j, C (PT x j) * (C (θ j) * X j + q j))) :
    TerminalModularDivisible θ q (fun x y => PL x y - PT x y)
      (fun j => (if w = j then 1 else 0) + ∑ x, H w x * PT x j) := by
  intro k
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp (hcong (pos k) (hpos k))
  obtain ⟨e, he⟩ := hRY k
  have hres := terminal_residual_eq_row (fun j => C (θ j) * X j + q j) H PT w
  rw [hres] at hf
  refine ⟨C c * (ψ p + e), ?_⟩
  have h1 : ψ (PowerSeries.coeff (pos k) GLoc) - ψ (PowerSeries.coeff (pos k) RAnc) = ψ f * ψ p := by
    rw [← map_sub, ← hp, map_mul, mul_comm]
  rw [hGL, he] at h1
  have h2 : ∑ j, C (PL k j - PT k j) * (C (θ j) * X j + q j) =
      ∑ j, C (PL k j) * (C (θ j) * X j + q j) - ∑ j, C (PT k j) * (C (θ j) * X j + q j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sub]; ring
  show ∑ j, C (PL k j - PT k j) * (C (θ j) * X j + q j) = _ * ∑ j, C ((if w = j then (1:K) else 0) + ∑ x, H w x * PT x j) * (C (θ j) * X j + q j)
  rw [h2]
  rw [hf] at h1
  linear_combination h1

/-- **`a12terminal:rank-one` from the congruence.**  With the triangular input family and the
terminal row `r`, the difference of the two embedded inverses is a column times `r`. -/
theorem terminal_rank_one_of_congruence [LinearOrder ι] {A : Type*} [CommRing A]
    (ψ : A →+* MvPolynomial ι K) (GLoc RAnc : PowerSeries A) (f : A) (N : ℕ) (pos : ι → ℕ)
    (hpos : ∀ x, pos x < N) (θ : ι → K) (hθ : ∀ n, θ n ≠ 0) (q : ι → MvPolynomial ι K)
    (hq : ∀ n, ∀ m ∈ (q n).vars, n < m) (PL PT H : Matrix ι ι K) (w : ι) (c : K)
    (hcong : ∀ n < N, PowerSeries.coeff n GLoc - PowerSeries.coeff n RAnc ∈ Ideal.span {f})
    (hGL : ∀ x, ψ (PowerSeries.coeff (pos x) GLoc) = ∑ j, C (PL x j) * (C (θ j) * X j + q j))
    (hRY : ∀ x, ∃ e, ψ (PowerSeries.coeff (pos x) RAnc) =
      ∑ j, C (PT x j) * (C (θ j) * X j + q j) + ψ f * e)
    (hf : ψ f = C c * ((C (θ w) * X w + q w) +
      ∑ x, C (H w x) * ∑ j, C (PT x j) * (C (θ j) * X j + q j)))
    (hrw : (if w = w then (1 : K) else 0) + ∑ x, H w x * PT x w ≠ 0) :
    ∃ a : ι → K, ∀ x y, PL x y = PT x y +
      a x * ((if w = y then 1 else 0) + ∑ x', H w x' * PT x' y) := by
  have hmod := terminal_modular_divisible_of_congruence ψ GLoc RAnc f N pos hpos θ q PL PT H w c
    hcong hGL hRY hf
  refine terminal_matrix_rank_one θ hθ q hq PT PL _ ?_ hmod
  intro h
  exact hrw (congrFun h w)

end SkewRestorationBash
