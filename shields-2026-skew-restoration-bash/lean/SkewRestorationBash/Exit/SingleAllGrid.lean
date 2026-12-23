/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFiltered
import SkewRestorationBash.Exit.SingleRawAffine

/-!
# The weighted-degree separation of the all-grid argument

Let `Γ_i = θ_i H_i + Q_i(H_{<i})` with the grid weights `gridWeight`.  A polynomial `L` in the
physical raws `H` of grid weight at most `j - 1`, equal to the value at `Γ` of a polynomial `P`
homogeneous of grid weight `j`, forces `P = 0` and `L = 0`.  This is the separation step in
the proof of the all-grid theorem; the response sum plays the role of `L` and the target
`P_j(Γ_1, …, Γ_j)` the role of `P`.
-/

namespace SkewRestorationBash

namespace Filtered

open MvPolynomial

/-- The separation of weight spaces over the kernel coordinates. -/
theorem all_grid_separation {K : Type*} [Field K] {J : ℕ} (θ : Fin J → K) (hθ : ∀ i, θ i ≠ 0)
    (Q : Fin J → MvPolynomial (Fin J) K) (hQv : ∀ i : Fin J, ∀ m ∈ (Q i).vars, m < i)
    (hQw : ∀ i : Fin J, WDeg.LE gridWeight ((i : ℕ) + 1) (Q i))
    {j : ℕ} (hj : 1 ≤ j) (L : MvPolynomial (Fin J) K)
    (hL : WDeg.LE gridWeight (j - 1) L)
    (Pj : MvPolynomial (Fin J) K) (hPj : IsWeightedHomogeneous gridWeight Pj j)
    (heq : L = aeval (fun m => (C (θ m) * X m + Q m : MvPolynomial (Fin J) K)) Pj) :
    Pj = 0 ∧ L = 0 := by
  obtain ⟨P, hPw, hPe⟩ := filtered_inverse θ hθ Q hQv hQw
  have hind := filtered_algebraicIndependent θ hθ Q hQv
  rw [algebraicIndependent_iff_injective_aeval] at hind
  set Γ : Fin J → MvPolynomial (Fin J) K := fun m => C (θ m) * X m + Q m with hΓ
  -- rewrite `L` as a polynomial in the kernel coordinates
  have hLΓ : aeval Γ (bind₁ P L) = L := by
    rw [aeval_bind₁]
    conv_rhs => rw [← aeval_X_left_apply L]
    have hfun : (fun i => aeval Γ (P i)) = X := funext hPe
    rw [hfun]
  have hbind : WDeg.LE gridWeight (j - 1) (bind₁ P L) := WDeg.bind₁ hL P hPw
  have hPjeq : bind₁ P L = Pj := by
    apply hind
    rw [hLΓ]
    exact heq
  have hPj0 : Pj = 0 := by
    apply PeriodBand.weight_separation gridWeight hPj
    intro d hd
    rw [← hPjeq] at hd
    have := hbind d hd
    omega
  refine ⟨hPj0, ?_⟩
  rw [heq, hPj0, map_zero]

/-- The all-grid theorem as a composition.  Inputs, each a hypothesis here:
the filtered coordinates `(θ, Q)` (from the repeated-row determinants of the kernel section,
with `θ ≠ 0` from the block determinants); the response difference `L` as a polynomial in the raws
of grid weight at most `j - 1` (from the head-deficit weight count); the target `Pj`, homogeneous
of weight `j` (from the integral recurrence of the native words); the equality of the two (the
paired whole equation); and `hzero`, the zero-target inverse: when the response sum equals the
native sum, both current labels are native. -/
theorem all_grid_native {K : Type*} [Field K] {J : ℕ} (θ : Fin J → K) (hθ : ∀ i, θ i ≠ 0)
    (Q : Fin J → MvPolynomial (Fin J) K) (hQv : ∀ i : Fin J, ∀ m ∈ (Q i).vars, m < i)
    (hQw : ∀ i : Fin J, WDeg.LE gridWeight ((i : ℕ) + 1) (Q i))
    {j : ℕ} (hj : 1 ≤ j) (L : MvPolynomial (Fin J) K)
    (hL : WDeg.LE gridWeight (j - 1) L)
    (Pj : MvPolynomial (Fin J) K) (hPj : IsWeightedHomogeneous gridWeight Pj j)
    (heq : L = aeval (fun m => (C (θ m) * X m + Q m : MvPolynomial (Fin J) K)) Pj)
    {Native : Prop} (hzero : L = 0 → Native) : Native :=
  hzero (all_grid_separation θ hθ Q hQv hQw hj L hL Pj hPj heq).2

end Filtered

end SkewRestorationBash
