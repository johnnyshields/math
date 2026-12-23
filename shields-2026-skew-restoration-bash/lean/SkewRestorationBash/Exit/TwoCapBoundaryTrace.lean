/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LinkWeightedEntrance

/-!
# The boundary trace of the two-cap energy (`rs:two-cap-energy`)

With `A = e₀ r`, `C = b ρ` and the exact cap relation `r = -ρ M_b`, the trace of the tangent
`T = M_t` against the moving first head `M_x` is `tr(T (A - C) M_x) = 2 r T x`.  Lower triangular
Toeplitz matrices commute, which is all the computation uses.
-/

open Matrix

namespace SkewRestorationBash

variable {K : Type*} [Field K] {w : ℕ}

/-- The lower triangular Toeplitz matrix of the vector `f`, on `0, …, w`. -/
noncomputable abbrev capToeplitz (w : ℕ) (f : ℕ → K) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  toeplitzOn (w + 1) f

/-- The first column of `M_f` is `f`. -/
theorem capToeplitz_mulVec_e0 (f : ℕ → K) :
    capToeplitz w f *ᵥ (Pi.single 0 1 : Fin (w + 1) → K) = fun i : Fin (w + 1) => f (i : ℕ) := by
  ext i
  simp [capToeplitz, toeplitzOn, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem trace_mul_vecMulVec (R : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (u v : Fin (w + 1) → K) :
    Matrix.trace (R * Matrix.vecMulVec u v) = v ⬝ᵥ (R *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (v i), Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem trace_cap_form (P Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u v : Fin (w + 1) → K) :
    Matrix.trace (P * Matrix.vecMulVec u v * Q) = v ⬝ᵥ ((Q * P) *ᵥ u) := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, trace_mul_vecMulVec]

/-- **The boundary trace.**  For `r = -ρ M_b`, `tr(M_t (e₀ r - b ρ) M_x) = 2 r M_t x`. -/
theorem two_cap_boundary_trace (t x b : ℕ → K) (ρ r : Fin (w + 1) → K)
    (hr : r = -(ρ ᵥ* capToeplitz w b)) :
    Matrix.trace (capToeplitz w t *
        (Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → K) r -
          Matrix.vecMulVec (fun i : Fin (w + 1) => b (i : ℕ)) ρ) * capToeplitz w x) =
      2 * (r ⬝ᵥ (capToeplitz w t *ᵥ (fun i : Fin (w + 1) => x (i : ℕ)))) := by
  set e0 : Fin (w + 1) → K := Pi.single 0 1 with he0
  set Mt := capToeplitz w t
  set Mx := capToeplitz w x
  set Mb := capToeplitz w b
  have hc : ∀ f g : ℕ → K, capToeplitz w f * capToeplitz w g = capToeplitz w g * capToeplitz w f :=
    fun f g => toeplitzOn_comm f g
  have vb : (fun i : Fin (w + 1) => b (i : ℕ)) = Mb *ᵥ e0 := (capToeplitz_mulVec_e0 b).symm
  have vx : (fun i : Fin (w + 1) => x (i : ℕ)) = Mx *ᵥ e0 := (capToeplitz_mulVec_e0 x).symm
  have hxt : Mx * Mt = Mt * Mx := hc x t
  have hbt : Mb * Mt = Mt * Mb := hc b t
  have hbx : Mb * Mx = Mx * Mb := hc b x
  have hrv : ∀ y : Fin (w + 1) → K, r ⬝ᵥ y = -(ρ ⬝ᵥ (Mb *ᵥ y)) := fun y => by
    rw [hr, neg_dotProduct, ← Matrix.dotProduct_mulVec]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, trace_cap_form, trace_cap_form, vb, vx,
    hrv, hrv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  have e1 : Mb * (Mx * Mt) = Mb * Mx * Mt := by rw [Matrix.mul_assoc]
  have e2 : Mx * Mt * Mb = Mb * Mx * Mt := by
    calc Mx * Mt * Mb = Mx * (Mt * Mb) := Matrix.mul_assoc _ _ _
      _ = Mx * (Mb * Mt) := by rw [hbt]
      _ = (Mx * Mb) * Mt := (Matrix.mul_assoc _ _ _).symm
      _ = Mb * Mx * Mt := by rw [hbx]
  have e3 : Mb * Mt * Mx = Mb * Mx * Mt := by
    calc Mb * Mt * Mx = Mb * (Mt * Mx) := Matrix.mul_assoc _ _ _
      _ = Mb * (Mx * Mt) := by rw [hxt]
      _ = Mb * Mx * Mt := (Matrix.mul_assoc _ _ _).symm
  rw [e1, e2, e3]
  ring

end SkewRestorationBash
