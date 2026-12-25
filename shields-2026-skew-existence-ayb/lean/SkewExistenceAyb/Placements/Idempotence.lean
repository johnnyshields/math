/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Polarization

/-!
# Compensated idempotence

`subsec:full-read`, `H = 0`: with `W_1 = H_W T_H`, the individual kernels satisfy
`C M C = -C`, and the difference `Y` of two coequal words
`-C M Y - Y M C = Y + Y M Y`.
-/

namespace SkewExistenceAyb.Coequal

open SkewExistenceAyb SkewGluing Matrix

variable {F G : Diagram} {N : ℕ}

/-- The compensator `H_W T_H`. -/
noncomputable def compensator (h : Coequal F G N) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
  hankelW N (wS h.left) * toep N hS

/-- `C M C = -C` for a kernel with the weights of `F`. -/
theorem cM_idempotent {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) :
    cM hA hN * (hankelW N (wS hA) * toep N hS) * cM hA hN = -cM hA hN := by
  have hw : PowerSeries.constantCoeff (wS hA) ≠ 0 := constantCoeff_wS _
  have hC : cM hA hN * hankelW N (wS hA) = qM hA hN := by
    rw [cM, Matrix.mul_assoc, hankelInv_mul hw, Matrix.mul_one]
  have key : cM hA hN * (hankelW N (wS hA) * toep N hS) * cM hA hN * hankelW N (wS hA)
      = -cM hA hN * hankelW N (wS hA) := by
    rw [Matrix.neg_mul, ← Matrix.mul_assoc (cM hA hN), Matrix.mul_assoc _ (cM hA hN), hC,
      qM_toep_qM]
  have := congrArg (· * hankelInv N (wS hA)) key
  simpa only [Matrix.mul_assoc, hankelW_mul_inv hw, Matrix.mul_one] using this

/-- **Compensated idempotence of the difference**: `-C M Y - Y M C = Y + Y M Y`. -/
theorem xM_idempotence (h : Coequal F G N) :
    -(cM h.left h.span_left * h.compensator * h.xM)
        - h.xM * h.compensator * cM h.left h.span_left
      = h.xM + h.xM * h.compensator * h.xM := by
  have hG : cM h.right h.span_right = cM h.left h.span_left + h.xM := by
    rw [xM]
    abel
  have e : hankelW N (wS h.right) = hankelW N (wS h.left) := by
    unfold hankelW
    rw [← toep_wS_eq h.left h.right h.schur h.span_left]
  have r := cM_idempotent h.right h.span_right
  have l := cM_idempotent h.left h.span_left
  rw [e, hG] at r
  change _ * h.compensator * _ = _ at r
  change _ * h.compensator * _ = _ at l
  simp only [Matrix.add_mul, Matrix.mul_add, l] at r
  rw [← sub_eq_zero] at r ⊢
  rw [← neg_eq_zero] at r
  rw [← r]
  abel

end SkewExistenceAyb.Coequal
