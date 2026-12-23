/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsPhysical

/-!
# The actual moving column on a full no-tail marked window

At an internal physical driver the whole's differentiated creation column
is read directly in the complete diagonal window. Both normalizer terms
use this same column. No cap is re-solved on the panel.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Moving

variable {n e d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) CohField

/-- The physical shifted coefficients of the original moving column are
exactly the actual driver-window column; the prefix below `e` is zero at
the genuine square cut. -/
theorem ordinary_no_tail_actual_marked_column (D : NoTailRead n) (h : e + d ≤ n + 1)
    (c : HasPhysicalSquareCutBefore D.diagram e) (q : Fin d) :
    let u := strideWindow h q
    let B := D.Q.submatrix (strideWindow h) (strideWindow h)
    (∀ k < e, columnCoefficients (D.Q *ᵥ Pi.single u 1) k = 0) ∧
      ∀ r : Fin d, columnCoefficients (D.Q *ᵥ Pi.single u 1) (e + r.val) = B r q := by
  intro u B
  have hc := no_tail_normalized_cut D.diagram D.top c
  constructor
  · apply ordinary_stride_driver_prefix D.Q u
    intro i hi
    exact hc i u hi (by change e ≤ e + q.val; omega)
  · intro r
    rw [ordinary_stride_driver_constant D.Q u (by have := (strideWindow h r).isLt; exact this)]
    rfl

/-- A driver beyond the entire marked band has zero scalar connection at
its original start. This uses the actual cut past the mark, not a formal
zero column for an out-of-range raw. -/
theorem ordinary_no_tail_driver_scalar_beyond {w : ℕ} (D : NoTailRead n)
    (c : HasPhysicalSquareCutBefore D.diagram (e + w + 1))
    (u : Fin (n + 1)) (hu : e + w < u.val) :
    columnCoefficients (D.Q *ᵥ Pi.single u 1) e = 0 := by
  have h : e < n + 1 := by have := u.isLt; omega
  rw [ordinary_stride_driver_constant D.Q u h]
  exact no_tail_normalized_cut D.diagram D.top c _ _
    (by change e < e + w + 1; omega) (by omega)

end Moving

section AffineMoving

variable {n e d : ℕ} {L : Type*} [Field L]

/-- Lower Toeplitz matrix formed from one literal column of the exact panel. -/
def noTailColumnMultiplier (A : Matrix (Fin d) (Fin d) L) (q : Fin d) : Matrix (Fin d) (Fin d) L :=
  Matrix.of fun i j => if j.val ≤ i.val then A ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩ q
    else 0

/-- Both connection multipliers in the original edge use the same actual
affine driver column. This formula is before specialization and retains the
entire proper and pole columns, including their constant coefficients. -/
theorem ordinary_no_tail_actual_moving_affine (D : NoTailRead n) (h : e + d ≤ n + 1)
    (c : HasPhysicalSquareCutBefore D.diagram e) (q : Fin d)
    (f : L →+* CohField) (χ : CohField) (P V : Matrix (Fin d) (Fin d) L)
    (hB : D.Q.submatrix (strideWindow h) (strideWindow h) = P.map f - χ⁻¹ • V.map f) :
    let u := strideWindow h q
    Shields.toeplitzLower (fun r => columnCoefficients (D.Q *ᵥ Pi.single u 1) (e + r)) d =
      (noTailColumnMultiplier P q).map f - χ⁻¹ • (noTailColumnMultiplier V q).map f := by
  intro u
  have hc := (ordinary_no_tail_actual_marked_column D h c q).2
  apply Matrix.ext
  intro i j
  by_cases hij : j.val ≤ i.val
  · let r : Fin d := ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
    have hentry := congrArg (fun A : Matrix (Fin d) (Fin d) CohField => A r q) hB
    have hh := (hc r).trans hentry
    simpa only [Shields.toeplitzLower_apply, noTailColumnMultiplier, Matrix.of_apply,
      Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, ite_eq_left hij] using hh
  · simp only [Shields.toeplitzLower_apply, noTailColumnMultiplier, Matrix.of_apply,
      Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, ite_eq_right hij, map_zero,
      smul_zero, sub_zero]

end AffineMoving

end SkewRestorationBash
