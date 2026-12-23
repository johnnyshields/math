/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2HeadTwoSided.lean (dependency closure of the cell admission)
import SkewRestorationClock.Compensation.Comp2SumProfiles
import SkewRestorationClock.Compensation.Comp2Chart

/-!
# The head block as a two-sided matrix times the raw matrix

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "The paired sum of the two-sided matrices on the free pair agrees with
the corresponding native sum off \((0,w)\)."

The principal projection at a cut window is `M_{1/U} L_win M_{H U}`.  Since `M_{H U} = M_U M_H`,
this is the two-sided matrix `M_{1/U} L_win M_U` of the window inverse times the raw matrix `M_H`
(`projHead_eq_twoSided_mul`), the same fixed invertible matrix in both readings.  Hence equality of
the paired sums of the projections of two boards (`Comp2SumProfiles.hsum_of_profiles'`) is
equality of the paired sums of their two-sided matrices (`twoSided_sum_eq_of_proj_sum_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators PowerSeries

/-- **The two-sided matrix of a window inverse** under the gauge `U`: `M_{1/U} L M_U`. -/
noncomputable def twoSided (w : ℕ) (U : LambdaField⟦X⟧)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
  mulMat w U⁻¹ * L * mulMat w U

/-- **The projection block is the two-sided matrix times the raw matrix.** -/
theorem projHead_eq_twoSided_mul {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C) {a w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) :
    blk (projOp m L jtSeries) a a (w + 1) =
      twoSided w (unitU m L jtSeries) (HeadBoard.ofWindow he hweak hL hw hc1 hc2).L *
        mulMat w jtSeries := by
  rw [projOp_head he hweak hL h0 hw hc1 hc2]
  unfold twoSided valueV
  rw [mul_comm jtSeries (unitU m L jtSeries), mulMat_mul, Matrix.mul_assoc _ _ (mulMat w _),
    Matrix.mul_assoc]

/-- **Cancelling the raw matrix.**  If the sums of two pairs of projection blocks agree, so do the
sums of the two-sided matrices. -/
theorem twoSided_sum_eq_of_proj_sum_eq {w : ℕ}
    {T₁ T₂ T₃ T₄ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (h : T₁ * mulMat w jtSeries + T₂ * mulMat w jtSeries =
      T₃ * mulMat w jtSeries + T₄ * mulMat w jtSeries) :
    T₁ + T₂ = T₃ + T₄ := by
  have hc : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  rw [← Matrix.add_mul, ← Matrix.add_mul] at h
  have := congrArg (fun A => A * mulMat w jtSeries⁻¹) h
  simpa only [Matrix.mul_assoc, mulMat_mul_inv hc, Matrix.mul_one] using this

end SkewRestorationClock.Compensation
