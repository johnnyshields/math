/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LevelSkewAdjoint.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.HorizonAssembly
import SkewRestorationClock.Domino.AdjointStrip

/-!
# The adjoint of a difference of strip projections

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`lem:lift-horizon`): "A single inverse transform loses at most `p - 1` orders, so the two-sided
skew law holds through degree `p` in the split basis.  Inverting gives `eq:level-skew`."

For a difference `Z = (A - B) M_{1/W}` of projections whose adjoints for the pairing `[z^w] W x y`
are `A'` and `B'` (for the weights `W` and `W₃`), the adjoint of `Z` is
`D = A' M_{1/W} - M_{W₃/W} B' M_{1/W₃}` (`dag_red_eq`), and the entry identity
`t^{carry σ a} D_{ab} = t^{carry σ b} Z_{σ b, σ a}` holds over `K⟦t⟧` (`dag_red_entry`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p w : ℕ}

/-- The monomial Gram units `t^{carry w i}` over the Laurent series. -/
noncomputable def gramU (p w : ℕ) : Fin p → (LaurentSeries LambdaField)ˣ := fun i =>
  Units.mk0 ((HahnSeries.ofPowerSeries ℤ LambdaField) X ^ carry w i)
    (pow_ne_zero _ laurent_X_ne_zero)

theorem dag_sub' {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (u : n → Rˣ) (A B : Matrix n n R) :
    dag σ u (A - B) = dag σ u A - dag σ u B := by
  ext a b
  simp only [dag_apply, Matrix.sub_apply, mul_sub]

theorem conj_inv_eq {R : Type*} [Ring R] {n : Type*} [Fintype n] [DecidableEq n]
    (U V X Y : Matrix n n R) (hUV : U * V = 1) (h : V * X * U = Y) (hVU : V * U = 1) :
    X = U * Y * V := by
  rw [← h]
  calc X = (U * V) * X * (U * V) := by rw [hUV]; simp
    _ = U * (V * X * U) * V := by simp only [Matrix.mul_assoc]

theorem map_phase_mul_inv (hw : w < p) {g : LambdaField⟦X⟧} (hg : constantCoeff g ≠ 0) :
    (phaseMat p g).map (HahnSeries.ofPowerSeries ℤ LambdaField) *
      (phaseMat p g⁻¹).map (HahnSeries.ofPowerSeries ℤ LambdaField) = 1 := by
  rw [← Matrix.map_mul, ← phaseMat_mul, PowerSeries.mul_inv_cancel _ hg, phaseMat_one]
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem map_phase_inv_mul (hw : w < p) {g : LambdaField⟦X⟧} (hg : constantCoeff g ≠ 0) :
    (phaseMat p g⁻¹).map (HahnSeries.ofPowerSeries ℤ LambdaField) *
      (phaseMat p g).map (HahnSeries.ofPowerSeries ℤ LambdaField) = 1 := by
  rw [← Matrix.map_mul, phaseMat_inv_mul hg]
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- **The adjoint of a difference of projections.** -/
theorem dag_red_eq (hw : w < p) {A A' B B' : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {W W₃ : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (hW₃ : constantCoeff W₃ ≠ 0)
    (hA : (phaseMat p W⁻¹).map (HahnSeries.ofPowerSeries ℤ LambdaField) *
      dag (reflect p w hw) (gramU p w) (A.map (HahnSeries.ofPowerSeries ℤ LambdaField)) *
        (phaseMat p W).map (HahnSeries.ofPowerSeries ℤ LambdaField) =
          A'.map (HahnSeries.ofPowerSeries ℤ LambdaField))
    (hB : (phaseMat p W₃⁻¹).map (HahnSeries.ofPowerSeries ℤ LambdaField) *
      dag (reflect p w hw) (gramU p w) (B.map (HahnSeries.ofPowerSeries ℤ LambdaField)) *
        (phaseMat p W₃).map (HahnSeries.ofPowerSeries ℤ LambdaField) =
          B'.map (HahnSeries.ofPowerSeries ℤ LambdaField)) :
    dag (reflect p w hw) (gramU p w)
        (((A - B) * phaseMat p W⁻¹).map (HahnSeries.ofPowerSeries ℤ LambdaField)) =
      (A' * phaseMat p W⁻¹ - phaseMat p (W₃ * W⁻¹) * B' * phaseMat p W₃⁻¹).map
        (HahnSeries.ofPowerSeries ℤ LambdaField) := by
  set ι := HahnSeries.ofPowerSeries ℤ LambdaField with hι
  have hdA := conj_inv_eq _ _ _ _ (map_phase_mul_inv hw hW) hA (map_phase_inv_mul hw hW)
  have hdB := conj_inv_eq _ _ _ _ (map_phase_mul_inv hw hW₃) hB (map_phase_inv_mul hw hW₃)
  have hself : ∀ g : LambdaField⟦X⟧, dag (reflect p w hw) (gramU p w)
      ((phaseMat p g).map ι) = (phaseMat p g).map ι :=
    fun g => dag_phaseMat ι laurent_X_ne_zero hw g
  have hmapZ : ((A - B) * phaseMat p W⁻¹).map ι =
      (A.map ι - B.map ι) * (phaseMat p W⁻¹).map ι := by
    rw [Matrix.map_mul]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
  rw [hmapZ, dag_mul, hself, dag_sub', hdA, hdB]
  have e1 : (phaseMat p W⁻¹).map ι *
      ((phaseMat p W).map ι * A'.map ι * (phaseMat p W⁻¹).map ι -
        (phaseMat p W₃).map ι * B'.map ι * (phaseMat p W₃⁻¹).map ι) =
      (A'.map ι * (phaseMat p W⁻¹).map ι) -
        ((phaseMat p W⁻¹).map ι * (phaseMat p W₃).map ι) * B'.map ι *
          (phaseMat p W₃⁻¹).map ι := by
    rw [Matrix.mul_sub]
    congr 1
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, map_phase_inv_mul hw hW, Matrix.one_mul]
    · simp only [Matrix.mul_assoc]
  rw [e1]
  have e2 : (phaseMat p W⁻¹).map ι * (phaseMat p W₃).map ι =
      (phaseMat p (W₃ * W⁻¹)).map ι := by
    rw [← Matrix.map_mul, ← phaseMat_mul, mul_comm]
  rw [e2]
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul]

/-- **The entry identity of the adjoint** over `K⟦t⟧`: with `Z = (A - B) M_{1/W}` and
`D = A' M_{1/W} - M_{W₃/W} B' M_{1/W₃}`, `t^{carry σ a} D_{ab} = t^{carry σ b} Z_{σ b, σ a}`. -/
theorem dag_red_entry (hw : w < p) {A A' B B' : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {W W₃ : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (hW₃ : constantCoeff W₃ ≠ 0)
    (hA : (phaseMat p W⁻¹).map (HahnSeries.ofPowerSeries ℤ LambdaField) *
      dag (reflect p w hw) (gramU p w) (A.map (HahnSeries.ofPowerSeries ℤ LambdaField)) *
        (phaseMat p W).map (HahnSeries.ofPowerSeries ℤ LambdaField) =
          A'.map (HahnSeries.ofPowerSeries ℤ LambdaField))
    (hB : (phaseMat p W₃⁻¹).map (HahnSeries.ofPowerSeries ℤ LambdaField) *
      dag (reflect p w hw) (gramU p w) (B.map (HahnSeries.ofPowerSeries ℤ LambdaField)) *
        (phaseMat p W₃).map (HahnSeries.ofPowerSeries ℤ LambdaField) =
          B'.map (HahnSeries.ofPowerSeries ℤ LambdaField)) (a b : Fin p) :
    X ^ carry w ((reflect p w hw a : Fin p) : ℕ) *
        (A' * phaseMat p W⁻¹ - phaseMat p (W₃ * W⁻¹) * B' * phaseMat p W₃⁻¹) a b =
      X ^ carry w ((reflect p w hw b : Fin p) : ℕ) *
        (((A - B) * phaseMat p W⁻¹) (reflect p w hw b) (reflect p w hw a)) := by
  have key := congrFun (congrFun (dag_red_eq hw hW hW₃ hA hB) a) b
  rw [dag_apply] at key
  have e1 : (reflect p w hw).symm b = reflect p w hw b := rfl
  have e2 : (reflect p w hw).symm a = reflect p w hw a := rfl
  rw [e1, e2] at key
  simp only [Matrix.map_apply, gramU, Units.val_mk0, Units.val_inv_eq_inv_val] at key
  have h1 : (HahnSeries.ofPowerSeries ℤ LambdaField) X ^ carry w ((reflect p w hw a : Fin p) : ℕ)
      ≠ 0 := pow_ne_zero _ laurent_X_ne_zero
  refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := LambdaField) ?_
  simp only [map_mul, map_pow]
  field_simp at key
  linear_combination (-1 : LaurentSeries LambdaField) * key

end SkewRestorationClock.Domino
