/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/ProperSquare.lean (cited tensor)
import Mathlib.Tactic.NoncommRing
import SkewRestorationClock.Operators.ChiDet
import SkewRestorationClock.Ribbon.Letters

/-!
# Proper square projection and its variation

Formalizes the operator identities in `shields-2026-skew-restoration-tensor.tex`, «The proper
square» (`subsec:proper`, `eq:motion`). A padded inverse and the two multiplication gauges give the
idempotence and variation of the projection. The profile construction supplies the selected
inverse, and the derivations of the individual letters supply the positive shift directions.
-/

namespace SkewRestorationTensor

variable {R : Type*} [Ring R]

/-- The equation of a padded inverse gives idempotence after changing gauges. -/
theorem gauged_projection_idempotent {A L B : R} (h : L * (B * A) * L = L) :
    (A * L * B) * (A * L * B) = A * L * B := by
  calc
    _ = A * (L * (B * A) * L) * B := by noncomm_ring
    _ = _ := by rw [h]

/-- Use the three differentiated factors of the gauged padded inverse. Here `T` multiplies by
the input of the derivation and `S` by its projected value. The middle factor is the derivative
of the selected inverse with padding; the other two terms vary the unit gauges. -/
theorem gauged_projection_motion (A L B T S : R) (hTA : Commute T A) :
    (S * A) * L * B + A * (-(L * (B * A * T) * L)) * B + A * L * (B * (T - S)) =
      S * (A * L * B) - (A * L * B) * S + (A * L * B) * T * (1 - A * L * B) := by
  have hmiddle : A * (L * (B * A * T) * L) * B = (A * L * B) * T * (A * L * B) := by
    calc
      _ = (A * L * B) * (A * T) * (L * B) := by noncomm_ring
      _ = (A * L * B) * (T * A) * (L * B) := by rw [hTA.eq]
      _ = _ := by noncomm_ring
  rw [mul_neg, neg_mul, hmiddle]
  noncomm_ring

section Profile

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries
open scoped Matrix

/-- The actual Jacobi--Trudi proper square gives an idempotent projection (`eq:motion`). -/
theorem proper_projection_idempotent {n : ℕ} (P : Profile n) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    Q * Q = Q :=
  projOp_idem (Prof.isPaddedInverse_properPaddedInverse P) (Prof.properPadded_zero_notMem P)

/-- Positive Hall shifts of the actual complete-letter series give both the input log derivative
and the compensated projection motion on the same selected inverse (`eq:motion`). -/
theorem proper_hall_shift {n : ℕ} (P : Profile n) {j : ℕ} (hj : 0 < j) :
    let m := Prof.span P
    let L := Prof.properPaddedInverse P
    let H := jtSeries
    let f := (PowerSeries.X : PowerSeries LambdaField) ^ j
    let D := extendDer (variationDer j m)
    let Q := projOp m L H
    let A := mulMat m (projSeries m L H f)
    coeffVec m ((unitU m L H)⁻¹ * serD D (unitU m L H)) =
        -(Q *ᵥ coeffVec m f) ∧
      matD D Q = A * Q - Q * A + Q * mulMat m f * (1 - Q) := by
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hlast := Prof.properPadded_last_notMem P
  have hz := Prof.properPadded_zero_notMem P
  have hf := isVariation_variationDer j (Prof.span P) hj
  exact ⟨partial_log_unit _ hL hlast hf, partial_proj _ hL hlast hz hf⟩

/-- The actual log-input derivation on the active proper degrees. The omitted constant
direction is not a variation of the independent positive letters. -/
noncomputable def properDirection (m : ℕ) (f : LambdaField⟦X⟧) : DerOn LambdaField :=
  ∑ j ∈ Finset.range m, coeff (j + 1) f • extendDer (variationDer (j + 1) m)

/-- The derivation realizes an arbitrary positive-order log input on the selected degrees. -/
theorem properDirection_isVariation (m : ℕ) {f : LambdaField⟦X⟧} (hf : coeff 0 f = 0) :
    IsVariation (properDirection m f) m jtSeries f := by
  intro n hn
  let T (j : ℕ) := coeff (j + 1) f • extendDer (variationDer (j + 1) m)
  let ev : DerOn LambdaField →+ LambdaField :=
    { toFun := fun D => D (coeff n jtSeries)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsum := map_sum ev T (Finset.range m)
  change properDirection m f (coeff n jtSeries) =
    ∑ j ∈ Finset.range m, (T j) (coeff n jtSeries) at hsum
  simp only [T, Derivation.smul_apply, smul_eq_mul] at hsum
  rw [coeff_serD, hsum]
  have eval (j : ℕ) :
      extendDer (variationDer (j + 1) m) (coeff n jtSeries) =
        if j + 1 ≤ n then coeff (n - (j + 1)) jtSeries else 0 := by
    have h := isVariation_variationDer (j + 1) m (Nat.succ_pos j) n hn
    rwa [coeff_serD, coeff_mul_X_pow'] at h
  simp only [eval]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hn.le) (fun j _ hj => by
    have hlt : n ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
    rw [ite_eq_right (by omega), mul_zero])]
  rw [mul_comm jtSeries f, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
  simp only [hf, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (coeff (j + 1) f * ·) (ite_eq_left (Finset.mem_range.mp hj : j + 1 ≤ n))

/-- The input log derivative and projection motion for every positive-order direction on
the actual proper Jacobi--Trudi board (`eq:motion`). -/
theorem proper_motion_of_positive_direction {n : ℕ} (P : Profile n)
    (f : LambdaField⟦X⟧) (hf : coeff 0 f = 0) :
    let m := Prof.span P
    let L := Prof.properPaddedInverse P
    let H := jtSeries
    let D := properDirection m f
    let Q := projOp m L H
    let A := mulMat m (projSeries m L H f)
    coeffVec m ((unitU m L H)⁻¹ * serD D (unitU m L H)) =
        -(Q *ᵥ coeffVec m f) ∧
      matD D Q = A * Q - Q * A + Q * mulMat m f * (1 - Q) :=
  ⟨partial_log_unit _ (Prof.isPaddedInverse_properPaddedInverse P) (Prof.properPadded_last_notMem P)
      (properDirection_isVariation _ hf),
    partial_proj _ (Prof.isPaddedInverse_properPaddedInverse P) (Prof.properPadded_last_notMem P)
      (Prof.properPadded_zero_notMem P) (properDirection_isVariation _ hf)⟩

end Profile

end SkewRestorationTensor
