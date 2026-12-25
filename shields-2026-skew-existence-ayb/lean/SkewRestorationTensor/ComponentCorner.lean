/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/ComponentCorner.lean (cited tensor)
import SkewRestorationTensor.PairedProper
import SkewRestorationTensor.PositiveComponent

/-!
# Maximal crossings and the paired cut test

The upper-entry part of cut transfer in `sec:ends`. The remaining geometric input is the local
corner of a height-one component, before applying the two unit gauges.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries
open scoped Matrix

/-- The local corner law for the positive components of a proper inverse. -/
def ComponentCornerLaw {n : ℕ} (P : Profile n) : Prop :=
  ∀ a b : Fin (Prof.span P + 1), (0 : ℕ) < a → a < b → (b : ℕ) < Prof.span P →
    heightB P.cells ((a : ℕ) - 1) = 1 → heightB P.cells b = 1 →
    (∀ k, (a : ℕ) ≤ k → k < b → 1 < heightB P.cells k) →
    IsTerminalCorner ((b : ℕ) - a) (Prof.properPaddedInverse P a b)

/-- Inverse gauges preserve an entry at a maximal crossing reach. -/
theorem proper_inverse_eq_projection_at_maximal_crossing {n p : ℕ} (P : Profile n)
    {r c : Fin (Prof.span P + 1)} (hr : (r : ℕ) ≤ p) (hc : p < (c : ℕ))
    (far : ∀ i j : Fin (Prof.span P + 1), (i : ℕ) ≤ p → p < (j : ℕ) →
      (c : ℕ) - r < (j : ℕ) - i →
      projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries i j = 0) :
    Prof.properPaddedInverse P r c =
      projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries r c := by
  let m := Prof.span P
  let L := Prof.properPaddedInverse P
  let H := jtSeries
  let U := unitU m L H
  let V := valueV m L H
  let Q := projOp m L H
  have hu : constantCoeff U = 1 := Prof.unitU_zero P
  have hv : constantCoeff V = 1 := by
    change constantCoeff (H * U) = 1
    rw [map_mul, hu, mul_one]; exact constantCoeff_jtSeries
  have hUprod : mulMat m U * mulMat m U⁻¹ = 1 := mulMat_mul_inv (hu ▸ one_ne_zero)
  have hVprod : mulMat m V * mulMat m V⁻¹ = 1 := mulMat_mul_inv (hv ▸ one_ne_zero)
  have he : mulMat m U * Q * mulMat m V⁻¹ = L := by
    change mulMat m U * (mulMat m U⁻¹ * L * mulMat m V) * mulMat m V⁻¹ = L
    rw [show mulMat m U * (mulMat m U⁻¹ * L * mulMat m V) * mulMat m V⁻¹ =
      (mulMat m U * mulMat m U⁻¹) * L * (mulMat m V * mulMat m V⁻¹) by
        simp only [Matrix.mul_assoc], hUprod, hVprod, one_mul, mul_one]
  change L r c = Q r c
  rw [← he]
  apply extreme_crossing_under_unit_gauges
  · intro i hi
    rw [mulMat_apply, ite_eq_right (by omega)]
  · intro j hj
    rw [mulMat_apply, ite_eq_right (by omega)]
  · simp [mulMat_apply, hu]
  · simp [mulMat_apply, constantCoeff_inv, hv]
  · intro i j hi hj hstrict
    have hi' : (i : ℕ) ≤ r := hi
    have hj' : (c : ℕ) ≤ j := hj
    rcases hstrict with h | h
    · have hiLt : (i : ℕ) < r := h
      exact far i j (by omega) (by omega) (by omega)
    · have hjLt : (c : ℕ) < j := h
      exact far i j (by omega) (by omega) (by omega)

private theorem proper_last_column_zero {n : ℕ} (P : Profile n) (r : Fin (Prof.span P + 1)) :
    projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries r (Fin.last (Prof.span P)) = 0 := by
  have h := projOp_mulVec_last (Prof.isPaddedInverse_properPaddedInverse P)
    (Prof.properPadded_last_notMem P)
  have hb := SkewRestorationClock.Ribbon.coeffVec_X_pow (K := LambdaField)
    (Fin.last (Prof.span P))
  rw [Fin.val_last] at hb
  rw [hb] at h
  have e := congrFun h r
  simpa [Matrix.mulVec_single_one] using e

/-- The component corner law supplies the extremal crossing needed for the paired
noncancellation argument, after transport through the actual gauges. -/
theorem proper_projection_corner_of_component_law {n p : ℕ} {P : Profile n}
    (law : ComponentCornerLaw P) {r c : Fin (Prof.span P + 1)}
    (hr : (r : ℕ) ≤ p) (hc : p < (c : ℕ))
    (hne : projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries r c ≠ 0)
    (far : ∀ i j : Fin (Prof.span P + 1), (i : ℕ) ≤ p → p < (j : ℕ) →
      (c : ℕ) - r < (j : ℕ) - i →
      projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries i j = 0) :
    IsTerminalCorner ((c : ℕ) - r)
      (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries r c) := by
  have hr0 : 0 < (r : ℕ) := by
    by_contra! hn
    have hpos : 0 < Prof.span P := by have := P.xi_pos 0; unfold Prof.span; omega
    have hs : span P.cells = Prof.span P := by
      simpa [Prof.span] using congrArg Int.toNat P.span_cells
    have h := closedWord_wordX_wordY P.isConnectedSkew_cells
    have h0 : heightB P.cells 0 = 1 := h.height_first
    exact hne (proper_proj_crossing_zero P hpos h0 (by omega) (by omega))
  have hc' : (c : ℕ) < Prof.span P := by
    by_contra! hh
    have e : c = Fin.last (Prof.span P) := Fin.ext (by simp; omega)
    exact hne (e ▸ proper_last_column_zero P r)
  have hrc : r < c := Fin.lt_def.mpr (by omega)
  obtain ⟨a, b, ha, har, hcb, hb, hleft, hright, hpos, _⟩ :=
    proper_entry_positive_component P hr0 hrc hc' hne
  let i : Fin (Prof.span P + 1) := ⟨a, by omega⟩
  let j : Fin (Prof.span P + 1) := ⟨b, by omega⟩
  have hA : (i : ℕ) = a := rfl
  have hB : (j : ℕ) = b := rfl
  have hir : (i : ℕ) ≤ p := by omega
  have hjc : p < (j : ℕ) := by omega
  have hij : i < j := Fin.lt_def.mpr (by omega)
  have hLcorner := law i j (by omega) hij (by omega) hleft hright hpos
  have hLQ := proper_inverse_eq_projection_at_maximal_crossing P hir hjc
    (fun r' c' hr' hc' hf => far r' c' hr' hc' (by omega))
  have eqReach : b - a = (c : ℕ) - r := by
    by_contra he
    have hlt : (c : ℕ) - r < (j : ℕ) - i := by omega
    obtain ⟨k, R, hR, hval⟩ := hLcorner
    have hχ :
        coeff (Prof.span R) (valueV (Prof.span R) (Prof.properPaddedInverse R) jtSeries) ≠ 0 :=
     (borderChi_eq_coeff (H := jtSeries) (Prof.properPaddedInverse R)) ▸
       Prof.borderChi_properPaddedInverse_ne_zero R
    exact (inv_ne_zero hχ) (hval.symm.trans (hLQ.trans (far i j hir hjc hlt)))
  have hi : i = r := Fin.ext (by omega)
  have hj : j = c := Fin.ext (by omega)
  rw [hLQ, hi, hj] at hLcorner
  exact hLcorner

end SkewRestorationTensor
