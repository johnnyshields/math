/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.OrdinaryBalancedSource
import SkewRestorationClock.OrdinaryNoTailsPhysical
import SkewRestorationClock.OrdinaryNoTailsWords

/-!
# Original top-corner inventory at an internal marked window

The two moving normalizers contribute opposite terms at the upper corner.
The physical derivative at the actual positive top raw is therefore the
square of that corner, before any lower-field lift or pole selection.
-/

open scoped BigOperators Matrix

namespace SkewRestorationClock

open SkewGluing MarkedInner
open SkewCoframeRigidity.Coframe (CohField)
open SkewCoframeRigidity.FixedCap (letterDeriv letterDeriv_mul)

section Corner

variable {w : ℕ}
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1)) CohField

private theorem no_tail_top_shift : ordinaryStrideShift CohField (w + 1) w =
    Matrix.single (Fin.last w) 0 (1 : CohField) := by
  apply Matrix.ext
  intro i j
  have he : i.val = j.val + w ↔ i = Fin.last w ∧ j = 0 := by
    constructor
    · intro h
      have hi := i.isLt
      exact ⟨Fin.ext (by change i.val = w; omega), Fin.ext (by change j.val = 0; omega)⟩
    · rintro ⟨rfl, rfl⟩
      simp
  have heq : (i = Fin.last w ∧ j = 0) ↔ (Fin.last w = i ∧ 0 = j) :=
    ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  simp only [ordinaryStrideShift, Matrix.of_apply, Matrix.single_apply, he, heq]

private theorem no_tail_top_quadratic (A : Mat) :
    (A * ordinaryStrideShift CohField (w + 1) w * A) 0 (Fin.last w) =
      A 0 (Fin.last w) * A 0 (Fin.last w) := by
  rw [no_tail_top_shift, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro j _ hj
    let E : Mat := Matrix.single (Fin.last w) 0 1
    have hzero : (A * E) 0 j = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [E, hj.symm]
    change (A * E) 0 j * A j (Fin.last w) = 0
    rw [hzero, zero_mul]
  · simp

private theorem no_tail_top_edge (A : Mat) (c : ℕ → CohField) :
    pathEdge (ordinaryStrideShift CohField (w + 1) w) (Shields.toeplitzLower c (w + 1)) A A
        0 (Fin.last w) = A 0 (Fin.last w) * A 0 (Fin.last w) := by
  let W := Shields.toeplitzLower c (w + 1)
  have hh : ∀ i : Fin (w + 1), W i i = c 0 := fun i => by simp [W]
  have h₁ : (A * W) 0 (Fin.last w) = A 0 (Fin.last w) * c 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
    · rw [hh]
    · intro j _ hj
      have hN : ¬ w ≤ j.val := by
        have hmax := j.isLt
        have hne : j.val ≠ w := fun h => hj (Fin.ext h)
        omega
      change A 0 j * Shields.toeplitzLower c (w + 1) j (Fin.last w) = 0
      rw [Shields.toeplitzLower_apply, Fin.val_last, ite_eq_right hN, mul_zero]
    · simp
  have h₂ : (W * A) 0 (Fin.last w) = c 0 * A 0 (Fin.last w) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
    · rw [hh]
    · intro j _ hj
      have hN : ¬ j.val ≤ 0 := by
        have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
        omega
      change Shields.toeplitzLower c (w + 1) 0 j * A j (Fin.last w) = 0
      rw [Shields.toeplitzLower_apply, Fin.val_zero, ite_eq_right hN, zero_mul]
    · simp
  change (A * ordinaryStrideShift CohField (w + 1) w * A) 0 (Fin.last w) +
    (A * W) 0 (Fin.last w) - (W * A) 0 (Fin.last w) = _
  rw [no_tail_top_quadratic, h₁, h₂, mul_comm (c 0), add_sub_cancel_right]

private theorem no_tail_corner_of_riccati {a : CohField}
    (h : letterDeriv w a = a * a) : OrdinaryPositiveCorner w a := by
  by_cases hz : a = 0
  · rw [hz]
    exact .absent
  · let p : CohField := -(a⁻¹)
    have hp : p * a = -1 := by
      change -(a⁻¹) * a = -1
      rw [neg_mul, inv_mul_cancel₀ hz]
    have hh := congrArg (letterDeriv w) hp
    have hP : p * (a * a) = -a := by rw [← mul_assoc, hp, neg_one_mul]
    rw [letterDeriv_mul, h, hP] at hh
    have hneg : letterDeriv w (-1 : CohField) = 0 := by
      simp only [map_neg, SkewCoframeRigidity.FixedCap.letterDeriv_one, neg_zero]
    rw [hneg] at hh
    have hs : a * letterDeriv w p = a * 1 := by linear_combination hh
    let monic : OrdinaryAffineMonic w :=
      ⟨p, neg_ne_zero.mpr (inv_ne_zero hz), mul_left_cancel₀ hz hs⟩
    have he : -(monic.value)⁻¹ = a := by
      change -(-(a⁻¹))⁻¹ = a
      rw [inv_neg, inv_inv, neg_neg]
    exact he ▸ OrdinaryPositiveCorner.occupied monic

/-- The upper corner of the actual square marked window is vacant or a
negative reciprocal with monic derivative at the positive raw `h_w`.
The original input and output cuts are required; no guard, periodicity,
or proposed shape of that mate window is assumed. -/
theorem ordinary_actual_marked_top_corner {n a : ℕ} (D : NoTailRead n) (hw : 0 < w)
    (h : a + (w + 1) ≤ n + 1)
    (hL : HasPhysicalSquareCutBefore D.diagram a)
    (hR : HasPhysicalSquareCutBefore D.diagram (a + (w + 1))) :
    OrdinaryPositiveCorner w (D.Q (strideWindow h 0) (strideWindow h (Fin.last w))) := by
  let u : Fin (n + 1) := ⟨w, by omega⟩
  have c₀ : HasPhysicalSquareCutBefore D.diagram 0 := by
    intro i
    exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have hh := ordinary_no_tail_projected_physical D.diagram D.top (ell := 0)
    h (by simpa only [Nat.add_zero] using h) u (by change w = 0 + w; omega) hw hL
    (by simpa only [Nat.add_zero] using hR) c₀
  let A : Mat := D.Q.submatrix (strideWindow h) (strideWindow h)
  let c := columnCoefficients (D.Q *ᵥ Pi.single u 1)
  change (matrixDerivative (rawLetterDerivation w) D.Q).submatrix
      (strideWindow h) (strideWindow h) =
    pathEdge (ordinaryStrideShift CohField (w + 1) w)
      (Shields.toeplitzLower (fun j => c (0 + j)) (w + 1)) A A at hh
  have he := congrArg (fun B : Mat => B 0 (Fin.last w)) hh
  change rawLetterDerivation w (D.Q (strideWindow h 0) (strideWindow h (Fin.last w))) = _ at he
  apply no_tail_corner_of_riccati
  simpa only [raw_letter_derivation_apply, no_tail_top_edge, A, Matrix.submatrix_apply] using he

/-- At an actual internal marked grid the two true top corners of the specified
mate are the same unordered physical pair as those of the source. The witness
is the complete original sum, not the whole of a shortened marked window. -/
theorem ordinary_actual_marked_top_pair {n a : ℕ} (H F : Bool → NoTailRead n)
    (hw : 0 < w) (h : a + (w + 1) ≤ n + 1)
    (hPair : (H false).Q + (H true).Q = (F false).Q + (F true).Q)
    (hCut : ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead n)),
      HasPhysicalSquareCutBefore D.diagram a ∧
        HasPhysicalSquareCutBefore D.diagram (a + (w + 1))) :
    let top (D : NoTailRead n) := D.Q (strideWindow h 0) (strideWindow h (Fin.last w))
    (top (H false) = top (F false) ∧ top (H true) = top (F true)) ∨
      (top (H false) = top (F true) ∧ top (H true) = top (F false)) := by
  intro top
  have hc (D : NoTailRead n) (hd : D ∈ ({H false, H true, F false, F true} : Set (NoTailRead n))) :
      OrdinaryPositiveCorner w (top D) :=
    ordinary_actual_marked_top_corner D hw h (hCut D hd).1 (hCut D hd).2
  have he := congrArg (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField =>
    X (strideWindow h 0) (strideWindow h (Fin.last w))) hPair
  exact ordinary_positive_corner_inventory (hc (H false) (by simp)) (hc (H true) (by simp))
    (hc (F false) (by simp)) (hc (F true) (by simp)) he

end Corner

end SkewRestorationClock
