/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsPhysical

/-!
# Noncancellation of two actual first rows

Once the known live rows have been subtracted, the remaining two actual
first rows cannot cancel. The last positive input reads a Riccati derivative
in the original field. If only the scalar remains, the fixed-unit
contraction distinguishes a genuine unit from vacancy.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)
open SkewCoframeRigidity.FixedCap (letterDeriv)

section Rows

variable {w n a : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat CohField

private theorem no_tail_row_quadratic (P : Mat) (v : Seat)
    (hb : ∀ q : Seat, v.val < q.val → P 0 q = 0) :
    (P * ordinaryStrideShift CohField (w + 1) v.val * P) 0 v = P 0 v * P 0 v := by
  let T := ordinaryStrideShift CohField (w + 1) v.val
  change (P * T * P) 0 v = _
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single v]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Seat)]
    · simp [T, ordinaryStrideShift]
    · intro j _ hj
      simp [T, ordinaryStrideShift, hj]
    · simp
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hlt' : i.val < v.val := Fin.lt_def.mp hlt
      have hx : (T * P) i v = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : i.val ≠ j.val + v.val := by omega
        simp [T, ordinaryStrideShift, hne]
      rw [hx, mul_zero]
    · rw [hb i (Fin.lt_def.mp hgt), zero_mul]
  · simp

private theorem no_tail_row_connection (P : Mat) (v : Seat) (c : ℕ → CohField)
    (hb : ∀ q : Seat, v.val < q.val → P 0 q = 0) :
    pathEdge (ordinaryStrideShift CohField (w + 1) v.val) (Shields.toeplitzLower c (w + 1)) P P
      0 v = P 0 v * P 0 v := by
  let W := Shields.toeplitzLower c (w + 1)
  have hd (i : Seat) : W i i = c 0 := by simp [W]
  have h₁ : (P * W) 0 v = P 0 v * c 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single v]
    · rw [hd]
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hv : ¬ v.val ≤ i.val := not_le.mpr (Fin.lt_def.mp hlt)
        change P 0 i * Shields.toeplitzLower c (w + 1) i v = 0
        rw [Shields.toeplitzLower_apply, ite_eq_right hv, mul_zero]
      · rw [hb i (Fin.lt_def.mp hgt), zero_mul]
    · simp
  have h₂ : (W * P) 0 v = c 0 * P 0 v := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Seat)]
    · rw [hd]
    · intro i _ hi
      have hI : ¬ i.val ≤ 0 := fun he => hi (Fin.ext (Nat.le_zero.mp he))
      change Shields.toeplitzLower c (w + 1) 0 i * P i v = 0
      rw [Shields.toeplitzLower_apply, Fin.val_zero, ite_eq_right hI, zero_mul]
    · simp
  change (P * ordinaryStrideShift CohField (w + 1) v.val * P) 0 v +
    (P * W) 0 v - (W * P) 0 v = _
  rw [no_tail_row_quadratic P v hb, h₁, h₂, mul_comm (c 0), add_sub_cancel_right]

private theorem no_tail_actual_row_riccati (D : NoTailRead n) (h : a + (w + 1) ≤ n + 1)
    (hL : HasPhysicalSquareCutBefore D.diagram a)
    (hR : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (v : Seat) (hv : 0 < v.val)
    (hBound : ∀ q : Seat, v.val < q.val → D.Q (strideWindow h 0) (strideWindow h q) = 0) :
    let x := D.Q (strideWindow h 0) (strideWindow h v)
    letterDeriv v.val x = x * x := by
  intro x
  let u : Fin (n + 1) := ⟨v.val, by have := v.isLt; omega⟩
  have c₀ : HasPhysicalSquareCutBefore D.diagram 0 := by
    intro i
    exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have he := ordinary_no_tail_projected_physical D.diagram D.top (ell := 0)
    h (by simpa only [Nat.add_zero] using h) u (by change v.val = 0 + v.val; omega)
    hv hL (by simpa only [Nat.add_zero] using hR) c₀
  let A : Mat := D.Q.submatrix (strideWindow h) (strideWindow h)
  let c := fun j => columnCoefficients (D.Q *ᵥ Pi.single u 1) (0 + j)
  change (matrixDerivative (rawLetterDerivation v.val) D.Q).submatrix
      (strideWindow h) (strideWindow h) =
    pathEdge (ordinaryStrideShift CohField (w + 1) v.val)
      (Shields.toeplitzLower c (w + 1)) A A at he
  have hEntry := congrArg (fun B : Mat => B 0 v) he
  change rawLetterDerivation v.val x = pathEdge (ordinaryStrideShift CohField (w + 1) v.val)
    (Shields.toeplitzLower c (w + 1)) A A 0 v at hEntry
  rw [raw_letter_derivation_apply, no_tail_row_connection A v c hBound] at hEntry
  exact hEntry

private theorem no_tail_actual_row_scalar (D : NoTailRead n) (hN : 1 < n + 1)
    (h : a + (w + 1) ≤ n + 1) (hL : HasPhysicalSquareCutBefore D.diagram a)
    (hR : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (hBound : ∀ q : Seat, 0 < q.val → D.Q (strideWindow h 0) (strideWindow h q) = 0) :
    let x := D.Q (strideWindow h 0) (strideWindow h 0)
    x = 0 ∨ x = -1 := by
  intro x
  let A : Mat := D.Q.submatrix (strideWindow h) (strideWindow h)
  let H := physicalRawMatrix (w + 1)
  have hA : A * H * A = -A := no_tail_window_contract D.diagram D.top h hN hL hR
  have hH (q : Seat) (hq : q ≠ 0) : H 0 q = 0 := by
    have hI : ¬ q.val ≤ 0 := fun he => hq (Fin.ext (Nat.le_zero.mp he))
    change Shields.toeplitzLower physicalLetters (w + 1) 0 q = 0
    rw [Shields.toeplitzLower_apply, Fin.val_zero, ite_eq_right hI]
  have hh : H 0 0 = 1 := by simp [H, physicalRawMatrix, physicalLetters]
  have hQ : (A * H * A) 0 0 = x * x := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (0 : Seat)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Seat)]
      · rw [hh, one_mul]
        rfl
      · intro q _ hq
        rw [hH q hq, zero_mul]
      · simp
    · intro q _ hq
      have h0 : 0 < q.val := Fin.pos_iff_ne_zero.mpr hq
      have hz : A 0 q = 0 := hBound q h0
      rw [hz, zero_mul]
    · simp
  have hx := congrArg (fun M : Mat => M 0 0) hA
  change (A * H * A) 0 0 = -x at hx
  rw [hQ] at hx
  have hmul : x * (x + 1) = 0 := by linear_combination hx
  exact (mul_eq_zero.mp hmul).imp id (fun h => by linear_combination h)

/-- Two actual first rows on a paid internal diagonal window cannot cancel.
Only the original fixed-unit matrices and their exact physical derivatives
are used, so the result includes split panels and genuine units. -/
theorem ordinary_no_tail_actual_first_rows_no_cancel (D₁ D₂ : NoTailRead n)
    (hN : 1 < n + 1) (h : a + (w + 1) ≤ n + 1)
    (c₁ : HasPhysicalSquareCutBefore D₁.diagram a)
    (c₁' : HasPhysicalSquareCutBefore D₁.diagram (a + (w + 1)))
    (c₂ : HasPhysicalSquareCutBefore D₂.diagram a)
    (c₂' : HasPhysicalSquareCutBefore D₂.diagram (a + (w + 1)))
    (hEq : ∀ q : Seat,
      D₁.Q (strideWindow h 0) (strideWindow h q) + D₂.Q (strideWindow h 0) (strideWindow h q) = 0) :
    ∀ q : Seat, D₁.Q (strideWindow h 0) (strideWindow h q) = 0 ∧
      D₂.Q (strideWindow h 0) (strideWindow h q) = 0 := by
  classical
  let x (q : Seat) := D₁.Q (strideWindow h 0) (strideWindow h q)
  let y (q : Seat) := D₂.Q (strideWindow h 0) (strideWindow h q)
  let s := Finset.univ.filter fun q : Seat => x q ≠ 0 ∨ y q ≠ 0
  have hnone : ¬ s.Nonempty := by
    intro hn
    let v := s.max' hn
    have hm : v ∈ s := Finset.max'_mem s hn
    have hne : x v ≠ 0 ∨ y v ≠ 0 := (Finset.mem_filter.mp hm).2
    have hBound (q : Seat) (hq : v.val < q.val) : x q = 0 ∧ y q = 0 := by
      by_contra hbad
      have hm' : q ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_and_or.mp hbad⟩
      exact (not_le_of_gt (show v < q from hq)) (Finset.le_max' s q hm')
    have hsum : x v + y v = 0 := hEq v
    by_cases hv : v.val = 0
    · have he : v = 0 := Fin.ext hv
      have hB (q : Seat) (hq : 0 < q.val) : x q = 0 ∧ y q = 0 := hBound q (by omega)
      have hx := no_tail_actual_row_scalar D₁ hN h c₁ c₁' (fun q hq => (hB q hq).1)
      have hy := no_tail_actual_row_scalar D₂ hN h c₂ c₂' (fun q hq => (hB q hq).2)
      have hx' : x v = 0 ∨ x v = -1 := by rw [he]; exact hx
      have hy' : y v = 0 ∨ y v = -1 := by rw [he]; exact hy
      rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
      · exact hne.elim (fun h => h hx') (fun h => h hy')
      all_goals rw [hx', hy'] at hsum; norm_num at hsum
    · have hv₀ : 0 < v.val := Nat.pos_of_ne_zero hv
      have hx : letterDeriv v.val (x v) = x v * x v :=
        no_tail_actual_row_riccati D₁ h c₁ c₁' v hv₀ (fun q hq => (hBound q hq).1)
      have hy : letterDeriv v.val (y v) = y v * y v :=
        no_tail_actual_row_riccati D₂ h c₂ c₂' v hv₀ (fun q hq => (hBound q hq).2)
      have hf := congrArg (letterDeriv v.val) hsum
      rw [map_add, map_zero, hx, hy] at hf
      have he : y v = -x v := by linear_combination hsum
      rw [he] at hf
      have hz : (2 : CohField) * (x v * x v) = 0 := by linear_combination hf
      have hx0 : x v = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left two_ne_zero)).elim id id
      exact hne.elim (fun h => h hx0) (fun h => h (by rw [he, hx0, neg_zero]))
  intro q
  by_contra hbad
  exact hnone ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_and_or.mp hbad⟩⟩

end Rows

end SkewRestorationBash
