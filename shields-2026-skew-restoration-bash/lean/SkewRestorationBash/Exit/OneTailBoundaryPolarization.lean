/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PathEnergy

/-!
# Paired path polarization against a boundary-corrected source

`paired_path_polarization` compares two readings with a stationary source.  Here the source path
is arbitrary.  The quadratic form of the difference path \(Y=A_1-F_1\) is the connection trace of
the difference against \(W_1-W_2\), provided two source terms vanish: the cross trace of the
source increment \(\Delta F_1-\Delta F_2\) with \(\Delta Y\), and the connection traces of the
source increments against \(W_i-V_i\).  Both vanish when the shifted source increments are
strictly lower triangular and the shifted difference increments are lower triangular.

Sorry-free.
-/

open scoped BigOperators

namespace SkewRestorationBash

section Boundary

variable {ι R : Type*} [Fintype ι] [CommRing R]

local notation "Mat" => Matrix ι ι R

theorem tracePair_symm' (T A B : Mat) : tracePair T T A B = tracePair T T B A := by
  simpa only [tracePair, mul_assoc] using Matrix.trace_mul_comm (T * A) (T * B)

theorem tracePair_add_add (T a y : Mat) :
    tracePair T T (a + y) (a + y) =
      tracePair T T a a + 2 * tracePair T T a y + tracePair T T y y := by
  have h := tracePair_symm' T y a
  simp only [tracePair, mul_add, add_mul, Matrix.trace_add] at h ⊢
  linear_combination h

theorem tracePair_sub_sub (T b y : Mat) :
    tracePair T T (b - y) (b - y) =
      tracePair T T b b - 2 * tracePair T T b y + tracePair T T y y := by
  have h := tracePair_symm' T y b
  simp only [tracePair, mul_sub, sub_mul, Matrix.trace_sub] at h ⊢
  linear_combination -h

theorem tracePair_pointwise (T a b y : Mat) :
    tracePair T T (a + y) (a + y) + tracePair T T (b - y) (b - y) - tracePair T T a a -
        tracePair T T b b = 2 * tracePair T T y y + 2 * tracePair T T (a - b) y := by
  have h : tracePair T T (a - b) y = tracePair T T a y - tracePair T T b y := by
    simp only [tracePair, sub_mul, mul_sub, Matrix.trace_sub]
  rw [tracePair_add_add, tracePair_sub_sub, h]
  ring

/-- **Paired path polarization against a boundary-corrected source.**  Two readings
\(A_1,A_2\) and two source readings \(F_1,F_2\) with the same node sums, the same edge traces and
the same self traces.  If the cross trace of the source increment \(\Delta F_1-\Delta F_2\) with
\(\Delta(A_1-F_1)\) vanishes, and the source increments have zero connection trace against
\(W_i-V_i\), then \(\sum_i\operatorname{tr}\big((T\,\Delta Y_i)^2\big)\) equals the connection
trace of the total increment of \(Y=A_1-F_1\) against \(W_1-W_2\). -/
theorem boundary_paired_path_polarization (T W₁ W₂ V₁ V₂ : Mat) (A₁ A₂ F₁ F₂ : ℕ → Mat) (L : ℕ)
    (hW₁ : Commute T W₁) (hW₂ : Commute T W₂) (hV₁ : Commute T V₁) (hV₂ : Commute T V₂)
    (hTwo : Function.Injective fun x : R => 2 * x)
    (hNode : ∀ i ≤ L, A₁ i + A₂ i = F₁ i + F₂ i)
    (hEdge : pathEdgeTrace T W₁ A₁ L + pathEdgeTrace T W₂ A₂ L =
      pathEdgeTrace T V₁ F₁ L + pathEdgeTrace T V₂ F₂ L)
    (hSelf : pathSelfTrace T A₁ L + pathSelfTrace T A₂ L =
      pathSelfTrace T F₁ L + pathSelfTrace T F₂ L)
    (hcross : ∑ i ∈ Finset.range L, tracePair T T
      ((F₁ (i + 1) - F₁ i) - (F₂ (i + 1) - F₂ i))
      ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i)) = 0)
    (hconn : Matrix.trace (T * (F₁ L - F₁ 0) * (W₁ - V₁)) +
      Matrix.trace (T * (F₂ L - F₂ 0) * (W₂ - V₂)) = 0) :
    (∑ i ∈ Finset.range L, tracePair T T
        ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i))
        ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i))) =
      Matrix.trace (T * ((A₁ L - F₁ L) - (A₁ 0 - F₁ 0)) * (W₁ - W₂)) := by
  have hA₁ := path_polarization T W₁ A₁ L hW₁
  have hA₂ := path_polarization T W₂ A₂ L hW₂
  have hF₁ := path_polarization T V₁ F₁ L hV₁
  have hF₂ := path_polarization T V₂ F₂ L hV₂
  -- pointwise decomposition of the four increments
  have hop (i : ℕ) (hi : i < L) :
      A₂ (i + 1) - A₂ i = (F₂ (i + 1) - F₂ i) - ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i)) := by
    have h := congrArg₂ (· - ·) (hNode (i + 1) (Nat.succ_le_of_lt hi)) (hNode i hi.le)
    have h' : (A₁ (i + 1) + A₂ (i + 1)) - (A₁ i + A₂ i) =
        (F₁ (i + 1) + F₂ (i + 1)) - (F₁ i + F₂ i) := h
    calc A₂ (i + 1) - A₂ i
        = ((A₁ (i + 1) + A₂ (i + 1)) - (A₁ i + A₂ i)) - (A₁ (i + 1) - A₁ i) := by abel
      _ = _ := by rw [h']; abel
  have hq : (∑ i ∈ Finset.range L, tracePair T T (A₁ (i + 1) - A₁ i) (A₁ (i + 1) - A₁ i)) +
      (∑ i ∈ Finset.range L, tracePair T T (A₂ (i + 1) - A₂ i) (A₂ (i + 1) - A₂ i)) -
      (∑ i ∈ Finset.range L, tracePair T T (F₁ (i + 1) - F₁ i) (F₁ (i + 1) - F₁ i)) -
      (∑ i ∈ Finset.range L, tracePair T T (F₂ (i + 1) - F₂ i) (F₂ (i + 1) - F₂ i)) =
      2 * (∑ i ∈ Finset.range L, tracePair T T
        ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i))
        ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i))) := by
    rw [← sub_eq_zero]
    have key : ∀ i ∈ Finset.range L,
        tracePair T T (A₁ (i + 1) - A₁ i) (A₁ (i + 1) - A₁ i) +
        tracePair T T (A₂ (i + 1) - A₂ i) (A₂ (i + 1) - A₂ i) -
        tracePair T T (F₁ (i + 1) - F₁ i) (F₁ (i + 1) - F₁ i) -
        tracePair T T (F₂ (i + 1) - F₂ i) (F₂ (i + 1) - F₂ i) -
        2 * tracePair T T ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i))
          ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i)) =
        2 * tracePair T T ((F₁ (i + 1) - F₁ i) - (F₂ (i + 1) - F₂ i))
          ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i)) := by
      intro i hi
      rw [hop i (Finset.mem_range.mp hi)]
      have e1 : A₁ (i + 1) - A₁ i = (F₁ (i + 1) - F₁ i) +
          ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i)) := by abel
      rw [e1]
      have := tracePair_pointwise T (F₁ (i + 1) - F₁ i) (F₂ (i + 1) - F₂ i)
        ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i))
      linear_combination this
    have := Finset.sum_congr rfl key
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at this
    rw [hcross] at this
    linear_combination this
  -- totals of the increments
  have e1 : A₁ L - A₁ 0 = (F₁ L - F₁ 0) + ((A₁ L - F₁ L) - (A₁ 0 - F₁ 0)) := by abel
  have e2 : A₂ L - A₂ 0 = (F₂ L - F₂ 0) - ((A₁ L - F₁ L) - (A₁ 0 - F₁ 0)) := by
    have h := congrArg₂ (· - ·) (hNode L le_rfl) (hNode 0 (Nat.zero_le _))
    have h' : (A₁ L + A₂ L) - (A₁ 0 + A₂ 0) = (F₁ L + F₂ L) - (F₁ 0 + F₂ 0) := h
    calc A₂ L - A₂ 0 = ((A₁ L + A₂ L) - (A₁ 0 + A₂ 0)) - (A₁ L - A₁ 0) := by abel
      _ = _ := by rw [h']; abel
  have hconn' : Matrix.trace (T * (A₁ L - A₁ 0) * W₁) + Matrix.trace (T * (A₂ L - A₂ 0) * W₂) -
      Matrix.trace (T * (F₁ L - F₁ 0) * V₁) - Matrix.trace (T * (F₂ L - F₂ 0) * V₂) =
      Matrix.trace (T * ((A₁ L - F₁ L) - (A₁ 0 - F₁ 0)) * (W₁ - W₂)) := by
    rw [e1, e2]
    simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.trace_add, Matrix.trace_sub] at hconn ⊢
    linear_combination hconn
  apply hTwo
  dsimp only
  have hs : pathSelfTrace T A₁ L + pathSelfTrace T A₂ L - pathSelfTrace T F₁ L -
      pathSelfTrace T F₂ L = 0 := by rw [hSelf]; ring
  have he : pathEdgeTrace T W₁ A₁ L + pathEdgeTrace T W₂ A₂ L - pathEdgeTrace T V₁ F₁ L -
      pathEdgeTrace T V₂ F₂ L = 0 := by rw [hEdge]; ring
  linear_combination hq.symm + hA₁ + hA₂ - hF₁ - hF₂ + 2 * hconn' + hs - 2 * he

/-- **The same identity with the two source terms kept as values.**  Two readings
\(A_1,A_2\) and two source readings \(F_1,F_2\) with the same node sums, the same edge traces and
the same self traces.  If the cross trace of the source increment \(\Delta F_1-\Delta F_2\) with
\(\Delta(A_1-F_1)\) vanishes, and the source increments have zero connection trace against
\(W_i-V_i\), then \(\sum_i\operatorname{tr}\big((T\,\Delta Y_i)^2\big)\) equals the connection
trace of the total increment of \(Y=A_1-F_1\) against \(W_1-W_2\). -/
theorem boundary_paired_path_polarization_val (T W₁ W₂ V₁ V₂ : Mat) (A₁ A₂ F₁ F₂ : ℕ → Mat)
    (L : ℕ) (κ μ : R)
    (hW₁ : Commute T W₁) (hW₂ : Commute T W₂) (hV₁ : Commute T V₁) (hV₂ : Commute T V₂)
    (hTwo : Function.Injective fun x : R => 2 * x)
    (hNode : ∀ i ≤ L, A₁ i + A₂ i = F₁ i + F₂ i)
    (hEdge : pathEdgeTrace T W₁ A₁ L + pathEdgeTrace T W₂ A₂ L =
      pathEdgeTrace T V₁ F₁ L + pathEdgeTrace T V₂ F₂ L)
    (hSelf : pathSelfTrace T A₁ L + pathSelfTrace T A₂ L =
      pathSelfTrace T F₁ L + pathSelfTrace T F₂ L)
    (hcross : ∑ i ∈ Finset.range L, tracePair T T
      ((F₁ (i + 1) - F₁ i) - (F₂ (i + 1) - F₂ i))
      ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i)) = κ)
    (hconn : Matrix.trace (T * (F₁ L - F₁ 0) * (W₁ - V₁)) +
      Matrix.trace (T * (F₂ L - F₂ 0) * (W₂ - V₂)) = μ) :
    (∑ i ∈ Finset.range L, tracePair T T
        ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i))
        ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i))) + κ =
      Matrix.trace (T * ((A₁ L - F₁ L) - (A₁ 0 - F₁ 0)) * (W₁ - W₂)) + μ := by
  have hA₁ := path_polarization T W₁ A₁ L hW₁
  have hA₂ := path_polarization T W₂ A₂ L hW₂
  have hF₁ := path_polarization T V₁ F₁ L hV₁
  have hF₂ := path_polarization T V₂ F₂ L hV₂
  -- pointwise decomposition of the four increments
  have hop (i : ℕ) (hi : i < L) :
      A₂ (i + 1) - A₂ i = (F₂ (i + 1) - F₂ i) - ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i)) := by
    have h := congrArg₂ (· - ·) (hNode (i + 1) (Nat.succ_le_of_lt hi)) (hNode i hi.le)
    have h' : (A₁ (i + 1) + A₂ (i + 1)) - (A₁ i + A₂ i) =
        (F₁ (i + 1) + F₂ (i + 1)) - (F₁ i + F₂ i) := h
    calc A₂ (i + 1) - A₂ i
        = ((A₁ (i + 1) + A₂ (i + 1)) - (A₁ i + A₂ i)) - (A₁ (i + 1) - A₁ i) := by abel
      _ = _ := by rw [h']; abel
  have hq : (∑ i ∈ Finset.range L, tracePair T T (A₁ (i + 1) - A₁ i) (A₁ (i + 1) - A₁ i)) +
      (∑ i ∈ Finset.range L, tracePair T T (A₂ (i + 1) - A₂ i) (A₂ (i + 1) - A₂ i)) -
      (∑ i ∈ Finset.range L, tracePair T T (F₁ (i + 1) - F₁ i) (F₁ (i + 1) - F₁ i)) -
      (∑ i ∈ Finset.range L, tracePair T T (F₂ (i + 1) - F₂ i) (F₂ (i + 1) - F₂ i)) =
      2 * (∑ i ∈ Finset.range L, tracePair T T
        ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i))
        ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i))) + 2 * κ := by
    rw [← sub_eq_zero]
    have key : ∀ i ∈ Finset.range L,
        tracePair T T (A₁ (i + 1) - A₁ i) (A₁ (i + 1) - A₁ i) +
        tracePair T T (A₂ (i + 1) - A₂ i) (A₂ (i + 1) - A₂ i) -
        tracePair T T (F₁ (i + 1) - F₁ i) (F₁ (i + 1) - F₁ i) -
        tracePair T T (F₂ (i + 1) - F₂ i) (F₂ (i + 1) - F₂ i) -
        2 * tracePair T T ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i))
          ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i)) =
        2 * tracePair T T ((F₁ (i + 1) - F₁ i) - (F₂ (i + 1) - F₂ i))
          ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i)) := by
      intro i hi
      rw [hop i (Finset.mem_range.mp hi)]
      have e1 : A₁ (i + 1) - A₁ i = (F₁ (i + 1) - F₁ i) +
          ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i)) := by abel
      rw [e1]
      have := tracePair_pointwise T (F₁ (i + 1) - F₁ i) (F₂ (i + 1) - F₂ i)
        ((A₁ (i + 1) - F₁ (i + 1)) - (A₁ i - F₁ i))
      linear_combination this
    have := Finset.sum_congr rfl key
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at this
    rw [hcross] at this
    linear_combination this
  -- totals of the increments
  have e1 : A₁ L - A₁ 0 = (F₁ L - F₁ 0) + ((A₁ L - F₁ L) - (A₁ 0 - F₁ 0)) := by abel
  have e2 : A₂ L - A₂ 0 = (F₂ L - F₂ 0) - ((A₁ L - F₁ L) - (A₁ 0 - F₁ 0)) := by
    have h := congrArg₂ (· - ·) (hNode L le_rfl) (hNode 0 (Nat.zero_le _))
    have h' : (A₁ L + A₂ L) - (A₁ 0 + A₂ 0) = (F₁ L + F₂ L) - (F₁ 0 + F₂ 0) := h
    calc A₂ L - A₂ 0 = ((A₁ L + A₂ L) - (A₁ 0 + A₂ 0)) - (A₁ L - A₁ 0) := by abel
      _ = _ := by rw [h']; abel
  have hconn' : Matrix.trace (T * (A₁ L - A₁ 0) * W₁) + Matrix.trace (T * (A₂ L - A₂ 0) * W₂) -
      Matrix.trace (T * (F₁ L - F₁ 0) * V₁) - Matrix.trace (T * (F₂ L - F₂ 0) * V₂) =
      Matrix.trace (T * ((A₁ L - F₁ L) - (A₁ 0 - F₁ 0)) * (W₁ - W₂)) + μ := by
    rw [e1, e2]
    simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.trace_add, Matrix.trace_sub] at hconn ⊢
    linear_combination hconn
  apply hTwo
  dsimp only
  have hs : pathSelfTrace T A₁ L + pathSelfTrace T A₂ L - pathSelfTrace T F₁ L -
      pathSelfTrace T F₂ L = 0 := by rw [hSelf]; ring
  have he : pathEdgeTrace T W₁ A₁ L + pathEdgeTrace T W₂ A₂ L - pathEdgeTrace T V₁ F₁ L -
      pathEdgeTrace T V₂ F₂ L = 0 := by rw [hEdge]; ring
  linear_combination hq.symm + hA₁ + hA₂ - hF₁ - hF₂ + 2 * hconn' + hs - 2 * he

end Boundary

end SkewRestorationBash
