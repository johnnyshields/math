/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Trace polarization and matrix energy along a path

The trace identities in `rs:path-polarization` apply to paid edge projections. The two
parent comparisons (traced edges and same-index self terms) are separate inputs. The
matrix identity in `eq:terminal-matrix-energy-M1` requires all full edges, including
those at the two boundary nodes. None of these identities supplies a physical cut or
projection.
-/

open scoped BigOperators

namespace SkewRestorationBash

section Trace

variable {ι R : Type*} [Fintype ι] [CommRing R]

local notation "Mat" => Matrix ι ι R

/-- The full projected response from `A` to `B`, with shift `T` and connection `W`. -/
def pathEdge (T W A B : Mat) : Mat := B * T * A + B * W - W * A

/-- The mixed trace product, with the testing shift first and the response shift second. -/
def tracePair (S T A B : Mat) : R := Matrix.trace (S * A * T * B)

private theorem tracePair_swap (S T A B : Mat) :
    tracePair S T A B = tracePair T S B A := by
  simpa only [tracePair, mul_assoc] using Matrix.trace_mul_comm (S * A) (T * B)

private theorem tracePair_sub (S T A B : Mat) :
    tracePair S T (B - A) (B - A) =
      tracePair S T B B - tracePair S T B A - tracePair S T A B + tracePair S T A A := by
  simp only [tracePair, mul_sub, sub_mul, Matrix.trace_sub]
  ring

/-- Cyclicity retains the connection as the trace of the actual increment
(`rs:path-polarization`). -/
theorem trace_pathEdge (S T W A B : Mat) (hSW : Commute S W) :
    Matrix.trace (S * pathEdge T W A B) =
      tracePair S T B A + Matrix.trace (S * (B - A) * W) := by
  have hmove : Matrix.trace (S * W * A) = Matrix.trace (S * A * W) := calc
    _ = Matrix.trace (W * S * A) := by rw [hSW.eq]
    _ = _ := by simpa only [mul_assoc] using Matrix.trace_mul_comm W (S * A)
  simp only [pathEdge, tracePair, mul_sub, mul_add, sub_mul, Matrix.trace_add, Matrix.trace_sub,
    ← mul_assoc, hmove]
  ring

private theorem sum_path_connection (T W : Mat) (A : ℕ → Mat) (L : ℕ) :
    (∑ i ∈ Finset.range L, Matrix.trace (T * (A (i + 1) - A i) * W)) =
      Matrix.trace (T * (A L - A 0) * W) := by
  simpa only [mul_sub, sub_mul, Matrix.trace_sub] using
    Finset.sum_range_sub (fun i => Matrix.trace (T * A i * W)) L

/-- The sum of the edge trace observations of one directed path. -/
def pathEdgeTrace (T W : Mat) (A : ℕ → Mat) (L : ℕ) : R :=
  ∑ i ∈ Finset.range L, Matrix.trace (T * pathEdge T W (A i) (A (i + 1)))

/-- The sum of the self observations at the two ends of each edge, with multiplicities. -/
def pathSelfTrace (T : Mat) (A : ℕ → Mat) (L : ℕ) : R :=
  ∑ i ∈ Finset.range L, (tracePair T T (A i) (A i) + tracePair T T (A (i + 1)) (A (i + 1)))

/-- Path polarization with the actual endpoint term (`eq:path-polarization-P1`). -/
theorem path_polarization (T W : Mat) (A : ℕ → Mat) (L : ℕ) (hTW : Commute T W) :
    (∑ i ∈ Finset.range L, tracePair T T (A (i + 1) - A i) (A (i + 1) - A i)) -
      2 * Matrix.trace (T * (A L - A 0) * W) = pathSelfTrace T A L - 2 * pathEdgeTrace T W A L := by
  have h (i : ℕ) :
      tracePair T T (A (i + 1) - A i) (A (i + 1) - A i) -
        2 * Matrix.trace (T * (A (i + 1) - A i) * W) =
        (tracePair T T (A i) (A i) + tracePair T T (A (i + 1)) (A (i + 1))) -
        2 * Matrix.trace (T * pathEdge T W (A i) (A (i + 1))) := by
    rw [tracePair_sub, trace_pathEdge T T W _ _ hTW, tracePair_swap T T (A i) (A (i + 1))]
    ring
  have hs := Finset.sum_congr (s₁ := Finset.range L) rfl (fun i _ => h i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_path_connection] at hs
  exact hs

/-- For two readings against stationary source readings, both the paired edge observations and
paired self observations are needed. Only cancellation of doubling is required of the scalars
(`eq:path-polarization-P2`). -/
theorem paired_path_polarization (T W₁ W₂ V₁ V₂ F₁ F₂ : Mat) (A₁ A₂ : ℕ → Mat) (L : ℕ)
    (hW₁ : Commute T W₁) (hW₂ : Commute T W₂) (hV₁ : Commute T V₁) (hV₂ : Commute T V₂)
    (hTwo : Function.Injective fun x : R => 2 * x)
    (hNode : ∀ i ≤ L, A₁ i + A₂ i = F₁ + F₂)
    (hEdge : pathEdgeTrace T W₁ A₁ L + pathEdgeTrace T W₂ A₂ L =
      pathEdgeTrace T V₁ (fun _ => F₁) L + pathEdgeTrace T V₂ (fun _ => F₂) L)
    (hSelf : pathSelfTrace T A₁ L + pathSelfTrace T A₂ L =
      pathSelfTrace T (fun _ => F₁) L + pathSelfTrace T (fun _ => F₂) L) :
    (∑ i ∈ Finset.range L, tracePair T T (A₁ (i + 1) - A₁ i) (A₁ (i + 1) - A₁ i)) =
      ∑ i ∈ Finset.range L, Matrix.trace (T * (A₁ (i + 1) - A₁ i) * (W₁ - W₂)) := by
  have hop (i : ℕ) (hi : i < L) : A₂ (i + 1) - A₂ i = -(A₁ (i + 1) - A₁ i) := by
    have h := congrArg₂ (· - ·) (hNode (i + 1) (Nat.succ_le_of_lt hi)) (hNode i hi.le)
    rw [sub_self] at h
    calc
      _ = (A₁ (i + 1) + A₂ (i + 1) - (A₁ i + A₂ i)) - (A₁ (i + 1) - A₁ i) := by abel
      _ = _ := by rw [h, zero_sub]
  have hq : (∑ i ∈ Finset.range L, tracePair T T (A₂ (i + 1) - A₂ i) (A₂ (i + 1) - A₂ i)) =
      ∑ i ∈ Finset.range L, tracePair T T (A₁ (i + 1) - A₁ i) (A₁ (i + 1) - A₁ i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hop i (Finset.mem_range.mp hi)]
    simp only [tracePair, mul_neg, neg_mul, neg_neg]
  have hf : (∑ i ∈ Finset.range L, Matrix.trace (T * (A₁ (i + 1) - A₁ i) * W₁)) +
      (∑ i ∈ Finset.range L, Matrix.trace (T * (A₂ (i + 1) - A₂ i) * W₂)) =
      ∑ i ∈ Finset.range L, Matrix.trace (T * (A₁ (i + 1) - A₁ i) * (W₁ - W₂)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hop i (Finset.mem_range.mp hi)]
    simp only [mul_sub, mul_neg, neg_mul, Matrix.trace_sub, Matrix.trace_neg]
    exact (sub_eq_add_neg _ _).symm
  have hm := path_polarization T W₁ A₁ L hW₁
  have hp := path_polarization T W₂ A₂ L hW₂
  rw [← sum_path_connection T W₁ A₁ L] at hm
  rw [← sum_path_connection T W₂ A₂ L] at hp
  rw [hq] at hp
  have hsm := path_polarization T V₁ (fun _ => F₁) L hV₁
  have hsp := path_polarization T V₂ (fun _ => F₂) L hV₂
  simp only [sub_self, tracePair, mul_zero, zero_mul, Matrix.trace_zero, Finset.sum_const_zero]
    at hsm hsp
  apply hTwo
  apply sub_eq_zero.mp
  dsimp only
  rw [← hf, mul_add]
  calc
    _ = (pathSelfTrace T A₁ L + pathSelfTrace T A₂ L) -
        2 * (pathEdgeTrace T W₁ A₁ L + pathEdgeTrace T W₂ A₂ L) := by
      linear_combination hm + hp
    _ = 0 := by
      rw [hSelf, hEdge]
      linear_combination -hsm - hsp

/-- Crossed trace polarization on one paid edge, before a comparison with another parent and
without a triangularity assumption (`rs:path-polarization`). -/
theorem crossed_edge_polarization (S T W V A B : Mat) (hSW : Commute S W) (hTV : Commute T V) :
    tracePair S T (B - A) (B - A) -
        (Matrix.trace (S * (B - A) * W) + Matrix.trace (T * (B - A) * V)) =
      (tracePair S T A A + tracePair S T B B) -
        (Matrix.trace (S * pathEdge T W A B) + Matrix.trace (T * pathEdge S V A B)) := by
  rw [tracePair_sub, trace_pathEdge S T W _ _ hSW, trace_pathEdge T S V _ _ hTV,
    tracePair_swap T S B A]
  ring

/-- The pair of traced observations with each shift tested against the other. -/
def crossedEdgeTrace (S T W V A B : Mat) : R :=
  Matrix.trace (S * pathEdge T W A B) + Matrix.trace (T * pathEdge S V A B)

/-- The two endpoint self terms for the crossed test. Cyclicity makes their values
independent of which shift is listed first. -/
def crossedSelfTrace (S T A B : Mat) : R :=
  tracePair S T A A + tracePair S T B B

/-- In a stationary reading, the crossed edge trace and its endpoint self terms agree. -/
theorem crossed_edge_eq_self_of_stationary
    (S T W V A : Mat) (hSW : Commute S W) (hTV : Commute T V) :
    crossedEdgeTrace S T W V A A = crossedSelfTrace S T A A := by
  have h := crossed_edge_polarization S T W V A A hSW hTV
  change _ = crossedSelfTrace S T A A - crossedEdgeTrace S T W V A A at h
  have hz : crossedSelfTrace S T A A - crossedEdgeTrace S T W V A A = 0 := by
    simpa [tracePair] using h.symm
  exact (sub_eq_zero.mp hz).symm

/-- The paired crossed identity before using any upper-offset support
(`rs:path-polarization`). The two comparisons are independent; their target is the
common scalar sum on the two stationary source readings. -/
theorem paired_crossed_polarization
    (S T W₁ W₂ V₁ V₂ A₁ A₂ B₁ B₂ : Mat) (source : R)
    (hSW₁ : Commute S W₁) (hSW₂ : Commute S W₂) (hTV₁ : Commute T V₁) (hTV₂ : Commute T V₂)
    (hNode : B₁ + B₂ = A₁ + A₂)
    (hEdge : crossedEdgeTrace S T W₁ V₁ A₁ B₁ + crossedEdgeTrace S T W₂ V₂ A₂ B₂ = source)
    (hSelf : crossedSelfTrace S T A₁ B₁ + crossedSelfTrace S T A₂ B₂ = source) :
    2 * tracePair S T (B₁ - A₁) (B₁ - A₁) =
      Matrix.trace (S * (B₁ - A₁) * (W₁ - W₂)) + Matrix.trace (T * (B₁ - A₁) * (V₁ - V₂)) := by
  have hop : B₂ - A₂ = -(B₁ - A₁) := by
    calc
      _ = (B₁ + B₂) - (A₁ + A₂) - (B₁ - A₁) := by abel
      _ = _ := by rw [hNode, sub_self, zero_sub]
  have hm := crossed_edge_polarization S T W₁ V₁ A₁ B₁ hSW₁ hTV₁
  have hp := crossed_edge_polarization S T W₂ V₂ A₂ B₂ hSW₂ hTV₂
  change _ = crossedSelfTrace S T A₁ B₁ - crossedEdgeTrace S T W₁ V₁ A₁ B₁ at hm
  change _ = crossedSelfTrace S T A₂ B₂ - crossedEdgeTrace S T W₂ V₂ A₂ B₂ at hp
  unfold tracePair at hm
  simp only [hop, tracePair, mul_neg, neg_mul, neg_neg, Matrix.trace_neg] at hp
  simp only [tracePair, mul_sub (S * (B₁ - A₁)) W₁ W₂, mul_sub (T * (B₁ - A₁)) V₁ V₂,
    Matrix.trace_sub]
  linear_combination hm + hp + hSelf - hEdge

/-- For lower triangular factors, the trace of their product is the sum of
products of corresponding diagonal entries. -/
theorem trace_mul_lower [LinearOrder ι] (A B : Mat)
    (hA : ∀ i j, i < j → A i j = 0) (hB : ∀ i j, i < j → B i j = 0) :
    Matrix.trace (A * B) = ∑ i, A i i * B i i := by
  classical
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j, A i j * B j i) = A i i * B i i
  refine Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)
  rcases lt_or_gt_of_ne hji with hj | hj
  · rw [hB j i hj, mul_zero]
  · rw [hA i j hj, zero_mul]

/-- At the greatest upper offset, the shifted increment is lower triangular and
its self trace is the sum of squares of its true shifted diagonal. -/
theorem tracePair_self_eq_sum_squares [LinearOrder ι] (T X : Mat)
    (h : ∀ i j, i < j → (T * X) i j = 0) :
    tracePair T T X X = ∑ i, ((T * X) i i) ^ 2 := by
  unfold tracePair
  rw [mul_assoc (T * X) T X]
  simpa only [pow_two] using trace_mul_lower (T * X) (T * X) h h

/-- The distinct-offset consequence of the crossed identity once the actual shifts
have the required upper support. Here `S * X` is lower and `T * X` strictly lower. -/
theorem crossed_trace_zero_of_support [LinearOrder ι] (S T X W V : Mat) (ω : R)
    (hS : ∀ i j, i < j → (S * X) i j = 0)
    (hT : ∀ i j, i ≤ j → (T * X) i j = 0)
    (hW : ∀ i j, i < j → W i j = 0) (hV : ∀ i j, i < j → V i j = 0)
    (hDiag : ∀ i, W i i = ω)
    (hCross : 2 * tracePair S T X X = Matrix.trace (S * X * W) + Matrix.trace (T * X * V)) :
    ω * Matrix.trace (S * X) = 0 := by
  have hTL (i j : ι) (hij : i < j) : (T * X) i j = 0 := hT i j hij.le
  have hQuad : tracePair S T X X = 0 := by
    unfold tracePair
    rw [mul_assoc (S * X) T X, trace_mul_lower _ _ hS hTL]
    simp [hT]
  have hMoveT : Matrix.trace (T * X * V) = 0 := by
    rw [trace_mul_lower _ _ hTL hV]
    simp [hT]
  have hMoveS : Matrix.trace (S * X * W) = ω * Matrix.trace (S * X) := by
    rw [trace_mul_lower _ _ hS hW, Matrix.trace, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hDiag i, Matrix.diag_apply, mul_comm]
  rw [hQuad, mul_zero, hMoveT, hMoveS, add_zero] at hCross
  exact hCross.symm

end Trace

section MatrixEnergy

variable {ι R : Type*} [Fintype ι] [NonUnitalNonAssocRing R]

local notation "Mat" => Matrix ι ι R

/-- On a full matrix path, the diagonal equations and the full intervening edges yield the
matrix energy identity, including the actual endpoint flux. The common first term `X (i+1) * U`
cancels already on each edge (`eq:terminal-matrix-energy-M1`). -/
theorem matrix_path_energy_with_flux (T U V : Mat) (X : ℕ → Mat) (L : ℕ)
    (hEdge : ∀ i < L,
      X (i + 1) * U + V * X i + 2 • (X (i + 1) * T * X i) = 0)
    (hSelf : ∀ i < L,
      X (i + 1) * U + V * X (i + 1) + 2 • (X (i + 1) * T * X (i + 1)) = 0) :
    V * (X L - X 0) + 2 • (∑ i ∈ Finset.range L, X (i + 1) * T * (X (i + 1) - X i)) = 0 := by
  have h (i : ℕ) (hi : i < L) :
      V * (X (i + 1) - X i) + 2 • (X (i + 1) * T * (X (i + 1) - X i)) = 0 := calc
    _ = (X (i + 1) * U + V * X (i + 1) + 2 • (X (i + 1) * T * X (i + 1))) -
        (X (i + 1) * U + V * X i + 2 • (X (i + 1) * T * X i)) := by
          simp only [mul_sub, smul_sub]
          abel
    _ = _ := by rw [hSelf i hi, hEdge i hi, sub_self]
  have hs := Finset.sum_eq_zero (s := Finset.range L) fun i hi => h i (Finset.mem_range.mp hi)
  have hf : (∑ i ∈ Finset.range L, V * (X (i + 1) - X i)) = V * (X L - X 0) := by
    simpa only [mul_sub] using Finset.sum_range_sub (fun i => V * X i) L
  simpa only [Finset.sum_add_distrib, hf, ← Finset.smul_sum] using hs

/-- With equal endpoints the flux vanishes, but the full boundary edges remain hypotheses.
This gives `eq:terminal-matrix-energy-M1` when both endpoint matrices are zero. -/
theorem matrix_path_energy (T U V : Mat) (X : ℕ → Mat) (L : ℕ)
    (hTwo : Function.Injective fun x : R => x + x) (hEnds : X L = X 0)
    (hEdge : ∀ i < L,
      X (i + 1) * U + V * X i + 2 • (X (i + 1) * T * X i) = 0)
    (hSelf : ∀ i < L,
      X (i + 1) * U + V * X (i + 1) + 2 • (X (i + 1) * T * X (i + 1)) = 0) :
    (∑ i ∈ Finset.range L, X (i + 1) * T * (X (i + 1) - X i)) = 0 := by
  have h := matrix_path_energy_with_flux T U V X L hEdge hSelf
  rw [hEnds, sub_self, mul_zero, zero_add] at h
  ext i j
  apply hTwo
  have hij := congrArg (fun A : Mat => A i j) h
  simpa only [two_nsmul, Matrix.add_apply, Matrix.zero_apply, zero_add] using hij

end MatrixEnergy

end SkewRestorationBash
