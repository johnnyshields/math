/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsSameIndex
import SkewRestorationBash.Exit.CellsThreeBandProof
import SkewRestorationBash.PathEnergy
import SkewRestorationBash.Exit.CellsRiccatiTd

/-!
# The edge and self observations of a run in the path-energy vocabulary

At a pair of grids `t`, `m = s + t` with square cuts, the derivative of the normalized pair sum
gives, for each of the four reads, the edge response `pathEdge T W L_t L_m` with the
connection `W = M_{L_s e_a}`; at one grid it gives the self response
`L T L + L W − W L`.  Summed over the mate and its half-turn, each equals the same sum for the
source.  The traced forms are the inputs `hEdge`, `hSelf` of the paired path polarization.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem pathEdge_eq_form {d : ℕ} (T W A B : Matrix (Fin d) (Fin d) CohField) :
    pathEdge T W A B = B * T * A + (B * W - W * A) := by
  unfold pathEdge
  abel

/-- `pathEdge` is additive in the pair `(T, W)`. -/
theorem pathEdge_add {d : ℕ} (T₁ T₂ W₁ W₂ A B : Matrix (Fin d) (Fin d) CohField) :
    pathEdge (T₁ + T₂) (W₁ + W₂) A B = pathEdge T₁ W₁ A B + pathEdge T₂ W₂ A B := by
  unfold pathEdge
  noncomm_ring

/-- `pathEdge` is homogeneous in the pair `(T, W)`. -/
theorem pathEdge_smul {d : ℕ} (c : CohField) (T W A B : Matrix (Fin d) (Fin d) CohField) :
    pathEdge (c • T) (c • W) A B = c • pathEdge T W A B := by
  unfold pathEdge
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]

/-- The edge response for a combined direction `c`: the sum of the per-index responses. -/
theorem pathEdge_comb {w : ℕ} (c : Fin (w + 1) → CohField) (Ds A B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    pathEdge (combShift w c) (connMat (Ds *ᵥ c)) A B =
      ∑ a, c a • pathEdge (ordinaryStrideShift CohField (w + 1) a.val)
        (connMat fun k => Ds k a) A B := by
  rw [connMat_mulVec, combShift]
  unfold pathEdge
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The traced self term of a self response: the connection drops out when it commutes with the
shift. -/
theorem trace_self_response {d : ℕ} (T W X : Matrix (Fin d) (Fin d) CohField) (hTW : Commute T W) :
    Matrix.trace (T * (X * T * X + (X * W - W * X))) = tracePair T T X X := by
  unfold tracePair
  have h1 : Matrix.trace (T * (X * W)) = Matrix.trace (T * (W * X)) := by
    calc Matrix.trace (T * (X * W)) = Matrix.trace ((T * X) * W) := by rw [← Matrix.mul_assoc]
      _ = Matrix.trace (W * (T * X)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((W * T) * X) := by rw [← Matrix.mul_assoc]
      _ = Matrix.trace ((T * W) * X) := by rw [← hTW.eq]
      _ = Matrix.trace (T * (W * X)) := by rw [Matrix.mul_assoc]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, h1, sub_self,
    add_zero]
  simp only [Matrix.mul_assoc]


/-- The edge responses of the mate and its half-turn sum to those of the source. -/
theorem cells_edge_sum {F H : Diagram} {n p w s t : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a : Fin (w + 1)) (hsp : 0 < s * p)
    (hs : s * p + 0 + (w + 1) ≤ n + 1) (ht : t * p + 0 + (w + 1) ≤ n + 1)
    (hm : (s + t) * p + 0 + (w + 1) ≤ n + 1)
    (cH : ∀ c ∈ ({s * p, t * p, (s + t) * p + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore H c)
    (cHr : ∀ c ∈ ({s * p, t * p, (s + t) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore (rotate H) c)
    (cF : ∀ c ∈ ({s * p, t * p, (s + t) * p + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore F c)
    (cFr : ∀ c ∈ ({s * p, t * p, (s + t) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore (rotate F) c) :
    let T := ordinaryStrideShift CohField (w + 1) a.val
    pathEdge T (connMat fun j => headWin hHT p w s j a) (headWin hHT p w t) (headWin hHT p w (s + t)) +
        pathEdge T (connMat fun j => headWin hHrT p w s j a) (headWin hHrT p w t)
          (headWin hHrT p w (s + t)) =
      pathEdge T (connMat fun j => headWin hFT p w s j a) (headWin hFT p w t)
          (headWin hFT p w (s + t)) +
        pathEdge T (connMat fun j => headWin hFrT p w s j a) (headWin hFrT p w t)
          (headWin hFrT p w (s + t)) := by
  intro T
  have hsum := original_four_read_normalized_sum hF hH hwhole hFT hFrT hHT hHrT
  have hd := congrArg (matrixDerivativeAdd (strideWindow hs a).val) hsum
  simp only [map_add, matrix_derivative_add_apply] at hd
  simp only [pathEdge_eq_form]
  ext k l
  have h2 := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField =>
    A (strideWindow hm k) (strideWindow ht l)) hd
  simp only [Matrix.add_apply] at h2
  rw [read_entry_derivative hHT hsp hs ht hm cH a k l,
    read_entry_derivative hHrT hsp hs ht hm cHr a k l,
    read_entry_derivative hFT hsp hs ht hm cF a k l,
    read_entry_derivative hFrT hsp hs ht hm cFr a k l] at h2
  simpa only [Matrix.add_apply] using h2


/-- The self responses at one grid of the mate and its half-turn sum to those of the source, with
the initial connection `M_{Q_0 e_a}` of each read. -/
theorem cells_self_sum {F H : Diagram} {n p w g : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a : Fin (w + 1)) (ha : 0 < a.val)
    (hs : 0 * p + 0 + (w + 1) ≤ n + 1) (hg : g * p + 0 + (w + 1) ≤ n + 1)
    (cH : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore H c)
    (cHr : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore (rotate H) c)
    (cF : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore F c)
    (cFr : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore (rotate F) c) :
    let T := ordinaryStrideShift CohField (w + 1) a.val
    pathEdge T (connMat fun j => headWin hHT p w 0 j a) (headWin hHT p w g) (headWin hHT p w g) +
        pathEdge T (connMat fun j => headWin hHrT p w 0 j a) (headWin hHrT p w g)
          (headWin hHrT p w g) =
      pathEdge T (connMat fun j => headWin hFT p w 0 j a) (headWin hFT p w g) (headWin hFT p w g) +
        pathEdge T (connMat fun j => headWin hFrT p w 0 j a) (headWin hFrT p w g)
          (headWin hFrT p w g) := by
  intro T
  have hsum := original_four_read_normalized_sum hF hH hwhole hFT hFrT hHT hHrT
  have hd := congrArg (matrixDerivativeAdd (strideWindow hs a).val) hsum
  simp only [map_add, matrix_derivative_add_apply] at hd
  simp only [pathEdge_eq_form]
  ext k l
  have h2 := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField =>
    A (strideWindow hg k) (strideWindow hg l)) hd
  simp only [Matrix.add_apply] at h2
  rw [read_entry_same_index hHT hs hg cH a k l ha, read_entry_same_index hHrT hs hg cHr a k l ha,
    read_entry_same_index hFT hs hg cF a k l ha, read_entry_same_index hFrT hs hg cFr a k l ha]
    at h2
  simpa only [Matrix.add_apply] using h2

end SkewRestorationBash
