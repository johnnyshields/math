/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellZeroPairAU
import SkewRestorationBash.CentralPhysicalEnergy

/-!
# The actual adjacent AU projection

An earlier occupied ending contributes one true row across the input cut.
Under the terminal-row kernel tangent that correction vanishes only after
testing the retained columns; it is never replaced by a square cut.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

variable {n a p w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Idx" => Fin (n + 1)
local notation "Head" => Matrix Seat Seat CohField
local notation "Vec" => Seat → CohField
local notation "Whole" => Matrix Idx Idx CohField

private theorem au_multiplier_smul (s : CohField) (v : Vec) :
    balancedMarkedMultiplier (s • v) = s • balancedMarkedMultiplier v := by
  ext i j
  change Shields.toeplitzLower (columnCoefficients (s • v)) (w + 1) i j =
    (s • Shields.toeplitzLower (columnCoefficients v) (w + 1) : Head) i j
  rw [Matrix.smul_apply, Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  split_ifs
  · have h : i.val - j.val < w + 1 := (Nat.sub_le _ _).trans_lt i.isLt
    simp only [columnCoefficients, dite_eq_left h, Pi.smul_apply, smul_eq_mul]
  · simp only [smul_zero]

private theorem au_path_edge_combination (A B T T' U U' : Head) (s : CohField) :
    pathEdge T U A B - s • pathEdge T' U' A B = pathEdge (T - s • T') (U - s • U') A B := by
  simp only [pathEdge, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_sub]
  abel

private theorem au_tested_row_tensor (x r v : Vec) :
    Matrix.vecMulVec x r *ᵥ v = (r ⬝ᵥ v) • x := by
  funext i
  rw [Matrix.mulVec, dotProduct]
  change (∑ j, (x i * r j) * v j) = _
  simp only [mul_assoc, ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact mul_comm _ _

private theorem au_response_prefix (C : PhysicalCoframeCap n)
    (hP : p + (w + 1) ≤ n + 1) (b : Seat)
    (hCut : ∀ i : Idx, i.val < p → C.normalized i (strideWindow hP b) = 0) :
    let a := columnCoefficients (C.normalized *ᵥ Pi.single (strideWindow hP b) 1)
    (∀ t < p, a t = 0) ∧
      (fun i : Seat => a (p + i.val)) = C.normalized.submatrix (strideWindow hP) (strideWindow hP)
        *ᵥ Pi.single b 1 := by
  let a := columnCoefficients (C.normalized *ᵥ Pi.single (strideWindow hP b) 1)
  refine ⟨?_, ?_⟩
  · intro t ht
    have hn : t < n + 1 := by omega
    change columnCoefficients (C.normalized *ᵥ Pi.single (strideWindow hP b) 1) t = 0
    rw [columnCoefficients, dite_eq_left hn, Matrix.mulVec_single_one]
    exact hCut ⟨t, hn⟩ ht
  · funext i
    have hn : p + i.val < n + 1 := (strideWindow hP i).isLt
    change columnCoefficients (C.normalized *ᵥ Pi.single (strideWindow hP b) 1) (p + i.val) = _
    rw [columnCoefficients, dite_eq_left hn, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    rfl

set_option maxHeartbeats 1050000 in
-- The actual old row is retained in the original field before the tested-column contraction.
/-- The independent adjacent original two-raw test. The physical preceding
input may be a terminal full-cell head: its old stencil row is removed by
`ρ ⬝ᵥ v = 0`, not by assuming an unavailable left cut. The entire actual
first connection, in its original directed gauge, is kept. -/
theorem original_au_adjacent_test (C : PhysicalCoframeCap n)
    (hp : 0 < p) (hP : p + (w + 1) ≤ n + 1)
    (hA : a + (w + 1) ≤ n + 1) (hB : a + p + (w + 1) ≤ n + 1)
    (z : Idx) (hza : z.val < a) (ρ : Vec) (lam : CohField) (b : Seat) (v : Vec)
    (hv : ρ ⬝ᵥ v = 0)
    (hLeft : ∀ (i : Idx) (j : Seat), i.val < a → i ≠ z →
      C.normalized i (strideWindow hA j) = 0)
    (hOld : ∀ j : Seat, C.normalized z (strideWindow hA j) = lam * ρ j)
    (hRight : ∀ (i : Seat) (k : Idx), a + p + (w + 1) ≤ k.val →
      C.normalized (strideWindow hB i) k = 0)
    (hFirst : ∀ (u : Seat) (i : Idx), i.val < p → C.normalized i (strideWindow hP u) = 0) :
    let Q := C.normalized
    let A := Q.submatrix (strideWindow hA) (strideWindow hA)
    let B := Q.submatrix (strideWindow hB) (strideWindow hB)
    let P := Q.submatrix (strideWindow hP) (strideWindow hP)
    let T := ordinaryStrideShift CohField (w + 1) b.val -
      ρ b • ordinaryStrideShift CohField (w + 1) w
    let W := balancedMarkedMultiplier (P *ᵥ zeroPairBoundaryTangent ρ b)
    ((matrixDerivative (rawLetterDerivation (p + b.val)) Q -
        ρ b • matrixDerivative (rawLetterDerivation (p + w)) Q).submatrix
      (strideWindow hB) (strideWindow hA)) *ᵥ v = pathEdge T W A B *ᵥ v := by
  let Q := C.normalized
  let A := Q.submatrix (strideWindow hA) (strideWindow hA)
  let B := Q.submatrix (strideWindow hB) (strideWindow hB)
  let P := Q.submatrix (strideWindow hP) (strideWindow hP)
  let E (u : Seat) : Head := (matrixDerivative (rawLetterDerivation (p + u.val)) Q).submatrix
    (strideWindow hB) (strideWindow hA)
  let T (u : Seat) := ordinaryStrideShift CohField (w + 1) u.val
  let W (u : Seat) := balancedMarkedMultiplier (P *ᵥ Pi.single u 1)
  have hOne (u : Seat) : E u *ᵥ v = pathEdge (T u) (W u) A B *ᵥ v := by
    let t := strideWindow hP u
    let k : Idx := ⟨z.val + t.val, by
      change z.val + (p + u.val) < n + 1
      have := u.isLt
      omega⟩
    have ht : t ≠ 0 := by
      intro he
      have hx := congrArg Fin.val he
      change p + u.val = 0 at hx
      omega
    have h := physical_central_edge_with_earlier_row C t ht u.val rfl hA hB z k hza
      rfl hLeft hRight (hFirst u)
    let coeff := columnCoefficients (Q *ᵥ Pi.single t 1)
    let Wwhole := Shields.toeplitzLower coeff (n + 1)
    let y : Vec := fun i => Q (strideWindow hB i) k - Wwhole (strideWindow hB i) z
    change E u = pathEdge (T u) (Shields.toeplitzLower (fun r => coeff (p + r)) (w + 1)) A B +
      Matrix.vecMulVec y (fun j => Q z (strideWindow hA j)) at h
    have hPrefix := (au_response_prefix C hP u (hFirst u)).2
    have hW : Shields.toeplitzLower (fun r => coeff (p + r)) (w + 1) = W u := by
      ext i j
      change Shields.toeplitzLower (fun r => coeff (p + r)) (w + 1) i j =
        Shields.toeplitzLower (columnCoefficients (P *ᵥ Pi.single u 1)) (w + 1) i j
      rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
      split_ifs
      · let r : Seat := ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
        rw [columnCoefficients, dite_eq_left r.isLt]
        exact congrFun hPrefix r
      · rfl
    have hRow : (fun j => Q z (strideWindow hA j)) = lam • ρ := funext hOld
    rw [hW, hRow] at h
    rw [h, Matrix.add_mulVec, au_tested_row_tensor, smul_dotProduct, hv, smul_zero, zero_smul, add_zero]
  have hW : W b - ρ b • W (Fin.last w) = balancedMarkedMultiplier
      (P *ᵥ zeroPairBoundaryTangent ρ b) := by
    change balancedMarkedMultiplier (P *ᵥ Pi.single b 1) -
      ρ b • balancedMarkedMultiplier (P *ᵥ Pi.single (Fin.last w) 1) = _
    rw [zeroPairBoundaryTangent, Matrix.mulVec_sub, Matrix.mulVec_smul, map_sub, au_multiplier_smul]
  have he : (E b - ρ b • E (Fin.last w)) *ᵥ v =
      pathEdge (T b - ρ b • T (Fin.last w)) (W b - ρ b • W (Fin.last w)) A B *ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hOne b, hOne (Fin.last w), ← Matrix.smul_mulVec,
      ← Matrix.sub_mulVec, au_path_edge_combination]
  rw [hW] at he
  change ((matrixDerivative (rawLetterDerivation (p + b.val)) Q -
        ρ b • matrixDerivative (rawLetterDerivation (p + w)) Q).submatrix
      (strideWindow hB) (strideWindow hA)) *ᵥ v = _
  exact he

end

end SkewRestorationBash
