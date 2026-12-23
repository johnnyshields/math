/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import SkewRestorationBash.GlobalWholeQ
import SkewRestorationBash.OrdinaryStrideProjection

/-!
# Actual central blocks and paired physical tests

The two genuine upper rectangles at a cut are zero only when supplied by a
physical cut. The complementary lower rectangles are never discarded. For a
central interval inside a child, first retain the entire closed child, including
its terminal input. The pole disappears from the central diagonal only when
its actual normalized output column vanishes there (`a27local:all-central-pairs`).
The paired derivative is taken in the original field before any projection.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Windows

variable {K : Type*} [CommRing K] {N a d : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) K

/-- The upper rectangle of the actual matrix at a physical cut. Entries below
the cut, including crossings from earlier inputs to later outputs, are unrestricted. -/
def CentralUpperCut (A : Mat) (b : ℕ) : Prop :=
  ∀ i j : Fin N, i.val < b → b ≤ j.val → A i j = 0

private theorem cut_of_lower (A : Mat) (hA : A.IsLowerTriangular) (b : ℕ) :
    CentralUpperCut A b := by
  intro i j hi hj
  exact hA (show i < j from hi.trans_le hj)

private theorem central_cut_mul (A B : Mat) (b : ℕ)
    (hA : CentralUpperCut A b) (hB : CentralUpperCut B b) : CentralUpperCut (A * B) b := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k.val < b
  · rw [hB k j hk hj, mul_zero]
  · rw [hA i k hi (Nat.le_of_not_gt hk), zero_mul]

private def centralInterval (a d : ℕ) (i : Fin N) : Prop := a ≤ i.val ∧ i.val < a + d

private def centralWindowEquiv (h : a + d ≤ N) : Fin d ≃ {i : Fin N // centralInterval a d i} where
  toFun i := ⟨strideWindow h i, by
    change a ≤ a + i.val ∧ a + i.val < a + d
    exact ⟨Nat.le_add_right a i.val, Nat.add_lt_add_left i.isLt a⟩⟩
  invFun i := ⟨i.val.val - a, by
    have hlo : a ≤ i.val.val := i.property.1
    have hhi : i.val.val < a + d := i.property.2
    omega⟩
  left_inv i := by
    apply Fin.ext
    change a + i.val - a = i.val
    omega
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have hi := i.property.1
    change a ≤ i.val.val at hi
    change a + (i.val.val - a) = i.val.val
    omega

private theorem central_window_mul (A B : Mat) (h : a + d ≤ N)
    (hA : CentralUpperCut A (a + d)) (hB : CentralUpperCut B a) :
    (A * B).submatrix (strideWindow h) (strideWindow h) =
      A.submatrix (strideWindow h) (strideWindow h) *
        B.submatrix (strideWindow h) (strideWindow h) := by
  classical
  let p : Fin N → Prop := centralInterval a d
  have hz : A.toBlock p (fun k => ¬p k) * B.toBlock (fun k => ¬p k) p = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hi : i.val.val < a + d := i.property.2
    have hj : a ≤ j.val.val := j.property.1
    have hk : ¬(a ≤ k.val.val ∧ k.val.val < a + d) := k.property
    change A i.val k.val * B k.val j.val = 0
    by_cases he : k.val.val < a
    · rw [hB k.val j.val he hj, mul_zero]
    · have hlate : a + d ≤ k.val.val := by omega
      rw [hA i.val k.val hi hlate, zero_mul]
  have hblock : (A * B).toBlock p p = A.toBlock p p * B.toBlock p p := by
    rw [Matrix.toBlock_mul_eq_add p p p A B, hz, add_zero]
  let e : Fin d ≃ {i : Fin N // p i} := centralWindowEquiv h
  have he := congrArg (fun M : Matrix {i : Fin N // p i} {i : Fin N // p i} K =>
    M.submatrix e e) hblock
  rw [← Matrix.submatrix_mul_equiv (A.toBlock p p) (B.toBlock p p) e e e] at he
  exact he

private theorem lower_on_window (A : Mat) (hA : A.IsLowerTriangular) (h : a + d ≤ N) :
    (A.submatrix (strideWindow h) (strideWindow h)).IsLowerTriangular := by
  intro i j hij
  apply hA
  change a + i.val < a + j.val
  exact Nat.add_lt_add_left hij a

/-- The central diagonal of a conjugated proper inverse at two true cuts.
The restricted multipliers are taken from the original creation gauge. -/
theorem central_block_conjugation (U P V : Mat) (h : a + d ≤ N)
    (hU : U.IsLowerTriangular) (hV : V.IsLowerTriangular)
    (hleft : CentralUpperCut P a) (hright : CentralUpperCut P (a + d)) :
    (U * P * V).submatrix (strideWindow h) (strideWindow h) =
      U.submatrix (strideWindow h) (strideWindow h) *
        P.submatrix (strideWindow h) (strideWindow h) *
        V.submatrix (strideWindow h) (strideWindow h) := by
  rw [central_window_mul (U * P) V h
    (central_cut_mul U P (a + d) (cut_of_lower U hU (a + d)) hright)
    (cut_of_lower V hV a), central_window_mul U P h (cut_of_lower U hU (a + d)) hleft]

/-- On the central portion of a retained full child, the bordered term may be
removed only after its normalized output is known to vanish on that interval.
The input vector, including its actual terminal seat, remains unrestricted. -/
theorem central_block_conjugation_bordered (U P V : Mat) (h : a + d ≤ N)
    (scalar : K) (out input : Fin N → K) (hU : U.IsLowerTriangular) (hV : V.IsLowerTriangular)
    (hleft : CentralUpperCut P a) (hright : CentralUpperCut P (a + d))
    (hout : ∀ i : Fin d, (U *ᵥ out) (strideWindow h i) = 0) :
    (U * (P - scalar • Matrix.vecMulVec out input) * V).submatrix
        (strideWindow h) (strideWindow h) =
      U.submatrix (strideWindow h) (strideWindow h) *
        P.submatrix (strideWindow h) (strideWindow h) *
        V.submatrix (strideWindow h) (strideWindow h) := by
  have hz : (U * (scalar • Matrix.vecMulVec out input) * V).submatrix
      (strideWindow h) (strideWindow h) = 0 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      hout, zero_mul, smul_zero, Matrix.zero_apply]
  have hmain := central_block_conjugation U P V h hU hV hleft hright
  rw [Matrix.mul_sub, Matrix.sub_mul]
  apply Matrix.ext
  intro i j
  have hp := congrArg (fun A : Matrix (Fin d) (Fin d) K => A i j) hmain
  have hzero := congrArg (fun A : Matrix (Fin d) (Fin d) K => A i j) hz
  simp only [Matrix.submatrix_apply, Matrix.zero_apply] at hp hzero
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, hzero, sub_zero]
  exact hp

/-- First restrict the whole conjugation to a full child using two outer cuts.
Then use the child's own proper square cuts and its normalized pole output.
This does not replace a full connected child by a proper inverse off the central block. -/
theorem central_block_inside_full_child {c S a d : ℕ}
    (U P V : Mat) (hc : c + S ≤ N) (hw : a + d ≤ S)
    (R : Matrix (Fin S) (Fin S) K) (scalar : K) (out input : Fin S → K)
    (hU : U.IsLowerTriangular) (hV : V.IsLowerTriangular)
    (hchildLo : CentralUpperCut P c) (hchildHi : CentralUpperCut P (c + S))
    (hborder : P.submatrix (strideWindow hc) (strideWindow hc) =
      R - scalar • Matrix.vecMulVec out input)
    (hlo : CentralUpperCut R a) (hhi : CentralUpperCut R (a + d))
    (hout : ∀ i : Fin d,
      (U.submatrix (strideWindow hc) (strideWindow hc) *ᵥ out) (strideWindow hw i) = 0) :
    (U * P * V).submatrix (strideWindow hc ∘ strideWindow hw)
        (strideWindow hc ∘ strideWindow hw) =
      U.submatrix (strideWindow hc ∘ strideWindow hw) (strideWindow hc ∘ strideWindow hw) *
        R.submatrix (strideWindow hw) (strideWindow hw) *
        V.submatrix (strideWindow hc ∘ strideWindow hw) (strideWindow hc ∘ strideWindow hw) := by
  have hc' := central_block_conjugation U P V hc hU hV hchildLo hchildHi
  rw [hborder] at hc'
  have he := congrArg
    (fun A => A.submatrix (strideWindow hw) (strideWindow hw)) hc'
  rw [central_block_conjugation_bordered _ R _ hw scalar out input
    (lower_on_window U hU hc) (lower_on_window V hV hc) hlo hhi hout] at he
  simpa only [Matrix.submatrix_submatrix] using he

end Windows

open SkewGluing

noncomputable local instance (priority := 1100) centralPhysicalEnergyIntModule
    {K : Type*} [CommRing K] [Algebra ℤ K] : Module ℤ K := Algebra.toModule

section Whole

variable {n r s a d : ℕ}
local notation "Top" => ((n + 1 : ℕ) : ℤ)
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) CohField

/-- The two reflected central seats occupy conjugate absolute positions. No order
of actual high cells is used in this coordinate identity. -/
theorem reflected_central_coordinates (M p w d j j' i i' : ℕ)
    (hM : M = j + j' + 1) (hp : p = w + d + 1) (hd : d = i + i' + 1) :
    (j * p + (w + 1) + i) + (j' * p + (w + 1) + i') = M * p + w := by
  rw [hM, hp, hd]
  ring

/-- Restrict the original exact equality to the two actual inward central blocks.
The same physical coordinates in the other reading are the reflected partner,
not an independently chosen lower block. -/
theorem whole_paired_central_diagonal (F : Profile r) (A : Profile s)
    (hF : F.xi 0 = Top) (hA : A.xi 0 = Top) (hs : F.schur = A.schur) (h : a + d ≤ n + 1) :
    (wholePhysicalCoframeCap A hA).normalized.submatrix (strideWindow h) (strideWindow h) +
        (wholePhysicalCoframeCap A.rotate ((profile_rotate_top A).trans hA)).normalized.submatrix
          (strideWindow h) (strideWindow h) =
      (wholePhysicalCoframeCap F hF).normalized.submatrix (strideWindow h) (strideWindow h) +
        (wholePhysicalCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized.submatrix
          (strideWindow h) (strideWindow h) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply, Matrix.submatrix_apply]
  simpa only [Matrix.add_apply] using
    congrArg (fun Q : Mat => Q (strideWindow h i) (strideWindow h j))
      (whole_global_normalized_sum F A hF hA hs).symm

/-- At every paid central window, the actual local inverse descriptions and the
paid native source sum imply the precise paired central equation. The three
receipts distinguish physical diagonal restriction from source synchronization. -/
theorem central_pair_of_diagonal_receipts (F : Profile r) (A : Profile s)
    (hF : F.xi 0 = Top) (hA : A.xi 0 = Top) (hs : F.schur = A.schur) (h : a + d ≤ n + 1)
    (L R Lnative Rnative : Matrix (Fin d) (Fin d) CohField)
    (hL : (wholePhysicalCoframeCap A hA).normalized.submatrix (strideWindow h) (strideWindow h) = L)
    (hR : (wholePhysicalCoframeCap A.rotate ((profile_rotate_top A).trans hA)).normalized.submatrix
      (strideWindow h) (strideWindow h) = R)
    (hNative :
      (wholePhysicalCoframeCap F hF).normalized.submatrix (strideWindow h) (strideWindow h) +
        (wholePhysicalCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized.submatrix
          (strideWindow h) (strideWindow h) = Lnative + Rnative) : L + R = Lnative + Rnative := by
  have hp := whole_paired_central_diagonal F A hF hA hs h
  rwa [hL, hR, hNative] at hp

/-- First differentiate the original complete equality at the one tied positive
raw, then restrict its output and input. The projected derivative has not yet
been reduced to a local product: it can still contain the high-input path. -/
theorem whole_paired_central_raw_derivative_eq {b : ℕ} (F : Profile r) (A : Profile s)
    (hF : F.xi 0 = Top) (hA : A.xi 0 = Top) (hs : F.schur = A.schur)
    (ha : a + d ≤ n + 1) (hb : b + d ≤ n + 1) (t : {u : Fin (n + 1) // u ≠ 0}) :
    let dQ := matrixDerivative (rawLetterDerivation t.val.val)
    let QF := (wholePhysicalCoframeCap F hF).normalized
    let QF' := (wholePhysicalCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized
    let QA := (wholePhysicalCoframeCap A hA).normalized
    let QA' := (wholePhysicalCoframeCap A.rotate ((profile_rotate_top A).trans hA)).normalized
    (dQ QA).submatrix (strideWindow hb) (strideWindow ha) +
        (dQ QA').submatrix (strideWindow hb) (strideWindow ha) =
      (dQ QF).submatrix (strideWindow hb) (strideWindow ha) +
        (dQ QF').submatrix (strideWindow hb) (strideWindow ha) := by
  dsimp only
  have hd := congrArg (matrixDerivativeAdd t.val.val)
    (whole_global_normalized_sum F A hF hA hs).symm
  simp only [map_add, matrix_derivative_add_apply] at hd
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply, Matrix.submatrix_apply]
  simpa only [Matrix.add_apply] using
    congrArg (fun Q : Mat => Q (strideWindow hb i) (strideWindow ha j)) hd

/-- On a genuinely separated central interval the diagonal restriction uses the
existing ambient inverse and the two original creation multipliers. -/
theorem cap_central_diagonal_of_cuts (C : PhysicalCoframeCap n) (h : a + d ≤ n + 1)
    (hleft : CentralUpperCut C.negativeInverse a)
    (hright : CentralUpperCut C.negativeInverse (a + d)) :
    C.normalized.submatrix (strideWindow h) (strideWindow h) =
      (↑C.gauge⁻¹ : Mat).submatrix (strideWindow h) (strideWindow h) *
        C.negativeInverse.submatrix (strideWindow h) (strideWindow h) *
        (C.gauge : Mat).submatrix (strideWindow h) (strideWindow h) := by
  have hlower (u : ℕ → CohField) : (Shields.toeplitzLower u (n + 1)).IsLowerTriangular := by
    intro i j hij
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show i.val < j.val from hij))]
  exact central_block_conjugation (↑C.gauge⁻¹ : Mat) C.negativeInverse (C.gauge : Mat)
    h (hlower (Shields.recipCoeff C.coefficients)) (hlower C.coefficients) hleft hright

/-- A trace test of the paired original projected derivative. The test can be
the native shift used by `PathEnergy`; no high-input term is erased by taking it. -/
theorem whole_paired_central_raw_trace_eq {b : ℕ} (F : Profile r) (A : Profile s)
    (hF : F.xi 0 = Top) (hA : A.xi 0 = Top) (hs : F.schur = A.schur)
    (ha : a + d ≤ n + 1) (hb : b + d ≤ n + 1) (t : {u : Fin (n + 1) // u ≠ 0})
    (S : Matrix (Fin d) (Fin d) CohField) :
    let dQ := matrixDerivative (rawLetterDerivation t.val.val)
    let test (Q : Mat) := Matrix.trace (S * (dQ Q).submatrix (strideWindow hb) (strideWindow ha))
    test (wholePhysicalCoframeCap A hA).normalized +
        test (wholePhysicalCoframeCap A.rotate ((profile_rotate_top A).trans hA)).normalized =
      test (wholePhysicalCoframeCap F hF).normalized +
        test (wholePhysicalCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized := by
  dsimp only
  have h := congrArg (fun D : Matrix (Fin d) (Fin d) CohField => Matrix.trace (S * D))
    (whole_paired_central_raw_derivative_eq F A hF hA hs ha hb t)
  simpa only [Matrix.mul_add, Matrix.trace_add] using h

/-- The same-index test is the `PathEnergy` self term once the physical
projection is paid and the actual connection commutes with the testing shift. -/
theorem central_same_index_path_trace (S T W A D : Matrix (Fin d) (Fin d) CohField)
    (hproj : D = pathEdge T W A A) (hSW : Commute S W) :
    Matrix.trace (S * D) = tracePair S T A A := by
  rw [hproj, trace_pathEdge S T W A A hSW]
  simp

end Whole

section ExceptionalRow

variable {K : Type*} [CommRing K] {N a d ell : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) K

private theorem row_tensor_restrict_zero {I J : Type*} (e : I → Fin N) (f : J → Fin N)
    (c : Fin N) (ρ : Fin N → K) (he : ∀ i, e i ≠ c) :
    (Matrix.vecMulVec (Pi.single c 1) ρ).submatrix e f = 0 := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.vecMulVec_apply, Pi.single_eq_of_ne (he i),
    zero_mul, Matrix.zero_apply]

private theorem row_tensor_mul_restrict_zero {I J : Type*} (e : I → Fin N) (f : J → Fin N)
    (c : Fin N) (ρ : Fin N → K) (A : Mat) (he : ∀ i, e i ≠ c) :
    (Matrix.vecMulVec (Pi.single c 1) ρ * A).submatrix e f = 0 := by
  rw [Matrix.vecMulVec_mul]
  exact row_tensor_restrict_zero e f c _ he

/-- Exact adjacent projection with one real earlier output row. The masked
matrix is only an intermediate algebraic expression. The driver and the
incoming shifted column in the correction are those of the original `Q`. -/
theorem central_edge_with_earlier_row (Q : Mat) (coeff : ℕ → K) (q : ℕ)
    (ha : a + d ≤ N) (hb : a + ell + d ≤ N) (c : Fin N) (hc : c.val < a)
    (hleft : ∀ (k : Fin N) (j : Fin d), k.val < a → k ≠ c → Q k (strideWindow ha j) = 0)
    (hright : ∀ (i : Fin d) (k : Fin N), a + ell + d ≤ k.val → Q (strideWindow hb i) k = 0)
    (hcoeff : ∀ r < ell, coeff r = 0) :
    let T := ordinaryStrideShift K N (ell + q)
    let W := Shields.toeplitzLower coeff N
    (pathEdge T W Q Q).submatrix (strideWindow hb) (strideWindow ha) =
      pathEdge (ordinaryStrideShift K d q) (Shields.toeplitzLower (fun r => coeff (ell + r)) d)
        (Q.submatrix (strideWindow ha) (strideWindow ha))
        (Q.submatrix (strideWindow hb) (strideWindow hb)) +
      Matrix.vecMulVec (((Q * T - W) *ᵥ Pi.single c 1) ∘ strideWindow hb)
        (fun j => Q c (strideWindow ha j)) := by
  let T := ordinaryStrideShift K N (ell + q)
  let W := Shields.toeplitzLower coeff N
  let ρ : Fin N → K := Q c
  let e : Fin N → K := Pi.single c 1
  let X := Matrix.vecMulVec e ρ
  let Q' := Q - X
  have hane (i : Fin d) : strideWindow ha i ≠ c := by
    intro he
    have hv := congrArg Fin.val he
    change a + i.val = c.val at hv
    omega
  have hbne (i : Fin d) : strideWindow hb i ≠ c := by
    intro he
    have hv := congrArg Fin.val he
    change a + ell + i.val = c.val at hv
    omega
  have hleft' (i : Fin N) (j : Fin d) (hi : i.val < a) :
      Q' i (strideWindow ha j) = 0 := by
    change Q i (strideWindow ha j) - e i * Q c (strideWindow ha j) = 0
    by_cases he : i = c
    · subst i
      simp [e]
    · simp only [e, Pi.single_eq_of_ne he, hleft i j hi he, zero_mul, sub_zero]
  have hright' (i : Fin d) (j : Fin N) (hj : a + ell + d ≤ j.val) :
      Q' (strideWindow hb i) j = 0 := by
    change Q (strideWindow hb i) j - e (strideWindow hb i) * Q c j = 0
    simp only [e, Pi.single_eq_of_ne (hbne i), hright i j hj, zero_mul, sub_zero]
  have hdiagA : Q'.submatrix (strideWindow ha) (strideWindow ha) =
      Q.submatrix (strideWindow ha) (strideWindow ha) := by
    apply Matrix.ext
    intro i j
    change Q (strideWindow ha i) (strideWindow ha j) -
      e (strideWindow ha i) * Q c (strideWindow ha j) = _
    simp only [e, Pi.single_eq_of_ne (hane i), zero_mul, sub_zero, Matrix.submatrix_apply]
  have hdiagB : Q'.submatrix (strideWindow hb) (strideWindow hb) =
      Q.submatrix (strideWindow hb) (strideWindow hb) := by
    apply Matrix.ext
    intro i j
    change Q (strideWindow hb i) (strideWindow hb j) -
      e (strideWindow hb i) * Q c (strideWindow hb j) = _
    simp only [e, Pi.single_eq_of_ne (hbne i), zero_mul, sub_zero, Matrix.submatrix_apply]
  have hlocal : (pathEdge T W Q' Q').submatrix (strideWindow hb) (strideWindow ha) =
      pathEdge (ordinaryStrideShift K d q) (Shields.toeplitzLower (fun r => coeff (ell + r)) d)
        (Q.submatrix (strideWindow ha) (strideWindow ha))
        (Q.submatrix (strideWindow hb) (strideWindow hb)) := by
    rw [← hdiagA, ← hdiagB]
    exact ordinary_stride_project Q' coeff q ha hb hleft' hright' hcoeff
  have hz₁ : (X * T * Q').submatrix (strideWindow hb) (strideWindow ha) = 0 := by
    rw [Matrix.mul_assoc]
    exact row_tensor_mul_restrict_zero _ _ c ρ _ hbne
  have hz₂ : (X * W).submatrix (strideWindow hb) (strideWindow ha) = 0 :=
    row_tensor_mul_restrict_zero _ _ c ρ _ hbne
  have hsum : pathEdge T W Q Q =
      pathEdge T W Q' Q' + (Q * T - W) * X + (X * T * Q' + X * W) := by
    simp only [pathEdge, Q']
    noncomm_ring
  have hcross : ((Q * T - W) * X).submatrix (strideWindow hb) (strideWindow ha) =
      Matrix.vecMulVec (((Q * T - W) *ᵥ Pi.single c 1) ∘ strideWindow hb)
        (fun j => Q c (strideWindow ha j)) := by
    change ((Q * T - W) * Matrix.vecMulVec (Pi.single c 1) ρ).submatrix
      (strideWindow hb) (strideWindow ha) = _
    rw [Matrix.mul_vecMulVec]
    apply Matrix.ext
    intro i j
    simp only [Matrix.submatrix_apply, Matrix.vecMulVec_apply, Function.comp_apply, ρ]
  dsimp only
  change (pathEdge T W Q Q).submatrix (strideWindow hb) (strideWindow ha) = _
  rw [hsum]
  apply Matrix.ext
  intro i j
  have hl := congrArg (fun A : Matrix (Fin d) (Fin d) K => A i j) hlocal
  have hx := congrArg (fun A : Matrix (Fin d) (Fin d) K => A i j) hcross
  have hz₁' := congrArg (fun A : Matrix (Fin d) (Fin d) K => A i j) hz₁
  have hz₂' := congrArg (fun A : Matrix (Fin d) (Fin d) K => A i j) hz₂
  simp only [Matrix.submatrix_apply, Matrix.zero_apply] at hl hx hz₁' hz₂'
  simp only [Matrix.submatrix_apply, Matrix.add_apply, hz₁', hz₂', add_zero, hl, hx]
  rfl

/-- The correction reads the actual input column at `c + lag` and the actual
moving connection column at `c`. The former can be a terminal-head input. -/
theorem central_extra_path_column (Q W : Mat) (lag : ℕ) (c u : Fin N)
    (hu : u.val = c.val + lag) :
    (Q * ordinaryStrideShift K N lag - W) *ᵥ Pi.single c 1 = fun i => Q i u - W i c := by
  let ec : Fin N → K := Pi.single c 1
  let eu : Fin N → K := Pi.single u 1
  have hT : ordinaryStrideShift K N lag *ᵥ ec = eu := by
    change ordinaryStrideShift K N lag *ᵥ Pi.single c 1 = eu
    rw [Matrix.mulVec_single_one]
    funext i
    change (if i.val = c.val + lag then (1 : K) else 0) = eu i
    by_cases he : i = u
    · subst i
      simp only [eu, ite_eq_left hu, Pi.single_eq_same]
    · have hv : i.val ≠ c.val + lag := fun h => he (Fin.ext (h.trans hu.symm))
      simp only [eu, ite_eq_right hv, Pi.single_eq_of_ne he]
  change (Q * ordinaryStrideShift K N lag - W) *ᵥ ec = _
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hT]
  change Q *ᵥ Pi.single u 1 - W *ᵥ Pi.single c 1 = _
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  rfl

end ExceptionalRow

section PhysicalExceptionalRow

/-- The exact original-field central-stride derivative when the earlier cut has
one occupied exceptional output row. Its correction uses the real shifted
input, which may be outside either retained central window. -/
theorem physical_central_edge_with_earlier_row {n a d ell : ℕ}
    (C : PhysicalCoframeCap n) (t : Fin (n + 1)) (ht : t ≠ 0) (q : ℕ)
    (htlag : t.val = ell + q) (ha : a + d ≤ n + 1) (hb : a + ell + d ≤ n + 1)
    (c u : Fin (n + 1)) (hc : c.val < a) (hu : u.val = c.val + t.val)
    (hleft : ∀ (k : Fin (n + 1)) (j : Fin d), k.val < a → k ≠ c →
      C.normalized k (strideWindow ha j) = 0)
    (hright : ∀ (i : Fin d) (k : Fin (n + 1)), a + ell + d ≤ k.val →
      C.normalized (strideWindow hb i) k = 0)
    (hcut : ∀ i : Fin (n + 1), i.val < ell → C.normalized i t = 0) :
    let Q := C.normalized
    let coeff := columnCoefficients (Q *ᵥ Pi.single t 1)
    let W := Shields.toeplitzLower coeff (n + 1)
    (matrixDerivative (rawLetterDerivation t.val) Q).submatrix (strideWindow hb) (strideWindow ha) =
      pathEdge (ordinaryStrideShift CohField d q)
        (Shields.toeplitzLower (fun r => coeff (ell + r)) d)
        (Q.submatrix (strideWindow ha) (strideWindow ha))
        (Q.submatrix (strideWindow hb) (strideWindow hb)) +
      Matrix.vecMulVec (fun i => Q (strideWindow hb i) u - W (strideWindow hb i) c)
        (fun j => Q c (strideWindow ha j)) := by
  let Q := C.normalized
  let coeff := columnCoefficients (Q *ᵥ Pi.single t 1)
  let W := Shields.toeplitzLower coeff (n + 1)
  have hshift : physicalShift (n + 1) t.val = ordinaryStrideShift CohField (n + 1) t.val := by
    apply Matrix.ext
    intro i j
    exact physical_shift_apply t.val i j
  have hD : matrixDerivative (rawLetterDerivation t.val) Q =
      pathEdge (ordinaryStrideShift CohField (n + 1) (ell + q)) W Q Q := by
    change matrixDerivative (rawLetterDerivation t.val) C.normalized = _
    rw [(physical_cap_identities C t ht).1, shift_defect_eq, column_multiplier_apply,
      hshift, ← htlag]
    simp only [pathEdge, W, coeff, Q, truncatedMonomial]
    abel
  have hzero : ∀ r < ell, coeff r = 0 := ordinary_stride_driver_prefix Q t hcut
  have hproj := central_edge_with_earlier_row Q coeff q ha hb c hc hleft hright hzero
  have hu' : u.val = c.val + (ell + q) := hu.trans (congrArg (fun k => c.val + k) htlag)
  have hcolumn := central_extra_path_column Q W (ell + q) c u hu'
  dsimp only
  rw [hD]
  exact hproj.trans (by rw [hcolumn]; rfl)

end PhysicalExceptionalRow

end SkewRestorationBash
