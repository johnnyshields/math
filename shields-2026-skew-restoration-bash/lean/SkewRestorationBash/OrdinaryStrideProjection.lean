/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.BiasObservation
import SkewRestorationBash.NativeHeadGradient
import SkewRestorationBash.PathEnergy

/-!
# Ordinary private stride projection and trace

In `rs:cap-log-gradients`, the true input-left and output-right cuts bound the
middle indices of a physical stride. The connection uses its actual shifted
column. In each direction, the common ordered block partition cancels the
quadratic trace at a positive offset once the positive blocks are stationary.
The paired original and same-index observations are distinct hypotheses.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

section Projection

variable {R : Type*} [CommRing R]

/-- The finite lower shift by a possibly out-of-range raw index. -/
def ordinaryStrideShift (R : Type*) [Zero R] [One R] (N q : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => if i.val = j.val + q then 1 else 0

/-- A shift outside the private width is identically zero; no private index is introduced. -/
theorem ordinary_stride_shift_eq_zero {d q : ℕ} (h : d ≤ q) :
    ordinaryStrideShift R d q = 0 := by
  apply Matrix.ext
  intro i j
  have hn : i.val ≠ j.val + q := by have := i.isLt; omega
  simp [ordinaryStrideShift, hn]

/-- The actual length-`d` closed-open physical window starting at `a`. -/
def strideWindow {N a d : ℕ} (h : a + d ≤ N) (i : Fin d) : Fin N :=
  ⟨a + i.val, (Nat.add_lt_add_left i.isLt a).trans_le h⟩

private theorem stride_window_sum {N a d : ℕ} (h : a + d ≤ N) (f : Fin N → R)
    (hz : ∀ i, i.val < a ∨ a + d ≤ i.val → f i = 0) :
    (∑ i, f i) = ∑ j : Fin d, f (strideWindow h j) := by
  have hinj : Function.Injective (strideWindow h) := by
    intro i j hij
    apply Fin.ext
    have he := congrArg Fin.val hij
    change a + i.val = a + j.val at he
    omega
  calc
    _ = ∑ i ∈ (Finset.univ : Finset (Fin d)).image (strideWindow h), f i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hz i ?_
      by_contra hn
      have hx : i.val - a < d := by omega
      apply hi
      refine Finset.mem_image.mpr ⟨⟨i.val - a, hx⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      change a + (i.val - a) = i.val
      omega
    _ = _ := Finset.sum_image hinj.injOn

variable {N a d ell : ℕ}
local notation "GMat" => Matrix (Fin N) (Fin N) R
local notation "LMat" => Matrix (Fin d) (Fin d) R

private theorem stride_project_quadratic (Q S : GMat) (ha : a + d ≤ N) (hb : a + ell + d ≤ N)
    (hLeft : ∀ (k : Fin N) (j : Fin d), k.val < a → Q k (strideWindow ha j) = 0)
    (hRight : ∀ (i : Fin d) (k : Fin N), a + ell + d ≤ k.val → Q (strideWindow hb i) k = 0)
    (hShift : ∀ i j : Fin N, i.val < j.val + ell → S i j = 0) :
    (Q * S * Q).submatrix (strideWindow hb) (strideWindow ha) =
      Q.submatrix (strideWindow hb) (strideWindow hb) *
        S.submatrix (strideWindow hb) (strideWindow ha) *
        Q.submatrix (strideWindow ha) (strideWindow ha) := by
  apply Matrix.ext
  intro i j
  calc
    _ = ∑ x : Fin N, ∑ y : Fin N,
        Q (strideWindow hb i) x * S x y * Q y (strideWindow ha j) := by
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ x : Fin d, ∑ y : Fin N,
        Q (strideWindow hb i) (strideWindow hb x) * S (strideWindow hb x) y *
          Q y (strideWindow ha j) := by
      apply stride_window_sum hb
      intro x hx
      refine Finset.sum_eq_zero fun y _ => ?_
      rcases hx with hx | hx
      · by_cases hy : y.val < a
        · rw [hLeft y j hy, mul_zero]
        · rw [hShift x y (by omega), mul_zero, zero_mul]
      · rw [hRight i x hx, zero_mul, zero_mul]
    _ = ∑ x : Fin d, ∑ y : Fin d,
        Q (strideWindow hb i) (strideWindow hb x) * S (strideWindow hb x) (strideWindow ha y) *
          Q (strideWindow ha y) (strideWindow ha j) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      apply stride_window_sum ha
      intro y hy
      rcases hy with hy | hy
      · rw [hLeft y j hy, mul_zero]
      · have hx : (strideWindow hb x).val < y.val + ell := by
          change a + ell + x.val < y.val + ell
          have := x.isLt
          omega
        rw [hShift _ _ hx, mul_zero, zero_mul]
    _ = _ := by
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_mul]
      exact Finset.sum_comm

private theorem stride_project_connections (Q W : GMat) (ha : a + d ≤ N)
    (hb : a + ell + d ≤ N)
    (hLeft : ∀ (k : Fin N) (j : Fin d), k.val < a → Q k (strideWindow ha j) = 0)
    (hRight : ∀ (i : Fin d) (k : Fin N), a + ell + d ≤ k.val → Q (strideWindow hb i) k = 0)
    (hShift : ∀ i j : Fin N, i.val < j.val + ell → W i j = 0) :
    (Q * W).submatrix (strideWindow hb) (strideWindow ha) =
        Q.submatrix (strideWindow hb) (strideWindow hb) *
          W.submatrix (strideWindow hb) (strideWindow ha) ∧
      (W * Q).submatrix (strideWindow hb) (strideWindow ha) =
        W.submatrix (strideWindow hb) (strideWindow ha) *
          Q.submatrix (strideWindow ha) (strideWindow ha) := by
  constructor
  · apply Matrix.ext
    intro i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    apply stride_window_sum hb
    intro k hk
    rcases hk with hk | hk
    · have he : k.val < (strideWindow ha j).val + ell := by
        change k.val < a + j.val + ell
        omega
      rw [hShift _ _ he, mul_zero]
    · rw [hRight i k hk, zero_mul]
  · apply Matrix.ext
    intro i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    apply stride_window_sum ha
    intro k hk
    rcases hk with hk | hk
    · rw [hLeft k j hk, mul_zero]
    · have he : (strideWindow hb i).val < k.val + ell := by
        change a + ell + i.val < k.val + ell
        have := i.isLt
        omega
      rw [hShift _ _ he, zero_mul]

/-- Restricting the physical shift to two windows at distance `ell` leaves precisely
its residual shift. This also holds when the residual shift is outside the window. -/
theorem ordinary_stride_shift_project (ha : a + d ≤ N) (hb : a + ell + d ≤ N) (q : ℕ) :
    (ordinaryStrideShift R N (ell + q)).submatrix (strideWindow hb) (strideWindow ha) =
      ordinaryStrideShift R d q := by
  apply Matrix.ext
  intro i j
  have he : (strideWindow hb i).val = (strideWindow ha j).val + (ell + q) ↔
      i.val = j.val + q := by
    change a + ell + i.val = a + j.val + (ell + q) ↔ _
    omega
  simp only [Matrix.submatrix_apply, ordinaryStrideShift, Matrix.of_apply, he]

/-- The first relevant band of the actual global connection, with all lower
coefficients excluded by the cut before the driver. -/
theorem ordinary_stride_connection_project (coeff : ℕ → R)
    (ha : a + d ≤ N) (hb : a + ell + d ≤ N) (hcoeff : ∀ r < ell, coeff r = 0) :
    (Shields.toeplitzLower coeff N).submatrix (strideWindow hb) (strideWindow ha) =
      Shields.toeplitzLower (fun r => coeff (ell + r)) d := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, Shields.toeplitzLower_apply]
  change (if a + j.val ≤ a + ell + i.val then
    coeff ((a + ell + i.val) - (a + j.val)) else 0) = _
  by_cases h : j.val ≤ i.val
  · have he : (a + ell + i.val) - (a + j.val) = ell + (i.val - j.val) := by omega
    rw [ite_eq_left h, ite_eq_left (by omega : a + j.val ≤ a + ell + i.val), he]
  · rw [ite_eq_right h]
    by_cases hs : a + j.val ≤ a + ell + i.val
    · rw [ite_eq_left hs, hcoeff _ (by omega)]
    · rw [ite_eq_right hs]

/-- Exact projection at a genuine separated private edge. The full physical input-left
and output-right cuts are hypotheses. The connection's low zero prefix is required
separately; there is no assertion that `Q` is block diagonal. -/
theorem ordinary_stride_project (Q : GMat) (coeff : ℕ → R) (q : ℕ)
    (ha : a + d ≤ N) (hb : a + ell + d ≤ N)
    (hLeft : ∀ (k : Fin N) (j : Fin d), k.val < a → Q k (strideWindow ha j) = 0)
    (hRight : ∀ (i : Fin d) (k : Fin N), a + ell + d ≤ k.val → Q (strideWindow hb i) k = 0)
    (hcoeff : ∀ r < ell, coeff r = 0) :
    (Q * ordinaryStrideShift R N (ell + q) * Q + Q * Shields.toeplitzLower coeff N -
        Shields.toeplitzLower coeff N * Q).submatrix (strideWindow hb) (strideWindow ha) =
      pathEdge (ordinaryStrideShift R d q) (Shields.toeplitzLower (fun r => coeff (ell + r)) d)
        (Q.submatrix (strideWindow ha) (strideWindow ha))
        (Q.submatrix (strideWindow hb) (strideWindow hb)) := by
  have hS (i j : Fin N) (h : i.val < j.val + ell) : ordinaryStrideShift R N (ell + q) i j = 0 := by
    have he : i.val ≠ j.val + (ell + q) := by omega
    simp [ordinaryStrideShift, he]
  have hW (i j : Fin N) (h : i.val < j.val + ell) : Shields.toeplitzLower coeff N i j = 0 := by
    rw [Shields.toeplitzLower_apply]
    by_cases he : j.val ≤ i.val
    · rw [ite_eq_left he, hcoeff _ (by omega)]
    · rw [ite_eq_right he]
  have hquad := stride_project_quadratic Q _ ha hb hLeft hRight hS
  have ⟨hleft, hright⟩ := stride_project_connections Q _ ha hb hLeft hRight hW
  rw [ordinary_stride_shift_project ha hb q] at hquad
  rw [ordinary_stride_connection_project coeff ha hb hcoeff] at hleft hright
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply]
  change ((Q * ordinaryStrideShift R N (ell + q) * Q).submatrix (strideWindow hb) (strideWindow ha)) i j +
    ((Q * Shields.toeplitzLower coeff N).submatrix (strideWindow hb) (strideWindow ha)) i j -
    ((Shields.toeplitzLower coeff N * Q).submatrix (strideWindow hb) (strideWindow ha)) i j = _
  rw [hquad, hleft, hright]
  simp only [pathEdge, Matrix.add_apply, Matrix.sub_apply]

/-- A true cut before the driver pays the low zero prefix of the actual moving column. -/
theorem ordinary_stride_driver_prefix (Q : GMat) (u : Fin N)
    (hcut : ∀ i : Fin N, i.val < ell → Q i u = 0) :
    ∀ r < ell, columnCoefficients (Q *ᵥ Pi.single u 1) r = 0 := by
  intro r hr
  by_cases hN : r < N
  · rw [columnCoefficients, dite_eq_left hN, Matrix.mulVec_single_one]
    exact hcut ⟨r, hN⟩ hr
  · rw [columnCoefficients, dite_eq_right hN]

/-- The used constant is the physical entry at the start of the driver band,
not a coefficient of an independent local alphabet. -/
theorem ordinary_stride_driver_constant (Q : GMat) (u : Fin N) (h : ell < N) :
    columnCoefficients (Q *ᵥ Pi.single u 1) ell = Q ⟨ell, h⟩ u := by
  simp only [columnCoefficients, dite_eq_left h, Matrix.mulVec_single_one, Matrix.col,
    Matrix.transpose_apply]

/-- Specialization of `ordinary_stride_project` to the actual moving column
of the normalized physical derivative. The raw index is `ell + q`, even
when the residual private shift is zero. -/
theorem ordinary_stride_project_driver (Q : GMat) (u : Fin N) (q : ℕ)
    (ha : a + d ≤ N) (hb : a + ell + d ≤ N) (hu : u.val = ell + q)
    (hLeft : ∀ (k : Fin N) (j : Fin d), k.val < a → Q k (strideWindow ha j) = 0)
    (hRight : ∀ (i : Fin d) (k : Fin N), a + ell + d ≤ k.val → Q (strideWindow hb i) k = 0)
    (hcut : ∀ i : Fin N, i.val < ell → Q i u = 0) :
    let c := columnCoefficients (Q *ᵥ Pi.single u 1)
    (Q * ordinaryStrideShift R N u.val * Q + Q * Shields.toeplitzLower c N -
        Shields.toeplitzLower c N * Q).submatrix (strideWindow hb) (strideWindow ha) =
      pathEdge (ordinaryStrideShift R d q) (Shields.toeplitzLower (fun r => c (ell + r)) d)
        (Q.submatrix (strideWindow ha) (strideWindow ha))
        (Q.submatrix (strideWindow hb) (strideWindow hb)) := by
  dsimp only
  rw [hu]
  exact ordinary_stride_project Q _ q ha hb hLeft hRight (ordinary_stride_driver_prefix Q u hcut)

/-- The first connection coefficient is the actual first row of the actual
normalized marked head when the physically restricted marked block is that head. -/
theorem ordinary_stride_constant_of_marked_head {w m n : ℕ} {K : Type*} [Field K]
    (Q : Matrix (Fin N) (Fin N) K) (u : Fin N) (q : Fin (w + 1))
    (h : ell + (w + 1) ≤ N) (hu : u.val = ell + q.val)
    (L : BiasLocalRead w m n) (f : MvPolynomial ℕ+ ℤ →+* K)
    (hHead : Q.submatrix (strideWindow h) (strideWindow h) = L.normalizedHead f) :
    columnCoefficients (Q *ᵥ Pi.single u 1) ell = L.normalizedHead f 0 q := by
  have hell : ell < N := by omega
  have hu' : strideWindow h q = u := Fin.ext hu.symm
  have hz : strideWindow h (0 : Fin (w + 1)) = ⟨ell, hell⟩ := by
    apply Fin.ext
    change ell + 0 = ell
    exact Nat.add_zero ell
  have he := congrArg (fun A : Matrix (Fin (w + 1)) (Fin (w + 1)) K => A 0 q) hHead
  change Q (strideWindow h 0) (strideWindow h q) = _ at he
  rw [hz, hu'] at he
  rw [ordinary_stride_driver_constant Q u hell, he]

open SkewCoframeRigidity.Coframe (CohField) in
/-- Project the exact physical derivative of the actual embedded inverse in
its creation gauge. The three zero requirements are the genuine input-left,
output-right and driver cuts, respectively. -/
theorem ordinary_stride_project_embedded_derivative {N a d ell : ℕ} {I C : Type*}
    [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (rows : I ↪ Fin (N + 1)) (cols : C ↪ Fin (N + 1)) (B : Matrix C I CohField)
    (hcols : ∀ c, cols c ≠ 0) (u : Fin (N + 1)) (hu0 : 0 < u.val)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (q : ℕ) (ha : a + d ≤ N + 1) (hb : a + ell + d ≤ N + 1) (hu : u.val = ell + q) :
    let P := embeddedNegativeInverse rows cols B
    let g := creationColumn P (physicalRawMatrix (N + 1)) (Pi.single 0 1)
    let Q := normalizedInverse
      (toeplitzGaugeUnit (N + 1) (a := columnCoefficients g)
        (embedded_creation_coefficient_zero rows cols B hcols)) P
    (∀ (k : Fin (N + 1)) (j : Fin d), k.val < a → Q k (strideWindow ha j) = 0) →
    (∀ (i : Fin d) (k : Fin (N + 1)), a + ell + d ≤ k.val → Q (strideWindow hb i) k = 0) →
    (∀ k : Fin (N + 1), k.val < ell → Q k u = 0) →
    (matrixDerivative (rawLetterDerivation u.val) Q).submatrix (strideWindow hb) (strideWindow ha) =
      pathEdge (ordinaryStrideShift CohField d q)
        (Shields.toeplitzLower (fun r => columnCoefficients (Q *ᵥ Pi.single u 1) (ell + r)) d)
        (Q.submatrix (strideWindow ha) (strideWindow ha))
        (Q.submatrix (strideWindow hb) (strideWindow hb)) := by
  dsimp only
  intro hLeft hRight hcut
  have hEq := (physical_embedded_inverse_identities rows cols B hcols u hu0 hAB hBA).2.2.1
  have hshift : physicalShift (N + 1) u.val = ordinaryStrideShift CohField (N + 1) u.val := by
    apply Matrix.ext
    intro i j
    exact physical_shift_apply u.val i j
  rw [hshift, ← add_sub_assoc] at hEq
  rw [hEq]
  exact ordinary_stride_project_driver _ u q ha hb hu hLeft hRight hcut

end Projection

section Trace

variable {R : Type*} [CommRing R] {d : ℕ}
local notation "LMat" => Matrix (Fin d) (Fin d) R

/-- The common physical partition in one reading. Its positive diagonal blocks
are literal and stationary; nonstationary blocks can only be one-seat boards.
Lower crossings between blocks are retained. -/
structure OrdinaryPrivatePartition (A B : LMat) where
  block : Fin d → ℕ
  ordered : Monotone block
  stationary : Set ℕ
  lowerA : ∀ i j, block i < block j → A i j = 0
  lowerB : ∀ i j, block i < block j → B i j = 0
  same : ∀ i j, block i = block j → block i ∈ stationary → B i j = A i j
  scalar : ∀ i j, block i = block j → block i ∉ stationary → i = j

private theorem ordinary_stride_shift_diag (q : ℕ) (hq : 0 < q) (i : Fin d) :
    ordinaryStrideShift R d q i i = 0 := by
  simp [ordinaryStrideShift, Nat.ne_of_gt hq]

private theorem ordinary_partition_difference_lower (A B : LMat)
    (P : OrdinaryPrivatePartition A B) (i j : Fin d) (hij : i < j) : (B - A) i j = 0 := by
  have hle := P.ordered hij.le
  rcases lt_or_eq_of_le hle with hlt | heq
  · simp only [Matrix.sub_apply, P.lowerA i j hlt, P.lowerB i j hlt, sub_zero]
  · by_cases hs : P.block i ∈ P.stationary
    · simp only [Matrix.sub_apply, P.same i j heq hs, sub_self]
    · exact (hij.ne (P.scalar i j heq hs)).elim

/-- Unshifted trace of the positive-raw quadratic: every contribution stays
in a single diagonal block. Stationary positive blocks cancel there; on a
scalar seat the positive shift has zero diagonal. -/
theorem ordinary_positive_quadratic_trace (A B : LMat) (P : OrdinaryPrivatePartition A B)
    (q : ℕ) (hq : 0 < q) :
    Matrix.trace (B * ordinaryStrideShift R d q * A) =
      Matrix.trace (A * ordinaryStrideShift R d q * A) := by
  let T := ordinaryStrideShift R d q
  have hT (i j : Fin d) (h : P.block i < P.block j) : T i j = 0 := by
    have hnot : i.val ≠ j.val + q := by
      intro hij
      have hji : j ≤ i := Fin.le_def.mpr (by omega)
      exact (not_le_of_gt h) (P.ordered hji)
    simp [T, ordinaryStrideShift, hnot]
  have hzero : Matrix.trace ((B - A) * T * A) = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ =>
      Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : P.block i < P.block k
    · simp only [Matrix.sub_apply, P.lowerA i k hik, P.lowerB i k hik,
        sub_self, zero_mul]
    by_cases hkl : P.block k < P.block l
    · rw [hT k l hkl, mul_zero, zero_mul]
    by_cases hli : P.block l < P.block i
    · rw [P.lowerA l i hli, mul_zero]
    have heik : P.block i = P.block k := by omega
    have heil : P.block i = P.block l := by omega
    by_cases hs : P.block i ∈ P.stationary
    · simp only [Matrix.sub_apply, P.same i k heik hs, sub_self, zero_mul]
    · have hk : i = k := P.scalar i k heik hs
      have hl : i = l := P.scalar i l heil hs
      subst k
      subst l
      rw [show T i i = 0 from ordinary_stride_shift_diag q hq i, mul_zero, zero_mul]
  rw [sub_mul, sub_mul, Matrix.trace_sub] at hzero
  exact sub_eq_zero.mp hzero

private theorem native_stride_self_trace (T W A : LMat) :
    Matrix.trace (pathEdge T W A A) = Matrix.trace (A * T * A) := by
  simp only [pathEdge, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_comm W A,
    add_sub_cancel_right]

/-- The actual moving scalar multiplies the unshifted trace of the increment.
The quadratic cancellation remains true when the positive raw exceeds the private width. -/
theorem ordinary_positive_edge_trace (A B : LMat) (P : OrdinaryPrivatePartition A B)
    (q : ℕ) (hq : 0 < q) (c : ℕ → R) :
    Matrix.trace (pathEdge (ordinaryStrideShift R d q) (Shields.toeplitzLower c d) A B) =
      Matrix.trace (A * ordinaryStrideShift R d q * A) + c 0 * Matrix.trace (B - A) := by
  let W := Shields.toeplitzLower c d
  have hW (i j : Fin d) (hi : i < j) : W i j = 0 := by
    have hn : ¬ j.val ≤ i.val := not_le_of_gt (Fin.lt_def.mp hi)
    simp [W, hn]
  have hconn : Matrix.trace ((B - A) * W) = c 0 * Matrix.trace (B - A) := by
    rw [trace_mul_lower _ _ (ordinary_partition_difference_lower A B P) hW,
      Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [W, Matrix.diag_apply, mul_comm]
  change Matrix.trace (pathEdge (ordinaryStrideShift R d q) W A B) = _
  rw [pathEdge, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_comm W A,
    ordinary_positive_quadratic_trace A B P q hq]
  rw [sub_mul, Matrix.trace_sub] at hconn
  linear_combination hconn

/-- The exact paired scalar projection in `rs:cap-log-gradients`. The original
edge comparison and the independently differentiated low same-index comparison
are both inputs. The complete paired diagonal at each end gives the opposed
actual increments. -/
theorem ordinary_positive_paired_stride
    (Am Bm Ap Bp Sm Sp : LMat)
    (Pm : OrdinaryPrivatePartition Am Bm) (Pp : OrdinaryPrivatePartition Ap Bp)
    (q : ℕ) (hq : 0 < q) (cm cp : ℕ → R) (Um Up Vm Vp Wm Wp : LMat)
    (hSame : Bm + Bp = Am + Ap)
    (hEdge : Matrix.trace
          (pathEdge (ordinaryStrideShift R d q) (Shields.toeplitzLower cm d) Am Bm) +
        Matrix.trace (pathEdge (ordinaryStrideShift R d q) (Shields.toeplitzLower cp d) Ap Bp) =
      Matrix.trace (pathEdge (ordinaryStrideShift R d q) Wm Sm Sm) +
        Matrix.trace (pathEdge (ordinaryStrideShift R d q) Wp Sp Sp))
    (hSelf : Matrix.trace (pathEdge (ordinaryStrideShift R d q) Um Am Am) +
        Matrix.trace (pathEdge (ordinaryStrideShift R d q) Up Ap Ap) =
      Matrix.trace (pathEdge (ordinaryStrideShift R d q) Vm Sm Sm) +
        Matrix.trace (pathEdge (ordinaryStrideShift R d q) Vp Sp Sp)) :
    (cm 0 - cp 0) * Matrix.trace (Bm - Am) = 0 := by
  rw [ordinary_positive_edge_trace Am Bm Pm q hq cm,
    ordinary_positive_edge_trace Ap Bp Pp q hq cp] at hEdge
  simp only [native_stride_self_trace] at hEdge hSelf
  have htr : Matrix.trace (Bp - Ap) = -Matrix.trace (Bm - Am) := by
    have hs := congrArg Matrix.trace hSame
    simp only [Matrix.trace_add] at hs
    simp only [Matrix.trace_sub]
    linear_combination hs
  rw [htr] at hEdge
  linear_combination hEdge - hSelf

end Trace

section OriginalRows

/-- The adjacent aggregate square controls the total count, not each individual
bit. A varying seat makes the common signed coefficient nonzero and the total
count nonconstant. Both conclusions concern only genuine adjacent edges. -/
theorem ordinary_count_monotone_of_adjacent_squares
    {M : ℕ} {I K : Type*} [Fintype I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : Fin (M + 1) → I → K) (count : Fin (M + 1) → K) (β : K)
    (hAdj : ∀ i j : Fin (M + 1), j.val = i.val + 1 →
      (∑ r, (x j r - x i r) ^ 2) = β * (count j - count i))
    (hvar : ∃ r i j, x i r ≠ x j r) :
    (Monotone count ∨ Antitone count) ∧ ∃ i j, count i ≠ count j := by
  classical
  obtain ⟨r, hr⟩ := hvar
  obtain ⟨i, j, hadj, hne⟩ := exists_fin_adjacent_ne (fun k => x k r) hr
  have hproduct : β * (count j - count i) ≠ 0 := by
    intro hzero
    have hs := (hAdj i j hadj).trans hzero
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (x j k - x i k))).mp
      hs r (Finset.mem_univ r)
    have hmul : (x j r - x i r) * (x j r - x i r) = 0 := by simpa only [pow_two] using hsq
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hmul).elim id id)).symm
  have hβ : β ≠ 0 := fun h => hproduct (by rw [h, zero_mul])
  have hchanged : count i ≠ count j := fun h => hproduct (by rw [h, sub_self, mul_zero])
  refine ⟨?_, i, j, hchanged⟩
  have hnonneg (k : Fin M) : 0 ≤ β * (count k.succ - count k.castSucc) := by
    rw [← hAdj k.castSucc k.succ rfl]
    exact Finset.sum_nonneg fun r _ => sq_nonneg _
  rcases lt_or_gt_of_ne hβ with hneg | hpos
  · refine Or.inr (Fin.antitone_iff_succ_le.mpr fun k => le_of_not_gt fun hk => ?_)
    exact (not_lt_of_ge (hnonneg k)) (mul_neg_of_neg_of_pos hneg (sub_pos.mpr hk))
  · refine Or.inl (Fin.monotone_iff_le_succ.mpr fun k => le_of_not_gt fun hk => ?_)
    exact (not_lt_of_ge (hnonneg k)) (mul_neg_of_pos_of_neg hpos (sub_neg.mpr hk))

variable {K : Type*} [Field K]

/-- Restriction of the intact same-index paired equality to the genuine marked
window supplies the first-row comparison; no choice of either mate head is made. -/
theorem ordinary_marked_same_index_first_row {N ell w m n a b a' b' : ℕ}
    (Hm Hp Fm Fp : Matrix (Fin N) (Fin N) K) (h : ell + (w + 1) ≤ N)
    (Sm Sp : BiasLocalRead w m n) (Lm : BiasLocalRead w a b) (Lp : BiasLocalRead w a' b')
    (f : MvPolynomial ℕ+ ℤ →+* K)
    (hWhole : Hm + Hp = Fm + Fp)
    (hHm : Hm.submatrix (strideWindow h) (strideWindow h) = Lm.normalizedHead f)
    (hHp : Hp.submatrix (strideWindow h) (strideWindow h) = Lp.normalizedHead f)
    (hFm : Fm.submatrix (strideWindow h) (strideWindow h) = Sm.normalizedHead f)
    (hFp : Fp.submatrix (strideWindow h) (strideWindow h) = Sp.normalizedHead f) :
    ∀ q, Lm.normalizedHead f 0 q + Lp.normalizedHead f 0 q =
      Sm.normalizedHead f 0 q + Sp.normalizedHead f 0 q := by
  intro q
  rw [← hHm, ← hHp, ← hFm, ← hFp]
  exact congrArg (fun A : Matrix (Fin N) (Fin N) K =>
    A (strideWindow h 0) (strideWindow h q)) hWhole

/-- The exact scalar projection pays the positive-coordinate agreement required by
the HH cap parity consumer. The matched same-index row and the source native flag
inclusions are separate from the private edge projections. -/
theorem ordinary_hh_no_variation_from_stride_receipts
    {w m n a b a' b' M : ℕ} {F : Type*} [LinearOrder K] [IsStrictOrderedRing K]
    [Field F] [CharP F 2] (f : MvPolynomial ℕ+ ℤ →+* K) (hf : Function.Injective f)
    (red : MvPolynomial ℕ+ (ZMod 2) →+* F) (hred : Function.Injective red)
    (Sm Sp : BiasLocalRead w m n) (Lm : BiasLocalRead w a b) (Lp : BiasLocalRead w a' b')
    (u : Fin M → K) (c : ℕ → K) (hbit : ∀ i, u i = 0 ∨ u i = 1)
    (hstrain : ∀ i j, i < j → (u j - u i) ^ 2 = -c ((j : ℕ) - (i : ℕ)) * (u j - u i))
    {t : ℕ} (ht : 0 < t) (htM : t < M)
    (count : Fin M → K) (hdir : Monotone count ∨ Antitone count)
    (hcount : (∃ i j, u i ≠ u j) → ∃ i j, count i ≠ count j)
    (hproject : ∀ (q : Fin (w + 1)), q ≠ 0 → ∀ i j : Fin M,
      (j : ℕ) - (i : ℕ) = t →
      (Lm.normalizedHead f 0 q - Lp.normalizedHead f 0 q) * (count j - count i) = 0)
    (hsame : ∀ i, Lm.normalizedHead f 0 i + Lp.normalizedHead f 0 i =
      Sm.normalizedHead f 0 i + Sp.normalizedHead f 0 i)
    (hrm : Set.range Sm.cap.rows ⊆ Set.range Sm.head.rows)
    (hrp : Set.range Sp.cap.rows ⊆ Set.range Sp.head.rows)
    (hcm : ∀ i ∈ Set.range Sm.head.cols, i ≠ 0 → i ∈ Set.range Sm.cap.cols)
    (hcp : ∀ i ∈ Set.range Sp.head.cols, i ≠ 0 → i ∈ Set.range Sp.cap.cols)
    (hunit : Lm.normalizedHead f 0 0 - Lp.normalizedHead f 0 0 = c t) :
    ∀ i j, u i = u j := by
  intro i j
  by_contra hne
  have hzero := positive_bias_row_eq_of_count_projection f Lm Lp count hdir
    (hcount ⟨i, j, hne⟩) ht htM hproject
  exact hne (ordinary_hh_no_variation_of_actual_rows f hf red hred Sm Sp Lm Lp u c
    hbit hstrain ht htM hsame (native_paired_head_logGradient Sm Sp f hf hrm hrp hcm hcp)
    hzero hunit i j)

end OriginalRows

end SkewRestorationBash
