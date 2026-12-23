/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Finset.Sort
import SkewGluing.RowInvariants
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import SkewRibbonThickening.Profile

/-!
# The full constant-overlap boundary board

The physical repeated and grid flags of `eq:parent-lists`, their blocks in `eq:blocks`,
and the coefficient form of the two endpoint omissions in `eq:streams`.
-/

open scoped BigOperators Matrix

namespace SkewRibbonThickening.BoundaryBoard

/-- The weight, first part, and proper cuts of the inner word. -/
structure Period (r : ℕ) where
  d : ℕ
  a : ℕ
  cut : Fin r → ℕ

/-- Endpoint and order conditions at the first excluded width. -/
structure Period.Valid {r : ℕ} (B : Period (r + 1)) : Prop where
  pos : 0 < B.a
  mono : StrictMono B.cut
  first : B.cut 0 = B.a
  last : B.cut (Fin.last r) + B.a ≤ B.d

variable {r : ℕ}

/-- Read a nonrow inner period from its full partial sums. -/
def Period.ofCuts (s : Fin (r + 3) → ℕ) : Period (r + 1) where
  d := s (Fin.last (r + 2))
  a := s (0 : Fin (r + 1)).castSucc.succ
  cut i := s i.castSucc.succ

theorem Period.valid_ofCuts (s : Fin (r + 3) → ℕ) (hs : StrictMono s) (h0 : s 0 = 0)
    (hends : (Period.ofCuts s).cut (Fin.last r) + (Period.ofCuts s).a ≤ (Period.ofCuts s).d) :
    (Period.ofCuts s).Valid where
  pos := by
    rw [← h0]
    exact hs (by simp)
  mono := fun _ _ h => hs (by simpa using h)
  first := rfl
  last := hends

variable {K : Type*} {m l : ℕ}

/-- Repeated row versus repeated column. -/
def G (B : Period r) (h : ℤ → K) (n : ℤ) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => h (n * B.d + B.a + B.cut i - B.cut j)

/-- Repeated row versus grid column. -/
def A (B : Period r) (h : ℤ → K) (n : ℤ) : Fin r → K :=
  fun i => h (n * B.d + B.a + B.cut i)

/-- Grid row versus repeated column. -/
def C (B : Period r) (h : ℤ → K) (n : ℤ) : Fin r → K :=
  fun j => h (n * B.d + B.a - B.cut j)

/-- Grid row versus grid column. -/
def U (B : Period r) (h : ℤ → K) (n : ℤ) : K := h (n * B.d + B.a)

section Physical

variable [Zero K] {B : Period (r + 1)} {h : ℤ → K}

/-- All internal cuts are between the first cut and one width before the terminal cut. -/
theorem Period.Valid.cut_bounds (hb : B.Valid) (i : Fin (r + 1)) :
    B.a ≤ B.cut i ∧ B.cut i + B.a ≤ B.d := by
  constructor
  · rw [← hb.first]
    exact hb.mono.monotone (Fin.zero_le i)
  · exact (Nat.add_le_add_right (hb.mono.monotone (Fin.le_last i)) _).trans hb.last

/-- Above-diagonal repeated blocks vanish at the endpoint width. -/
theorem G_of_neg (hb : B.Valid) (hh : ∀ j < 0, h j = 0) {n : ℤ} (hn : n < 0) :
    G B h n = 0 := by
  ext i j
  change h (n * B.d + B.a + B.cut i - B.cut j) = 0
  apply hh
  have hi := hb.cut_bounds i
  have hj := hb.cut_bounds j
  have hmul : n * (B.d : ℤ) ≤ (-1) * (B.d : ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have hp := hb.pos
  omega

/-- A negative grid-row degree never contributes. -/
theorem C_of_neg (hb : B.Valid) (hh : ∀ j < 0, h j = 0) {n : ℤ} (hn : n < 0) :
    C B h n = 0 := by
  funext i
  apply hh
  have hi := hb.cut_bounds i
  have hp := hb.pos
  have hd : 0 < (B.d : ℤ) := by omega
  have hmul := mul_neg_of_neg_of_pos hn hd
  omega

/-- The only possible negative forcing degree is the first one. -/
theorem A_of_lt_neg_one (hb : B.Valid) (hh : ∀ j < 0, h j = 0) {n : ℤ} (hn : n < -1) :
    A B h n = 0 := by
  funext i
  apply hh
  have hi := hb.cut_bounds i
  have hp := hb.pos
  have hmul : n * (B.d : ℤ) ≤ (-2) * (B.d : ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  omega

/-- The direct grid stream has no negative coefficients. -/
theorem U_of_neg (hb : B.Valid) (hh : ∀ j < 0, h j = 0) {n : ℤ} (hn : n < 0) :
    U B h n = 0 := by
  apply hh
  have hi := hb.cut_bounds (0 : Fin (r + 1))
  have hp := hb.pos
  have hmul : n * (B.d : ℤ) ≤ (-1) * (B.d : ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  omega

variable [One K]

/-- The terminal grid row can omit only the first coordinate row at degree zero. -/
theorem C_zero (hb : B.Valid) (hh : ∀ j < 0, h j = 0) (h0 : h 0 = 1) :
    C B h 0 = Pi.single 0 1 := by
  classical
  funext j
  by_cases hj : j = 0
  · subst j
    simp [C, hb.first, h0]
  · have hlt := hb.mono (show (0 : Fin (r + 1)) < j from Fin.pos_iff_ne_zero.mpr hj)
    rw [hb.first] at hlt
    simp [C, Pi.single_eq_of_ne hj, hh ((B.a : ℤ) - B.cut j) (by omega)]

/-- The initial grid column omits a last-coordinate unit exactly at equal ends. -/
theorem A_neg_one (hb : B.Valid) (hh : ∀ j < 0, h j = 0) (h0 : h 0 = 1) :
    A B h (-1) = if B.cut (Fin.last r) + B.a = B.d then Pi.single (Fin.last r) 1 else 0 := by
  classical
  funext j
  have he := hb.last
  by_cases hlast : j = Fin.last r
  · subst j
    by_cases h : B.cut (Fin.last r) + B.a = B.d
    · have h' : -(B.d : ℤ) + B.a + B.cut (Fin.last r) = 0 := by omega
      simp [A, h, h', h0]
    · have h' : -(B.d : ℤ) + B.a + B.cut (Fin.last r) < 0 := by omega
      simp [A, h, hh _ h']
  · have hlt := hb.mono (lt_of_le_of_ne (Fin.le_last j) hlast)
    have h' : -(B.d : ℤ) + B.a + B.cut j < 0 := by omega
    split_ifs <;> simp [A, hh _ h', Pi.single_eq_of_ne hlast]

end Physical

section InverseCoefficients

variable [Field K]

/-- The inverse coefficient obtained from the lower block Toeplitz recurrence. -/
noncomputable def inverseCoeff (g : ℤ → Matrix (Fin r) (Fin r) K) : ℕ → Matrix (Fin r) (Fin r) K
  | 0 => (g 0)⁻¹
  | n + 1 => (g 0)⁻¹ * (-(∑ j : Fin (n + 1), g (j.val + 1 : ℕ) * inverseCoeff g (n - j.val)))
termination_by n => n
decreasing_by omega

@[simp] theorem inverseCoeff_zero (g : ℤ → Matrix (Fin r) (Fin r) K) :
    inverseCoeff g 0 = (g 0)⁻¹ := by rw [inverseCoeff]

/-- The positive coefficient recurrence for the inverse of the repeated stream. -/
theorem inverseCoeff_succ (g : ℤ → Matrix (Fin r) (Fin r) K) (n : ℕ) :
    inverseCoeff g (n + 1) =
      (g 0)⁻¹ * (-(∑ j : Fin (n + 1), g (j.val + 1 : ℕ) * inverseCoeff g (n - j.val))) := by
  rw [inverseCoeff]

/-- The inverse series is supported on nonnegative degrees. -/
noncomputable def inverseCoeffInt (g : ℤ → Matrix (Fin r) (Fin r) K) (n : ℤ) :
    Matrix (Fin r) (Fin r) K := if n < 0 then 0 else inverseCoeff g n.toNat

@[simp] theorem inverseCoeffInt_of_neg (g : ℤ → Matrix (Fin r) (Fin r) K) {n : ℤ} (hn : n < 0) :
    inverseCoeffInt g n = 0 := by simp [inverseCoeffInt, hn]

@[simp] theorem inverseCoeffInt_natCast (g : ℤ → Matrix (Fin r) (Fin r) K) (n : ℕ) :
    inverseCoeffInt g n = inverseCoeff g n := by simp [inverseCoeffInt]

/-- One coefficient of `G D = 1`, including the coefficient at zero. -/
theorem inverseCoeff_convolution (g : ℤ → Matrix (Fin r) (Fin r) K)
    (hg : IsUnit (g 0).det) (n : ℕ) :
    (∑ k : Fin (n + 1), g (k.val : ℕ) * inverseCoeff g (n - k.val)) =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero => simpa using Matrix.mul_nonsing_inv (g 0) hg
  | succ n =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub,
      Nat.succ_ne_zero, ite_false]
    rw [inverseCoeff_succ, Matrix.mul_nonsing_inv_cancel_left _ _ hg, neg_add_cancel]

/-- The finite (Laurent) convolution giving a boundary stream coefficient. The first and
second booleans retain `C₀` and `A₋₁`, respectively. -/
noncomputable def stream (B : Period r) (h : ℤ → K) (takeCorner takeForcing : Bool) (n : ℤ) : K :=
  U B h n - ∑ i ∈ Finset.Icc (if takeCorner then 0 else 1) (n + 1),
    ∑ j ∈ Finset.Icc (if takeForcing then -1 else 0) n,
      C B h i ⬝ᵥ (inverseCoeffInt (G B h) (n - i - j) *ᵥ A B h j)

/-- Neither the direct term nor the convolution has a coefficient below degree minus one. -/
theorem stream_of_lt_neg_one {B : Period (r + 1)} (hb : B.Valid) {h : ℤ → K}
    (hh : ∀ j < 0, h j = 0) (corner forcing : Bool) {n : ℤ} (hn : n < -1) :
    stream B h corner forcing n = 0 := by
  cases corner <;>
    simp [stream, U_of_neg hb hh (show n < 0 by omega),
      Finset.Icc_eq_empty_of_lt (show n + 1 < (0 : ℤ) by omega),
      Finset.Icc_eq_empty_of_lt (show n + 1 < (1 : ℤ) by omega)]

/-- At degree minus one, the interior stream couples just the two endpoint units through `D₀`. -/
theorem stream_both_neg_one {B : Period (r + 1)} (hb : B.Valid) {h : ℤ → K}
    (hh : ∀ j < 0, h j = 0) :
    stream B h true true (-1) =
      -(C B h 0 ⬝ᵥ ((G B h 0)⁻¹ *ᵥ A B h (-1))) := by
  simp [stream, U_of_neg hb hh (show (-1 : ℤ) < 0 by decide), inverseCoeffInt]

end InverseCoefficients

section Board

/-- A grid with its two distinct endpoint lists (`eq:parent-lists`). The two sides retain
all its proper cuts; the row side retains the terminal cut and the column side the initial cut. -/
structure Grid (m l : ℕ) where
  cut : Fin l → ℕ
  mono : StrictMono cut
  pos : ∀ i, 0 < cut i
  lt : ∀ i, cut i < m
  weight_pos : 0 < m

/-- Read an outer grid from the strictly increasing partial sums of its positive word. -/
def Grid.ofCuts (s : Fin (l + 2) → ℕ) (hs : StrictMono s) (h0 : s 0 = 0) :
    Grid (s (Fin.last (l + 1))) l where
  cut i := s i.castSucc.succ
  mono := fun _ _ h => hs (by simpa using h)
  pos := fun i => by
    rw [← h0]
    exact hs (Fin.succ_pos i.castSucc)
  lt := fun i => hs (by
    change i.val + 1 < l + 1
    exact Nat.succ_lt_succ i.isLt)
  weight_pos := by
    rw [← h0]
    exact hs (show (0 : Fin (l + 2)) < Fin.last (l + 1) from Nat.succ_pos l)

/-- The grid row coordinates, in their physical order. -/
def Grid.row (t : Grid m l) (i : Fin (l + 1)) : ℕ := Fin.lastCases m t.cut i

/-- The grid column coordinates, in their physical order. -/
def Grid.col (t : Grid m l) (j : Fin (l + 1)) : ℕ := Fin.cases 0 t.cut j

/-- The row flags prior to undoing the repeated/grid block permutation. -/
def rowFlag (B : Period r) (t : Grid m l) : (Fin m × Fin r) ⊕ Fin (l + 1) → ℤ
  | .inl (i, j) => (i.val : ℤ) * B.d + B.a + B.cut j
  | .inr i => (t.row i : ℤ) * B.d + B.a

/-- The column flags prior to undoing the repeated/grid block permutation. -/
def colFlag (B : Period r) (t : Grid m l) : (Fin m × Fin r) ⊕ Fin (l + 1) → ℤ
  | .inl (i, j) => (i.val : ℤ) * B.d + B.cut j
  | .inr j => (t.col j : ℤ) * B.d

/-- Every entry of the physical Jacobi--Trudi board, without any band truncation. -/
def groupedBoard (B : Period r) (t : Grid m l) (h : ℤ → K) :
    Matrix ((Fin m × Fin r) ⊕ Fin (l + 1)) ((Fin m × Fin r) ⊕ Fin (l + 1)) K :=
  Matrix.of fun i j => h (rowFlag B t i - colFlag B t j)

/-- A finite repeated-block Toeplitz matrix. -/
def toeplitz (m : ℕ) (g : ℤ → Matrix (Fin r) (Fin r) K) :
    Matrix (Fin m × Fin r) (Fin m × Fin r) K :=
  Matrix.of fun i j => g ((i.1.val : ℤ) - j.1.val) i.2 j.2

/-- The full board split into its four period blocks. -/
theorem groupedBoard_eq_blocks (B : Period r) (t : Grid m l) (h : ℤ → K) :
    groupedBoard B t h = Matrix.fromBlocks
      (toeplitz m (G B h))
      (Matrix.of fun i j => A B h ((i.1.val : ℤ) - t.col j) i.2)
      (Matrix.of fun i j => C B h ((t.row i : ℤ) - j.1.val) j.2)
      (Matrix.of fun i j => U B h ((t.row i : ℤ) - t.col j)) := by
  ext (i | i) (j | j) <;>
    simp only [groupedBoard, Matrix.of_apply, rowFlag, colFlag, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      toeplitz, G, A, C, U] <;> congr 1 <;> ring

/-- Determinant of the complete repeated block: one copy of `det G₀` per period. -/
theorem det_toeplitz [CommRing K] (g : ℤ → Matrix (Fin r) (Fin r) K)
    (hg : ∀ n < 0, g n = 0) : (toeplitz m g).det = (g 0).det ^ m := by
  classical
  let b : Fin m × Fin r → (Fin m)ᵒᵈ := fun ij => OrderDual.toDual ij.1
  have hb : (toeplitz m g).BlockTriangular b := by
    intro i j hij
    have hlt : i.1.val < j.1.val := hij
    simp [toeplitz, hg _ (by omega : (i.1.val : ℤ) - j.1.val < 0)]
  rw [hb.det_fintype]
  have hd (k : (Fin m)ᵒᵈ) : ((toeplitz m g).toSquareBlock b k).det = (g 0).det := by
    let e : Fin r ≃ {ij : Fin m × Fin r // b ij = k} :=
      { toFun := fun j => ⟨(OrderDual.ofDual k, j), rfl⟩
        invFun := fun j => j.1.2
        left_inv := fun _ => rfl
        right_inv := fun j => Subtype.ext (Prod.ext j.2.symm rfl) }
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext i j
    change g ((OrderDual.ofDual k).val - ((OrderDual.ofDual k).val : ℤ)) i j = g 0 i j
    simp
  simp [hd]

private theorem period_convolution [Field K] (g : ℤ → Matrix (Fin r) (Fin r) K)
    (hneg : ∀ n < 0, g n = 0) (hg : IsUnit (g 0).det) (i j : Fin m) :
    (∑ k : Fin m, g ((i.val : ℤ) - k.val) * inverseCoeffInt g ((k.val : ℤ) - j.val)) =
      if i = j then 1 else 0 := by
  classical
  by_cases hij : j ≤ i
  · let s : Finset (Fin m) := Finset.univ.filter fun k => j ≤ k ∧ k ≤ i
    rw [← Finset.sum_subset (show s ⊆ Finset.univ from Finset.subset_univ s)]
    · let n := i.val - j.val
      have hn : n = 0 ↔ i = j := by
        simp only [n, Nat.sub_eq_zero_iff_le]
        exact ⟨fun h => le_antisymm h hij, fun h => h.le⟩
      rw [← if_congr hn rfl rfl, ← inverseCoeff_convolution g hg n]
      refine Finset.sum_bij (fun k hk => (⟨i.val - k.val, by
        have hs := (Finset.mem_filter.mp hk).2
        change j.val ≤ k.val ∧ k.val ≤ i.val at hs
        dsimp [n]
        omega⟩ : Fin (n + 1))) ?_ ?_ ?_ ?_
      · simp
      · intro k hk k' hk' he
        have hs := (Finset.mem_filter.mp hk).2
        have hs' := (Finset.mem_filter.mp hk').2
        change j.val ≤ k.val ∧ k.val ≤ i.val at hs
        change j.val ≤ k'.val ∧ k'.val ≤ i.val at hs'
        have he' : i.val - k.val = i.val - k'.val := congrArg Fin.val he
        apply Fin.ext
        omega
      · intro u _
        have hu := u.isLt
        have hi := i.isLt
        have hji : j.val ≤ i.val := hij
        dsimp [n] at hu
        let k : Fin m := ⟨i.val - u.val, by omega⟩
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change j.val ≤ i.val - u.val ∧ i.val - u.val ≤ i.val
          omega
        · apply Fin.ext
          change i.val - (i.val - u.val) = u.val
          omega
      · intro k hk
        have hs := (Finset.mem_filter.mp hk).2
        change j.val ≤ k.val ∧ k.val ≤ i.val at hs
        change g ((i.val : ℤ) - k.val) * inverseCoeffInt g ((k.val : ℤ) - j.val) =
          g ((i.val - k.val : ℕ) : ℤ) * inverseCoeff g (n - (i.val - k.val))
        rw [show (i.val : ℤ) - k.val = ((i.val - k.val : ℕ) : ℤ) by omega,
          show (k.val : ℤ) - j.val = ((k.val - j.val : ℕ) : ℤ) by omega,
          inverseCoeffInt_natCast, show k.val - j.val = n - (i.val - k.val) by
            dsimp [n]; omega]
    · intro k _ hk
      have hk' : ¬ (j.val ≤ k.val ∧ k.val ≤ i.val) := by simpa [s] using hk
      by_cases hki : k.val ≤ i.val
      · rw [inverseCoeffInt_of_neg _ (by omega), mul_zero]
      · rw [hneg _ (by omega), zero_mul]
  · rw [ite_eq_right (fun he => hij he.ge)]
    apply Finset.sum_eq_zero
    intro k _
    have hji : i.val < j.val := lt_of_not_ge hij
    by_cases hki : k.val ≤ i.val
    · rw [inverseCoeffInt_of_neg _ (by omega), mul_zero]
    · rw [hneg _ (by omega), zero_mul]

/-- The finite nonsingular inverse contains exactly the inverse stream coefficients. -/
theorem inv_toeplitz [Field K] (g : ℤ → Matrix (Fin r) (Fin r) K)
    (hneg : ∀ n < 0, g n = 0) (hg : IsUnit (g 0).det) :
    (toeplitz m g)⁻¹ = toeplitz m (inverseCoeffInt g) := by
  classical
  apply Matrix.inv_eq_right_inv
  ext ⟨i, u⟩ ⟨j, v⟩
  have he := congrArg (fun M : Matrix (Fin r) (Fin r) K => M u v)
    (period_convolution g hneg hg i j)
  by_cases hij : i = j <;>
    simpa [toeplitz, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply,
      hij, Matrix.one_apply] using he

/-- The contraction in the finite board loses just `C₀` at row `m` and `A₋₁` at column `0`.
The change of variables uses the whole repeated block, not a finite-band approximation. -/
theorem restricted_convolution [Field K] (B : Period r) (h : ℤ → K)
    (hc : ∀ j < 0, C B h j = 0) (ha : ∀ j < -1, A B h j = 0)
    {t u : ℕ} (ht : t ≤ m) (hu : u < m) :
    (∑ p : Fin m, ∑ q : Fin m,
      C B h ((t : ℤ) - p.val) ⬝ᵥ
        (inverseCoeffInt (G B h) ((p.val : ℤ) - q.val) *ᵥ A B h ((q.val : ℤ) - u))) =
    ∑ i ∈ Finset.Icc (if decide (t < m) then 0 else 1) ((t : ℤ) - u + 1),
      ∑ j ∈ Finset.Icc (if decide (0 < u) then -1 else 0) ((t : ℤ) - u),
        C B h i ⬝ᵥ (inverseCoeffInt (G B h) ((t : ℤ) - u - i - j) *ᵥ A B h j) := by
  classical
  let n : ℤ := (t : ℤ) - u
  let x : ℤ := if t < m then 0 else 1
  let y : ℤ := if 0 < u then -1 else 0
  let S : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun pq => pq.2.val ≤ pq.1.val ∧ pq.1.val ≤ t ∧ u ≤ pq.2.val + 1
  let I := (Finset.Icc x (n+1)) ×ˢ (Finset.Icc y n)
  let J := I.filter fun ij => ij.1 + ij.2 ≤ n
  let f (pq : Fin m × Fin m) :=
    C B h ((t : ℤ) - pq.1.val) ⬝ᵥ
      (inverseCoeffInt (G B h) ((pq.1.val : ℤ) - pq.2.val) *ᵥ A B h ((pq.2.val : ℤ) - u))
  let e (ij : ℤ × ℤ) :=
    C B h ij.1 ⬝ᵥ (inverseCoeffInt (G B h) (n - ij.1 - ij.2) *ᵥ A B h ij.2)
  have hS : ∀ pq, pq ∉ S → f pq = 0 := by
    rintro ⟨p,q⟩ hbad
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hbad
    by_cases hqp : q.val ≤ p.val
    · by_cases hpt : p.val ≤ t
      · have hqu : (q.val : ℤ) - u < -1 := by omega
        simp [f, ha _ hqu]
      · have htp : (t : ℤ) - p.val < 0 := by omega
        simp [f, hc _ htp]
    · have hpq : (p.val : ℤ) - q.val < 0 := by omega
      simp [f, inverseCoeffInt_of_neg _ hpq]
  have hJ : ∀ ij ∈ I, ij ∉ J → e ij = 0 := by
    intro ij hi hj
    have hlt : n - ij.1 - ij.2 < 0 := by
      simp only [J, Finset.mem_filter, hi, true_and] at hj
      omega
    simp [e, inverseCoeffInt_of_neg _ hlt]
  have hmem (ij : ℤ × ℤ) :
      ij ∈ J ↔ x ≤ ij.1 ∧ ij.1 ≤ n + 1 ∧ y ≤ ij.2 ∧ ij.2 ≤ n ∧ ij.1 + ij.2 ≤ n := by
    simp only [J, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    tauto
  simp only [decide_eq_true_eq]
  change (∑ p : Fin m, ∑ q : Fin m, f (p,q)) =
    ∑ i ∈ Finset.Icc x (n + 1), ∑ j ∈ Finset.Icc y n, e (i,j)
  rw [← Fintype.sum_prod_type, ← Finset.sum_product']
  change (∑ pq : Fin m × Fin m, f pq) = ∑ ij ∈ I, e ij
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun pq _ hpq => hS pq hpq),
    ← Finset.sum_subset (Finset.filter_subset _ _) hJ]
  refine Finset.sum_bij (fun pq _ => ((t : ℤ) - pq.1.val, (pq.2.val : ℤ) - u)) ?_ ?_ ?_ ?_
  · rintro ⟨p,q⟩ hpq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
    have hp := p.isLt
    have hq := q.isLt
    rw [hmem]
    dsimp [x, y, n]
    split_ifs <;> omega
  · rintro ⟨p,q⟩ _ ⟨p',q'⟩ _ he
    have he₁ : (t : ℤ) - p.val = (t : ℤ) - p'.val := congrArg Prod.fst he
    have he₂ : (q.val : ℤ) - u = (q'.val : ℤ) - u := congrArg Prod.snd he
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · change p.val = p'.val
      omega
    · change q.val = q'.val
      omega
  · rintro ⟨i,j⟩ hij
    have hi := (hmem (i,j)).mp hij
    dsimp [x, y, n] at hi
    have bounds : 0 ≤ (t : ℤ) - i ∧ (t : ℤ) - i < m ∧
        0 ≤ (u : ℤ) + j ∧ (u : ℤ) + j ≤ (t : ℤ) - i ∧
        (u : ℤ) ≤ ((u : ℤ) + j) + 1 := by
      split_ifs at hi <;> omega
    let p : Fin m := ⟨((t : ℤ) - i).toNat, by omega⟩
    let q : Fin m := ⟨((u : ℤ) + j).toNat, by omega⟩
    have hp : (p.val : ℤ) = (t : ℤ) - i := by dsimp [p]; omega
    have hq : (q.val : ℤ) = (u : ℤ) + j := by dsimp [q]; omega
    refine ⟨(p,q), ?_, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by omega, by omega, by omega⟩
  · intro pq _
    have he : ((pq.1.val : ℤ) - pq.2.val) =
        n - ((t : ℤ) - pq.1.val) - ((pq.2.val : ℤ) - u) := by dsimp [n]; ring
    simp only [f, e, he]

/-- The four stream choices on the original ordered grid rows and columns. -/
noncomputable def outerBoard [Field K] (B : Period r) (t : Grid m l) (h : ℤ → K) :
    Matrix (Fin (l+1)) (Fin (l+1)) K :=
  Matrix.of fun i j => stream B h (decide (t.row i < m)) (decide (0 < t.col j))
    ((t.row i : ℤ) - t.col j)

/-- Schur complement of the full board in grouped order. -/
theorem det_groupedBoard [Field K] (B : Period (r+1)) (t : Grid m l) (h : ℤ → K)
    (hb : B.Valid) (hh : ∀ j < 0, h j = 0) (hg : (G B h 0).det ≠ 0) :
    (groupedBoard B t h).det = (G B h 0).det ^ m * (outerBoard B t h).det := by
  classical
  have hgU := isUnit_iff_ne_zero.mpr hg
  have hneg : ∀ n < 0, G B h n = 0 := fun _ hn => G_of_neg hb hh hn
  let _ : Invertible (toeplitz m (G B h)) := Matrix.invertibleOfIsUnitDet _
    (by rw [det_toeplitz _ hneg]; exact hgU.pow m)
  rw [groupedBoard_eq_blocks, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    inv_toeplitz _ hneg hgU, det_toeplitz _ hneg]
  congr 2
  ext i j
  change U B h ((t.row i : ℤ) - t.col j) - _ =
    stream B h (decide (t.row i < m)) (decide (0 < t.col j)) ((t.row i : ℤ) - t.col j)
  rw [stream]
  apply congrArg (U B h ((t.row i : ℤ) - t.col j) - ·)
  have ht : t.row i ≤ m := by
    refine Fin.lastCases (by simp [Grid.row]) (fun k => ?_) i
    simpa [Grid.row] using (t.lt k).le
  have hu : t.col j < m := by
    refine Fin.cases (by exact t.weight_pos) t.lt j
  rw [← restricted_convolution B h (fun _ hn => C_of_neg hb hh hn)
    (fun _ hn => A_of_lt_neg_one hb hh hn) ht hu]
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, toeplitz, dotProduct,
    Matrix.mulVec]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

end Board

section Ascending

/- Both sides have the same proper cuts. First align the grid column labels with the
grid row labels (a cycle on the grid), then move the initial column to the front
(the inverse cycle on all flags). Their sign exponents differ by the number of repeated flags. -/

private abbrev FlagIndex (m r l : ℕ) := (Fin m × Fin r) ⊕ Fin (l + 1)

private def gridCycle : Equiv.Perm (FlagIndex m r l) :=
  Equiv.Perm.sumCongr 1 (finRotate (l + 1))

theorem finRotate_castSucc (i : Fin l) : finRotate (l + 1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

theorem finRotate_symm_succ (i : Fin l) : (finRotate (l + 1)).symm i.succ = i.castSucc :=
  (finRotate _).injective (by rw [Equiv.apply_symm_apply, finRotate_castSucc])

theorem finRotate_symm_zero (l : ℕ) : (finRotate (l + 1)).symm 0 = Fin.last l :=
  (finRotate _).injective (by rw [Equiv.apply_symm_apply, finRotate_last])

private theorem Grid.row_strictMono (t : Grid m l) : StrictMono t.row := by
  intro i j
  refine Fin.lastCases ?_ (fun u => ?_) i
  · exact fun h => (not_lt_of_ge (Fin.le_last _) h).elim
  · refine Fin.lastCases ?_ (fun v => ?_) j
    · simpa [Grid.row] using fun _ : u.castSucc < Fin.last l => t.lt u
    · exact fun h => by simpa [Grid.row] using t.mono (show u < v from h)

private theorem Grid.row_pos (t : Grid m l) (i : Fin (l + 1)) : 0 < t.row i := by
  refine Fin.lastCases ?_ (fun u => ?_) i
  · simpa [Grid.row] using t.weight_pos
  · simpa [Grid.row] using t.pos u

private theorem rowFlag_pos (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l)
    (i : FlagIndex m (r + 1) l) : (B.a : ℤ) < rowFlag B t i := by
  have hd : 0 < (B.d : ℤ) := by
    have := hb.cut_bounds (0 : Fin (r + 1))
    have := hb.pos
    omega
  cases i with
  | inl ij =>
    have hp : 0 ≤ (ij.1.val : ℤ) * B.d := mul_nonneg (by positivity) hd.le
    have hs := hb.cut_bounds ij.2
    have ha := hb.pos
    simpa [rowFlag] using (show (B.a : ℤ) <
      (ij.1.val : ℤ) * B.d + B.a + B.cut ij.2 by omega)
  | inr i =>
    have hi : 0 < (t.row i : ℤ) := by exact_mod_cast t.row_pos i
    simpa [rowFlag] using (show (B.a : ℤ) < (t.row i : ℤ) * B.d + B.a by
      have := mul_pos hi hd
      omega)

private theorem residue_injective {d p q s u : ℤ} (hd : 0 < d)
    (hs : 0 ≤ s) (hs' : s < d) (hu : 0 ≤ u) (hu' : u < d)
    (he : p * d + s = q * d + u) : p = q ∧ s = u := by
  have hpq : ¬ p < q := by
    intro hpq
    have hm := mul_le_mul_of_nonneg_right (show p + 1 ≤ q by omega) hd.le
    rw [add_mul, one_mul] at hm
    omega
  have hqp : ¬ q < p := by
    intro hqp
    have hm := mul_le_mul_of_nonneg_right (show q + 1 ≤ p by omega) hd.le
    rw [add_mul, one_mul] at hm
    omega
  have h : p = q := by omega
  exact ⟨h, by rw [h] at he; omega⟩

private theorem rowFlag_injective (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l) :
    Function.Injective (rowFlag B t) := by
  have ha := hb.pos
  have hd : 0 < (B.d : ℤ) := by have := hb.cut_bounds (0 : Fin (r + 1)); omega
  have hres (i : Fin (r + 1)) : 0 < (B.cut i : ℤ) ∧ (B.cut i : ℤ) < B.d := by
    have := hb.cut_bounds i
    omega
  rintro (⟨p,i⟩ | i) (⟨q,j⟩ | j) he
  · have he' : (p.val : ℤ) * B.d + B.cut i = (q.val : ℤ) * B.d + B.cut j := by
      simp only [rowFlag] at he
      omega
    have h := residue_injective hd (hres i).1.le (hres i).2 (hres j).1.le (hres j).2 he'
    have hij : B.cut i = B.cut j := by exact_mod_cast h.2
    exact congrArg Sum.inl (Prod.ext (Fin.ext (by exact_mod_cast h.1)) (hb.mono.injective hij))
  · have he' : (p.val : ℤ) * B.d + B.cut i = (t.row j : ℤ) * B.d + 0 := by
      simp only [rowFlag] at he
      omega
    have h := (residue_injective hd (hres i).1.le (hres i).2 le_rfl hd he').2
    exact ((hres i).1.ne' h).elim
  · have he' : (q.val : ℤ) * B.d + B.cut j = (t.row i : ℤ) * B.d + 0 := by
      simp only [rowFlag] at he
      omega
    have h := (residue_injective hd (hres j).1.le (hres j).2 le_rfl hd he').2
    exact ((hres j).1.ne' h).elim
  · have he' : (t.row i : ℤ) * B.d + 0 = (t.row j : ℤ) * B.d + 0 := by
      simp only [rowFlag] at he
      omega
    have h := (residue_injective hd le_rfl hd le_rfl hd he').1
    exact congrArg Sum.inr (t.row_strictMono.injective (by exact_mod_cast h))

private theorem rowFlag_le_last (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l)
    (i : FlagIndex m (r + 1) l) :
    rowFlag B t i ≤ rowFlag B t (.inr (Fin.last l)) := by
  have hd : 0 < (B.d : ℤ) := by
    have := hb.cut_bounds (0 : Fin (r + 1))
    have := hb.pos
    omega
  cases i with
  | inl ij =>
    have hstep : (ij.1.val : ℤ) + 1 ≤ m := by have := ij.1.isLt; omega
    have hmul := mul_le_mul_of_nonneg_right hstep hd.le
    rw [add_mul, one_mul] at hmul
    have hcut := hb.cut_bounds ij.2
    simp only [rowFlag, Grid.row, Fin.lastCases_last]
    omega
  | inr i =>
    have hi : t.row i ≤ t.row (Fin.last l) := t.row_strictMono.monotone (Fin.le_last _)
    have hm := mul_le_mul_of_nonneg_right (show (t.row i : ℤ) ≤ t.row (Fin.last l) by
      exact_mod_cast hi) hd.le
    exact add_le_add hm le_rfl

private def rowFlagSet (B : Period r) (t : Grid m l) : Finset ℤ :=
  Finset.univ.image (rowFlag B t)

private theorem card_rowFlagSet (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l) :
    (rowFlagSet B t).card = m * (r + 1) + l + 1 := by
  rw [rowFlagSet, Finset.card_image_of_injective _ (rowFlag_injective B hb t)]
  simp [Nat.add_assoc]

private noncomputable def rowFlagEquiv (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l) :
    FlagIndex m (r + 1) l ≃ rowFlagSet B t :=
  Equiv.ofBijective (fun i => ⟨rowFlag B t i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => rowFlag_injective B hb t (congrArg Subtype.val h), by
      rintro ⟨x,hx⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact ⟨i, Subtype.ext hi⟩⟩

private theorem rowFlagEquiv_symm_apply (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l)
    (x : rowFlagSet B t) : rowFlag B t ((rowFlagEquiv B hb t).symm x) = x :=
  congrArg Subtype.val ((rowFlagEquiv B hb t).apply_symm_apply x)

/-- The ordered enumeration of the full row flags of `eq:parent-lists`. -/
noncomputable def ascendingIndex (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l) :
    Fin (m * (r + 1) + l + 1) ≃ FlagIndex m (r + 1) l :=
  (Finset.orderIsoOfFin _ (card_rowFlagSet B hb t)).toEquiv.trans (rowFlagEquiv B hb t).symm

private theorem ascendingIndex_mono (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l) :
    StrictMono (rowFlag B t ∘ ascendingIndex B hb t) := by
  intro i j hij
  simp only [Function.comp_apply, ascendingIndex, Equiv.trans_apply, rowFlagEquiv_symm_apply]
  let e := (rowFlagSet B t).orderIsoOfFin (card_rowFlagSet B hb t)
  change (e i).val < (e j).val
  exact e.strictMono hij

private theorem ascendingIndex_last (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l) :
    ascendingIndex B hb t (Fin.last _) = .inr (Fin.last l) := by
  let e := ascendingIndex B hb t
  let i := e.symm (Sum.inr (Fin.last l))
  have he : e i = .inr (Fin.last l) := Equiv.apply_symm_apply _ _
  have hi : i = Fin.last _ := by
    apply le_antisymm (Fin.le_last _)
    by_contra! hi
    have hlt : rowFlag B t (e i) < rowFlag B t (e (Fin.last _)) :=
      ascendingIndex_mono B hb t hi
    rw [he] at hlt
    exact (not_lt_of_ge (rowFlag_le_last B hb t _)) hlt
  exact hi ▸ he

/-- The board read in ascending physical row and column order. -/
noncomputable def physicalBoard (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l) (h : ℤ → K) :
    Matrix (Fin (m * (r+1) + l + 1)) (Fin (m * (r+1) + l + 1)) K :=
  let e := ascendingIndex B hb t
  (groupedBoard B t h).submatrix e (gridCycle ∘ e ∘ (finRotate _).symm)

private theorem colFlag_gridCycle (B : Period (r + 1)) (t : Grid m l)
    {i : FlagIndex m (r+1) l} (hi : i ≠ .inr (Fin.last l)) :
    colFlag B t (gridCycle i) = rowFlag B t i - B.a := by
  cases i with
  | inl p => simp [gridCycle, colFlag, rowFlag]; ring
  | inr i =>
    refine Fin.lastCases ?_ (fun j => ?_) i hi
    · exact fun hn => (hn rfl).elim
    · intro _
      simp [gridCycle, colFlag, rowFlag, Grid.row, Grid.col]

/-- The increasing partial sums of the parent, with zero and its total weight included. -/
noncomputable def parentCuts (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l) :
    Fin (m * (r + 1) + l + 2) → ℤ :=
  Fin.cases 0 (fun i => rowFlag B t (ascendingIndex B hb t i) - B.a)

theorem parentCuts_mono (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l) :
    StrictMono (parentCuts B hb t) := by
  intro i j
  refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) j
  · simp
  · intro _
    simpa [parentCuts, sub_pos] using rowFlag_pos B hb t (ascendingIndex B hb t v)
  · simp
  · intro hij
    have hlt := ascendingIndex_mono B hb t (show u < v from Fin.succ_lt_succ_iff.mp hij)
    simpa [parentCuts] using sub_lt_sub_right hlt (B.a : ℤ)

theorem parentCuts_last (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l) :
    parentCuts B hb t (Fin.last _) = (m : ℤ) * B.d := by
  change rowFlag B t (ascendingIndex B hb t (Fin.last (m * (r + 1) + l))) - B.a = _
  simp [ascendingIndex_last, rowFlag, Grid.row]

/-- The proper cuts are all internal cuts in all periods and just the chosen interior grid cuts.
The initial zero and the terminal `m*d` are excluded. -/
theorem mem_parentCuts_proper (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l) (x : ℤ) :
    (∃ i : Fin (m * (r + 1) + l), parentCuts B hb t i.castSucc.succ = x) ↔
      (∃ p : Fin m, ∃ j : Fin (r + 1), x = (p.val : ℤ) * B.d + B.cut j) ∨
      (∃ j : Fin l, x = (t.cut j : ℤ) * B.d) := by
  let e := ascendingIndex B hb t
  have hlast : e (Fin.last _) = .inr (Fin.last l) := ascendingIndex_last B hb t
  have hrange :
      (∃ i : Fin (m * (r + 1) + l), parentCuts B hb t i.castSucc.succ = x) ↔
        ∃ i : FlagIndex m (r + 1) l, i ≠ .inr (Fin.last l) ∧ rowFlag B t i - B.a = x := by
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨e i.castSucc, ?_, hi⟩
      rw [← hlast]
      exact fun h => Fin.castSucc_ne_last _ (e.injective h)
    · rintro ⟨i, hi, hx⟩
      let j := e.symm i
      have hje : e j = i := e.apply_symm_apply _
      have hj : j ≠ Fin.last _ := by
        intro h
        exact hi (by rw [← hje, h, hlast])
      refine ⟨j.castPred hj, ?_⟩
      change rowFlag B t (e (j.castPred hj).castSucc) - B.a = x
      rw [Fin.castSucc_castPred, hje]
      exact hx
  rw [hrange]
  constructor
  · rintro ⟨⟨p,j⟩ | i, hi, hx⟩
    · left
      refine ⟨p,j,?_⟩
      simp only [rowFlag] at hx
      omega
    · right
      revert hi hx
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact fun hi _ => (hi rfl).elim
      · intro _ hx
        exact ⟨j, by simpa [rowFlag, Grid.row] using hx.symm⟩
  · rintro (⟨p,j,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨.inl (p,j), by simp, by simp only [rowFlag]; ring⟩
    · exact ⟨.inr j.castSucc, by simp, by simp [rowFlag, Grid.row]⟩

/-- The initial and terminal omissions in the two ascending flag lists of `eq:jt`. -/
theorem physicalBoard_apply (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l)
    (h : ℤ → K) (i j : Fin (m * (r + 1) + l + 1)) :
    physicalBoard B hb t h i j =
      h (parentCuts B hb t i.succ + B.a - parentCuts B hb t j.castSucc) := by
  change h (rowFlag B t (ascendingIndex B hb t i) -
    colFlag B t (gridCycle (ascendingIndex B hb t ((finRotate _).symm j)))) = _
  have hcol : colFlag B t (gridCycle (ascendingIndex B hb t ((finRotate _).symm j))) =
      parentCuts B hb t j.castSucc := by
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [finRotate_symm_zero, ascendingIndex_last]
      change colFlag B t (Sum.inr (finRotate (l + 1) (Fin.last l))) = 0
      rw [finRotate_last]
      simp [colFlag, Grid.col]
    · rw [finRotate_symm_succ, colFlag_gridCycle]
      · rfl
      · rw [← ascendingIndex_last B hb t]
        exact fun he => Fin.castSucc_ne_last _ ((ascendingIndex B hb t).injective he)
  rw [hcol]
  congr 1
  simp [parentCuts]

/-- Signed Schur complement in the ascending physical flag order (`prop:complement`). -/
theorem det_physicalBoard [Field K] (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l)
    (h : ℤ → K) (hh : ∀ j < 0, h j = 0) (hg : (G B h 0).det ≠ 0) :
    (physicalBoard B hb t h).det =
      (((-1 : K) ^ (r + 1)) * (G B h 0).det) ^ m * (outerBoard B t h).det := by
  classical
  let M := groupedBoard B t h
  let e := ascendingIndex B hb t
  have he : physicalBoard B hb t h =
      (((M.submatrix id gridCycle).submatrix e e).submatrix id (finRotate _).symm) := by
    ext i j
    rfl
  rw [he, Matrix.det_permute', Matrix.det_submatrix_equiv_self, Matrix.det_permute']
  have hsign : Equiv.Perm.sign (finRotate (m * (r + 1) + l + 1)).symm =
      (-1) ^ (m * (r + 1) + l) := by
    change Equiv.Perm.sign ((finRotate (m * (r + 1) + l + 1))⁻¹) = _
    rw [Equiv.Perm.sign_inv, sign_finRotate, Nat.add_one_sub_one]
  simp only [hsign, gridCycle, Equiv.Perm.sign_sumCongr, map_one, one_mul, sign_finRotate,
    Nat.add_one_sub_one, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  rw [show M.det = (G B h 0).det ^ m * (outerBoard B t h).det from
    det_groupedBoard B t h hb hh hg, pow_add, mul_pow, ← pow_mul, Nat.mul_comm (r + 1) m]
  have hl : (-1 : K) ^ l * (-1) ^ l = 1 := by rw [← mul_pow]; simp
  calc
    _ = (-1 : K) ^ (m * (r + 1)) * ((-1) ^ l * (-1) ^ l) *
        (G B h 0).det ^ m * (outerBoard B t h).det := by ring
    _ = _ := by rw [hl, mul_one]

end Ascending

section Native

open SkewGluing

variable {n : ℕ}

/-- The ribbon whose row lengths are successive differences of its partial sums.
The profile convention reads those rows from top to bottom. -/
def ribbonFromCuts (c : Fin (n + 2) → ℤ) (hc : StrictMono c) : Profile n :=
  ribbonProfile (fun i => (c i.rev.succ - c i.rev.castSucc).toNat) fun i => by
    have h := hc (Fin.castSucc_lt_succ (i := i.rev))
    omega

/-- Jacobi--Trudi in increasing flags, with the last column cut and first row cut omitted
(`eq:jt`). -/
theorem schur_thickening_eq_flag_det (c : Fin (n + 2) → ℤ) (hc : StrictMono c) (h0 : c 0 = 0)
    (w : ℕ) :
    (thickening w (ribbonFromCuts c hc)).schur =
      (Matrix.of fun i j : Fin (n + 1) => hh (c i.succ + w - c j.castSucc)).det := by
  let P := thickening w (ribbonFromCuts c hc)
  obtain ⟨hx, hz⟩ := P.eq_beta_of_equations
    (x := fun i => c i.rev.succ + w) (z := fun i => c i.rev.castSucc)
    (by simpa using h0)
    (fun i => by
      have h := hc (Fin.castSucc_lt_succ (i := i.rev))
      simp only [P, thickening_r, ribbonFromCuts, ribbonProfile, Nat.cast_add]
      omega)
    (fun i => by simp [P, ribbonFromCuts, ribbonProfile, Fin.rev_succ, Fin.rev_castSucc])
  change P.schur = _
  rw [Profile.schur, ← hx, ← hz, ← Matrix.det_submatrix_equiv_self Fin.revPerm]
  congr 1
  ext i j
  simp

/-- The profile of the composition determined by the period and the outer cuts. -/
noncomputable def parentProfile (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l) :
    Profile (m * (r + 1) + l) :=
  ribbonFromCuts (parentCuts B hb t) (parentCuts_mono B hb t)

/-- The exact full board represents the thickened parent as a polynomial in the native alphabet. -/
theorem schur_parent_eq_det (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l) :
    (thickening B.a (parentProfile B hb t)).schur = (physicalBoard B hb t hh).det := by
  rw [parentProfile, schur_thickening_eq_flag_det _ _ (by rfl)]
  congr 1
  apply Matrix.ext
  intro i j
  exact (physicalBoard_apply B hb t hh i j).symm

/-- Strict rearrangement guarantees the genuine diagonal repeated block is nonsingular. -/
theorem det_G_zero_ne_zero (B : Period (r + 1)) (hb : B.Valid) :
    (G B hh 0).det ≠ 0 := by
  let x (i : Fin (r + 1)) : ℤ := B.a + B.cut i.rev
  let z (i : Fin (r + 1)) : ℤ := B.cut i.rev
  have hz : StrictAnti z := by
    intro i j hij
    change (B.cut j.rev : ℤ) < B.cut i.rev
    exact_mod_cast hb.mono (Fin.rev_lt_rev.mpr hij)
  have hx : StrictAnti x := by
    intro i j hij
    change (B.a : ℤ) + z j < B.a + z i
    exact add_lt_add_right (hz hij) (B.a : ℤ)
  have hle (i : Fin (r + 1)) : z i ≤ x i := by
    dsimp [x, z]
    omega
  have hcoeff := (betaDet_extremal hx hz hle).1
  have he : (G B hh 0).det = betaDet x z := by
    rw [← Matrix.det_submatrix_equiv_self Fin.revPerm]
    congr 1
    ext i j
    simp [G, x, z]
  intro hzero
  rw [he] at hzero
  rw [hzero] at hcoeff
  simp at hcoeff

theorem det_G_zero_map_ne_zero [Field K] (f : Lambda →+* K) (hf : Function.Injective f)
    (B : Period (r + 1)) (hb : B.Valid) : (G B (f ∘ hh) 0).det ≠ 0 := by
  change (f.mapMatrix (G B hh 0)).det ≠ 0
  rw [← f.map_det]
  exact fun h => det_G_zero_ne_zero B hb (hf (h.trans f.map_zero.symm))

/-- The native complement after specialization; only nonsingularity of the specialized
repeated block is needed. -/
theorem cellSchur_parent_complement_of_det_ne_zero [Field K] (f : Lambda →+* K)
    (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l) (hg : (G B (f ∘ hh) 0).det ≠ 0) :
    f (cellSchur (thickening B.a (parentProfile B hb t)).cells) =
      (((-1 : K) ^ (r + 1)) * (G B (f ∘ hh) 0).det) ^ m *
        (outerBoard B t (f ∘ hh)).det := by
  rw [cellSchur_cells, schur_parent_eq_det, f.map_det]
  change (physicalBoard B hb t (f ∘ hh)).det = _
  exact det_physicalBoard B hb t _ (fun j hj => by simp [hh_of_neg hj]) hg

/-- `prop:complement` for the native diagram in any field embedding of the complete alphabet,
in particular its rational function field. -/
theorem cellSchur_parent_complement [Field K] (f : Lambda →+* K) (hf : Function.Injective f)
    (B : Period (r + 1)) (hb : B.Valid) (t : Grid m l) :
    f (cellSchur (thickening B.a (parentProfile B hb t)).cells) =
      (((-1 : K) ^ (r + 1)) * (G B (f ∘ hh) 0).det) ^ m *
        (outerBoard B t (f ∘ hh)).det :=
  cellSchur_parent_complement_of_det_ne_zero f B hb t (det_G_zero_map_ne_zero f hf B hb)

/-- Equality of full outer determinants under a specialization that preserves nonsingularity
of the repeated block; the map need not be injective. -/
theorem det_outerBoard_eq_of_cellSchur_eq_of_det_ne_zero [Field K] (f : Lambda →+* K)
    (B : Period (r + 1)) (hb : B.Valid) (t v : Grid m l) (hg : (G B (f ∘ hh) 0).det ≠ 0)
    (he : cellSchur (thickening B.a (parentProfile B hb t)).cells =
      cellSchur (thickening B.a (parentProfile B hb v)).cells) :
    (outerBoard B t (f ∘ hh)).det = (outerBoard B v (f ∘ hh)).det := by
  have hmap := congrArg f he
  rw [cellSchur_parent_complement_of_det_ne_zero f B hb t hg,
    cellSchur_parent_complement_of_det_ne_zero f B hb v hg] at hmap
  exact mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (by simp)) hg)) hmap

/-- At fixed weight and number of cuts, equality on the native parent cancels the same
nonzero signed repeated-block factor on both sides. -/
theorem det_outerBoard_eq_of_cellSchur_eq [Field K] (f : Lambda →+* K)
    (hf : Function.Injective f) (B : Period (r + 1)) (hb : B.Valid) (t v : Grid m l)
    (he : cellSchur (thickening B.a (parentProfile B hb t)).cells =
      cellSchur (thickening B.a (parentProfile B hb v)).cells) :
    (outerBoard B t (f ∘ hh)).det = (outerBoard B v (f ∘ hh)).det :=
  det_outerBoard_eq_of_cellSchur_eq_of_det_ne_zero f B hb t v (det_G_zero_map_ne_zero f hf B hb) he

end Native

end SkewRibbonThickening.BoundaryBoard
