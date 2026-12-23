/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three-block solves for a block-triangular system

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The whole terminal transfer»
(`sec:periodic-exchange`, `sc:middle-transfer`, `sc:whole-terminal-transfer`).

For a square matrix `T` on `Fin n`, a block code `b : Fin n → Fin 3` (the three intervals
`[0,l]`, `(l,u]`, `(u,M]` carry the codes `0`, `1`, `2`) and a column of `T` vanishing from an
earlier block into a later one, this module solves `T g = -f` block by block and expands the
bilinear pairing `φ ⬝ g` with a row `φ`: the pairing is the outer term minus the transfer
`ρ` of `sc:whole-terminal-transfer`.  It also gives the product formula for `det T`.
Everything is stated for raw data (a matrix, a column, a row, a block code) over a field.
Sorry-free.
-/

namespace SkewCoframeRigidity.Transfer

open Matrix

variable {L : Type*} {n : ℕ}

/-- The indices of the block with code `k`. -/
abbrev BlockIdx (b : Fin n → Fin 3) (k : Fin 3) : Type := {i : Fin n // b i = k}

/-- Restriction of a vector to the block with code `k`. -/
def restr (b : Fin n → Fin 3) (k : Fin 3) (v : Fin n → L) : BlockIdx b k → L :=
  fun i => v i.1

/-- The block of a matrix with rows in block `k` and columns in block `k'`. -/
def cross [Zero L] (T : Matrix (Fin n) (Fin n) L) (b : Fin n → Fin 3) (k k' : Fin 3) :
    Matrix (BlockIdx b k) (BlockIdx b k') L :=
  Matrix.of fun i j => T i.1 j.1

theorem cross_self [Zero L] (T : Matrix (Fin n) (Fin n) L) (b : Fin n → Fin 3) (k : Fin 3) :
    cross T b k k = T.toSquareBlock b k := rfl

theorem sum_blocks [AddCommMonoid L] (b : Fin n → Fin 3) (F : Fin n → L) :
    ∑ i, F i = ∑ i : BlockIdx b 0, F i + ∑ i : BlockIdx b 1, F i + ∑ i : BlockIdx b 2, F i := by
  rw [← Fintype.sum_fiberwise b F]
  simp [Fin.sum_univ_three]

section Solve

variable [CommRing L] (T : Matrix (Fin n) (Fin n) L) (b : Fin n → Fin 3) (g : Fin n → L)

theorem mulVec_block (k : Fin 3) (i : BlockIdx b k) :
    (T *ᵥ g) i.1 = (cross T b k 0 *ᵥ restr b 0 g) i + (cross T b k 1 *ᵥ restr b 1 g) i
      + (cross T b k 2 *ᵥ restr b 2 g) i := by
  simp only [mulVec, dotProduct, cross, restr, Matrix.of_apply]
  exact sum_blocks b (fun j => T i.1 j * g j)

/-- A block row sees no column of a later block. -/
theorem cross_mulVec_eq_zero (hT : ∀ i j, b i < b j → T i j = 0) (k k' : Fin 3) (hk : k < k')
    (w : BlockIdx b k' → L)
    (i : BlockIdx b k) : (cross T b k k' *ᵥ w) i = 0 := by
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  have : b i.1 < b j.1 := by rw [i.2, j.2]; exact hk
  simp [cross, hT _ _ this]

theorem solve0 (hT : ∀ i j, b i < b j → T i j = 0) (f : Fin n → L) (hg : T *ᵥ g = -f) :
    cross T b 0 0 *ᵥ restr b 0 g = -restr b 0 f := by
  funext i
  have h1 := congrFun hg i.1
  rw [mulVec_block T b g 0 i, cross_mulVec_eq_zero T b hT 0 1 (by decide) _ i,
    cross_mulVec_eq_zero T b hT 0 2 (by decide) _ i, add_zero, add_zero] at h1
  simpa [restr] using h1

theorem solve1 (hT : ∀ i j, b i < b j → T i j = 0) (f : Fin n → L) (hg : T *ᵥ g = -f) :
    cross T b 1 0 *ᵥ restr b 0 g + cross T b 1 1 *ᵥ restr b 1 g = -restr b 1 f := by
  funext i
  have h1 := congrFun hg i.1
  rw [mulVec_block T b g 1 i, cross_mulVec_eq_zero T b hT 1 2 (by decide) _ i, add_zero] at h1
  simpa [restr] using h1

theorem solve2 (f : Fin n → L) (hg : T *ᵥ g = -f) :
    cross T b 2 0 *ᵥ restr b 0 g + cross T b 2 1 *ᵥ restr b 1 g + cross T b 2 2 *ᵥ restr b 2 g
      = -restr b 2 f := by
  funext i
  have h1 := congrFun hg i.1
  rw [mulVec_block T b g 2 i] at h1
  simpa [restr] using h1

end Solve

section Determinant

variable [CommRing L] (T : Matrix (Fin n) (Fin n) L) (b : Fin n → Fin 3)

/-- The determinant of a block-triangular matrix is the product of its three diagonal blocks. -/
theorem det_threeBlock (hT : ∀ i j, b i < b j → T i j = 0) :
    T.det = (cross T b 0 0).det * (cross T b 1 1).det * (cross T b 2 2).det := by
  have hbt : T.BlockTriangular (fun i => OrderDual.toDual (b i)) :=
    fun i j hij => hT i j (OrderDual.toDual_lt_toDual.mp hij)
  rw [hbt.det_fintype, ← Equiv.prod_comp (OrderDual.toDual : Fin 3 ≃ (Fin 3)ᵒᵈ),
    Fin.prod_univ_three]
  rfl

/-- A one-element diagonal block has determinant the diagonal entry. -/
theorem det_cross_of_unique (k : Fin 3) (x : Fin n) (hx : b x = k)
    (hall : ∀ y, b y = k → y = x) : (cross T b k k).det = T x x := by
  have hc : Fintype.card (BlockIdx b k) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨x, hx⟩, fun y => Subtype.ext (hall y.1 y.2)⟩
  rw [Matrix.det_eq_elem_of_card_eq_one hc ⟨x, hx⟩]
  rfl

end Determinant

section Transfer

variable [Field L] (T : Matrix (Fin n) (Fin n) L) (f φ : Fin n → L) (b : Fin n → Fin 3)

/-- The left solve `u_L = -T_L⁻¹ f_L`. -/
noncomputable def leftSolve : BlockIdx b 0 → L :=
  -((cross T b 0 0)⁻¹ *ᵥ restr b 0 f)

/-- The transfer `ρ = (b - c T_R⁻¹ Q) T_m⁻¹ (f_m + P u_L)` of `sc:whole-terminal-transfer`,
for the proper matrix `T`, the column zero `f` and the row `φ` of the terminal row. -/
noncomputable def transfer : L :=
  (restr b 1 φ - ((restr b 2 φ ᵥ* (cross T b 2 2)⁻¹) ᵥ* cross T b 2 1)) ⬝ᵥ
    ((cross T b 1 1)⁻¹ *ᵥ (restr b 1 f + cross T b 1 0 *ᵥ leftSolve T f b))

/-- The part of the normalized terminal value independent of the middle flags:
`(a - c T_R⁻¹ R) u_L - c T_R⁻¹ f_R`. -/
noncomputable def outerTerm : L :=
  (restr b 0 φ - ((restr b 2 φ ᵥ* (cross T b 2 2)⁻¹) ᵥ* cross T b 2 0)) ⬝ᵥ leftSolve T f b
    - (restr b 2 φ ᵥ* (cross T b 2 2)⁻¹) ⬝ᵥ restr b 2 f

theorem eq_inv_mulVec {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m L}
    (hA : A.det ≠ 0) {x y : m → L} (h : A *ᵥ x = y) : x = A⁻¹ *ᵥ y := by
  rw [← h, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]

/-- The pairing of the terminal row with a solution of `T g = -f` is the outer term minus the
transfer. -/
theorem dotProduct_solution (hT : ∀ i j, b i < b j → T i j = 0)
    (h0 : (cross T b 0 0).det ≠ 0) (h1 : (cross T b 1 1).det ≠ 0) (h2 : (cross T b 2 2).det ≠ 0)
    (g : Fin n → L) (hg : T *ᵥ g = -f) :
    φ ⬝ᵥ g = outerTerm T f φ b - transfer T f φ b := by
  have e0 := solve0 T b g hT f hg
  have e1 := solve1 T b g hT f hg
  have e2 := solve2 T b g f hg
  have g0 : restr b 0 g = leftSolve T f b := by
    rw [eq_inv_mulVec h0 e0, leftSolve, mulVec_neg]
  have g1 : restr b 1 g = -((cross T b 1 1)⁻¹ *ᵥ (restr b 1 f + cross T b 1 0 *ᵥ restr b 0 g)) := by
    rw [← mulVec_neg]
    apply eq_inv_mulVec h1
    linear_combination e1
  have g2 : restr b 2 g = -((cross T b 2 2)⁻¹ *ᵥ (restr b 2 f + cross T b 2 0 *ᵥ restr b 0 g
      + cross T b 2 1 *ᵥ restr b 1 g)) := by
    rw [← mulVec_neg]
    apply eq_inv_mulVec h2
    linear_combination e2
  have hsum : φ ⬝ᵥ g = restr b 0 φ ⬝ᵥ restr b 0 g + restr b 1 φ ⬝ᵥ restr b 1 g
      + restr b 2 φ ⬝ᵥ restr b 2 g := by
    simp only [dotProduct, restr]
    exact sum_blocks b (fun i => φ i * g i)
  unfold outerTerm transfer
  rw [← g0, hsum, g2]
  rw [g1]
  simp only [dotProduct_neg, dotProduct_add, dotProduct_mulVec, sub_dotProduct, vecMul_vecMul,
    sub_vecMul, Matrix.mul_assoc]
  abel

end Transfer

end SkewCoframeRigidity.Transfer
