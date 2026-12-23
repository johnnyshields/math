-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/BandInverse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/BandInverse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/BandInverse.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The inverse of a band-staircase matrix with varying blocks

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "The full finite inverse is the sum over increasing
band paths", with the diagonal blocks `M(B_i)` varying from band to band.

A square matrix indexed by bands `0, …, L` and an index type `n` has diagonal blocks `M_a`, zero
blocks from a band to a later band, and arbitrary blocks `C a c` from a band `a` to an earlier band
`c < a` (`stairMat`).  When every `M_a` has unit determinant its inverse is the matrix of blocks
`stairInvBlock`, given by the recursion on the last step of a path:
`X_{a,a} = M_a⁻¹`, `X_{a,b} = - M_a⁻¹ ∑_{b ≤ c < a} C_{a,c} X_{c,b}` for `b < a`, zero for `a < b`
(`stairMat_mul_stairInv`, `stairInv_mul_stairMat`).  Unrolled, `X_{a,b}` is the signed sum over
increasing paths `b = i₀ < ⋯ < i_k = a` of `M_{i_k}⁻¹ C_{i_k,i_{k-1}} M_{i_{k-1}}⁻¹ ⋯ C_{i₁,i₀}
M_{i₀}⁻¹`.

For the rank-one couplings of the marked-band matrix, `C a c = x_{a-c} E_{j₀,k₀}`, the row `k₀` of
`X_{a,b}` is `t_{b,a}` times the row `k₀` of `M_b⁻¹`, where `t` solves the weighted port recursion
with the varying port ratios `q_a = (M_a⁻¹)_{k₀,j₀}` (`stairInv_row_rankOne`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix Finset

variable {K : Type*} [CommRing K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The blocks of the inverse of a band-staircase matrix, by the last step of the path. -/
noncomputable def stairInvBlock (M : ℕ → Matrix n n K) (C : ℕ → ℕ → Matrix n n K) :
    ℕ → ℕ → Matrix n n K
  | a, b =>
    if a < b then 0
    else if a = b then (M a)⁻¹
    else -((M a)⁻¹ * ∑ c ∈ (Finset.Ico b a).attach, C a c.1 * stairInvBlock M C c.1 b)
termination_by a => a
decreasing_by exact (Finset.mem_Ico.mp c.2).2

theorem stairInvBlock_lt (M : ℕ → Matrix n n K) (C : ℕ → ℕ → Matrix n n K) {a b : ℕ} (h : a < b) :
    stairInvBlock M C a b = 0 := by
  rw [stairInvBlock]; simp [h]

theorem stairInvBlock_self (M : ℕ → Matrix n n K) (C : ℕ → ℕ → Matrix n n K) (a : ℕ) :
    stairInvBlock M C a a = (M a)⁻¹ := by
  rw [stairInvBlock]; simp

theorem stairInvBlock_gt (M : ℕ → Matrix n n K) (C : ℕ → ℕ → Matrix n n K) {a b : ℕ} (h : b < a) :
    stairInvBlock M C a b =
      -((M a)⁻¹ * ∑ c ∈ Finset.Ico b a, C a c * stairInvBlock M C c b) := by
  rw [stairInvBlock, if_neg (by omega), if_neg (by omega)]
  congr 2
  exact Finset.sum_attach (Finset.Ico b a) (fun c => C a c * stairInvBlock M C c b)

/-- The band-staircase matrix: diagonal blocks `M a`, blocks `C a c` from a band to an earlier
band, zero from a band to a later one. -/
def stairMat (L : ℕ) (M : ℕ → Matrix n n K) (C : ℕ → ℕ → Matrix n n K) :
    Matrix (Fin (L + 1) × n) (Fin (L + 1) × n) K :=
  Matrix.of fun p q =>
    if (p.1 : ℕ) = q.1 then M p.1 p.2 q.2
    else if (q.1 : ℕ) < p.1 then C p.1 q.1 p.2 q.2 else 0

/-- The candidate inverse: the blocks `stairInvBlock`. -/
noncomputable def stairInv (L : ℕ) (M : ℕ → Matrix n n K) (C : ℕ → ℕ → Matrix n n K) :
    Matrix (Fin (L + 1) × n) (Fin (L + 1) × n) K :=
  Matrix.of fun p q => stairInvBlock M C p.1 q.1 p.2 q.2

/-- The block `(a, c)` of the band-staircase matrix. -/
def stairBlock (M : ℕ → Matrix n n K) (C : ℕ → ℕ → Matrix n n K) (a c : ℕ) : Matrix n n K :=
  if a = c then M a else if c < a then C a c else 0

theorem stairBlock_mul_row (L : ℕ) (M : ℕ → Matrix n n K) (C : ℕ → ℕ → Matrix n n K) {a : ℕ}
    (ha : a ≤ L) (b : ℕ) :
    ∑ c ∈ Finset.range (L + 1), stairBlock M C a c * stairInvBlock M C c b =
      M a * stairInvBlock M C a b + ∑ c ∈ Finset.range a, C a c * stairInvBlock M C c b := by
  have h1 : ∑ c ∈ Finset.range (L + 1), stairBlock M C a c * stairInvBlock M C c b =
      ∑ c ∈ Finset.range (a + 1), stairBlock M C a c * stairInvBlock M C c b := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro c _ hc
    have : ¬ c < a + 1 := by simpa using hc
    simp [stairBlock, show a ≠ c by omega, show ¬ c < a by omega]
  rw [h1, Finset.sum_range_succ, add_comm]
  congr 1
  · simp [stairBlock]
  · refine Finset.sum_congr rfl fun c hc => ?_
    have := Finset.mem_range.mp hc
    simp [stairBlock, show a ≠ c by omega, this]

theorem stairBlock_mul (L : ℕ) (M : ℕ → Matrix n n K) (C : ℕ → ℕ → Matrix n n K)
    (hM : ∀ a ≤ L, IsUnit (M a).det) {a : ℕ} (ha : a ≤ L) (b : ℕ) :
    ∑ c ∈ Finset.range (L + 1), stairBlock M C a c * stairInvBlock M C c b =
      if a = b then 1 else 0 := by
  rw [stairBlock_mul_row L M C ha]
  have hinv : M a * (M a)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (hM a ha)
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [stairInvBlock_lt M C hab, if_neg (by omega), Matrix.mul_zero, zero_add]
    exact Finset.sum_eq_zero fun c hc => by
      rw [stairInvBlock_lt M C (by have := Finset.mem_range.mp hc; omega), Matrix.mul_zero]
  · subst hab
    rw [stairInvBlock_self, hinv, if_pos rfl]
    have : ∑ c ∈ Finset.range a, C a c * stairInvBlock M C c a = 0 :=
      Finset.sum_eq_zero fun c hc => by
        rw [stairInvBlock_lt M C (by have := Finset.mem_range.mp hc; omega), Matrix.mul_zero]
    rw [this, add_zero]
  · rw [stairInvBlock_gt M C hab, if_neg (by omega)]
    have hsplit : ∑ c ∈ Finset.range a, C a c * stairInvBlock M C c b =
        ∑ c ∈ Finset.Ico b a, C a c * stairInvBlock M C c b := by
      rw [← Finset.sum_range_add_sum_Ico _ hab.le]
      have : ∑ c ∈ Finset.range b, C a c * stairInvBlock M C c b = 0 :=
        Finset.sum_eq_zero fun c hc => by
          rw [stairInvBlock_lt M C (by have := Finset.mem_range.mp hc; omega), Matrix.mul_zero]
      rw [this, zero_add]
    rw [hsplit, Matrix.mul_neg, ← Matrix.mul_assoc, hinv, Matrix.one_mul, neg_add_cancel]

theorem stairMat_mul_stairInv (L : ℕ) (M : ℕ → Matrix n n K) (C : ℕ → ℕ → Matrix n n K)
    (hM : ∀ a ≤ L, IsUnit (M a).det) :
    stairMat L M C * stairInv L M C = 1 := by
  ext ⟨a, r⟩ ⟨b, s⟩
  have key := stairBlock_mul L M C hM (a := a) (by omega) b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hblk : ∀ c : Fin (L + 1), ∑ t : n, stairMat L M C (a, r) (c, t) * stairInv L M C (c, t) (b, s)
      = (stairBlock M C a c * stairInvBlock M C c b) r s := by
    intro c
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [stairMat, stairInv, stairBlock, Matrix.of_apply]
    split_ifs <;> simp
  simp only [hblk]
  have : ∑ c : Fin (L + 1), (stairBlock M C a c * stairInvBlock M C c b) r s =
      (∑ c ∈ Finset.range (L + 1), stairBlock M C a c * stairInvBlock M C c b) r s := by
    rw [Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range
      (fun c => (stairBlock M C a c * stairInvBlock M C c b) r s) (L + 1)]
  rw [this, key]
  by_cases hab : (a : ℕ) = b
  · have : a = b := Fin.ext hab
    subst this
    simp [Matrix.one_apply]
  · have : a ≠ b := fun h => hab (congrArg Fin.val h)
    simp [hab, this]

theorem stairInv_mul_stairMat (L : ℕ) (M : ℕ → Matrix n n K) (C : ℕ → ℕ → Matrix n n K)
    (hM : ∀ a ≤ L, IsUnit (M a).det) :
    stairInv L M C * stairMat L M C = 1 :=
  mul_eq_one_comm.mp (stairMat_mul_stairInv L M C hM)

/-- The inverse of the band-staircase matrix is the matrix of the blocks `stairInvBlock`. -/
theorem stairMat_inv (L : ℕ) (M : ℕ → Matrix n n K) (C : ℕ → ℕ → Matrix n n K)
    (hM : ∀ a ≤ L, IsUnit (M a).det) :
    (stairMat L M C)⁻¹ = stairInv L M C := by
  apply Matrix.inv_eq_right_inv
  exact stairMat_mul_stairInv L M C hM

/-! ### Rank-one couplings -/

/-- The rank-one coupling `x · E_{j₀,k₀}` of the marked-band matrix: the single entry `x` at row
`j₀` and column `k₀`. -/
def rankOne (j0 k0 : n) (x : K) : Matrix n n K :=
  Matrix.of fun r s => if r = j0 ∧ s = k0 then x else 0

/-- The weighted port recursion with varying port ratios `q a`:
`t_{b,a} = 0` for `a < b`, `t_{b,b} = 1`, and
`t_{b,a} = - q_a ∑_{b ≤ c < a} x_{a-c} t_{b,c}` for `b < a`. -/
noncomputable def portTV (q x : ℕ → K) (b : ℕ) : ℕ → K
  | a =>
    if a < b then 0
    else if a = b then 1
    else -(q a * ∑ c ∈ (Finset.Ico b a).attach, x (a - c.1) * portTV q x b c.1)
termination_by a => a
decreasing_by exact (Finset.mem_Ico.mp c.2).2

theorem portTV_lt (q x : ℕ → K) {a b : ℕ} (h : a < b) : portTV q x b a = 0 := by
  rw [portTV]; simp [h]

theorem portTV_self (q x : ℕ → K) (b : ℕ) : portTV q x b b = 1 := by
  rw [portTV]; simp

theorem portTV_gt (q x : ℕ → K) {a b : ℕ} (h : b < a) :
    portTV q x b a = -(q a * ∑ c ∈ Finset.Ico b a, x (a - c) * portTV q x b c) := by
  rw [portTV, if_neg (by omega), if_neg (by omega)]
  congr 2
  exact Finset.sum_attach (Finset.Ico b a) (fun c => x (a - c) * portTV q x b c)

theorem rankOne_mul_apply (j0 k0 : n) (c : K) (Y : Matrix n n K) (t s : n) :
    (rankOne j0 k0 c * Y) t s = if t = j0 then c * Y k0 s else 0 := by
  simp only [Matrix.mul_apply, rankOne, Matrix.of_apply, ite_and]
  by_cases ht : t = j0
  · simp [ht]
  · simp [ht]

/-- **The inverse of the rank-one band matrix, row `k₀`.**  For the couplings
`C a c = x_{a-c} E_{j₀,k₀}`, the row `k₀` of the block `(a, b)` of the inverse is `t_{b,a}` times
the row `k₀` of `M_b⁻¹`, where `t` is the port recursion with the varying ratios
`q a = (M_a⁻¹)_{k₀,j₀}`. -/
theorem stairInvBlock_row_rankOne (M : ℕ → Matrix n n K) (x : ℕ → K) (j0 k0 : n) :
    ∀ a b : ℕ, ∀ s : n,
      stairInvBlock M (fun a c => rankOne j0 k0 (x (a - c))) a b k0 s =
        portTV (fun a => (M a)⁻¹ k0 j0) x b a * (M b)⁻¹ k0 s := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b s
    rcases lt_trichotomy a b with hab | hab | hab
    · rw [stairInvBlock_lt _ _ hab, portTV_lt _ _ hab]; simp
    · subst hab; rw [stairInvBlock_self, portTV_self, one_mul]
    · rw [stairInvBlock_gt _ _ hab, portTV_gt _ _ hab]
      simp only [Matrix.neg_apply, Matrix.mul_apply]
      have h1 : ∀ t, (∑ c ∈ Finset.Ico b a,
          rankOne j0 k0 (x (a - c)) * stairInvBlock M (fun a c => rankOne j0 k0 (x (a - c))) c b)
            t s = if t = j0 then
              ∑ c ∈ Finset.Ico b a, x (a - c) *
                (portTV (fun a => (M a)⁻¹ k0 j0) x b c * (M b)⁻¹ k0 s) else 0 := by
        intro t
        rw [Matrix.sum_apply t s (Finset.Ico b a)]
        simp only [rankOne_mul_apply]
        by_cases ht : t = j0
        · simp only [ht, if_true]
          refine Finset.sum_congr rfl fun c hc => ?_
          rw [ih c (Finset.mem_Ico.mp hc).2 b s]
        · simp [ht]
      simp only [h1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [Finset.mul_sum, Finset.mul_sum]
      simp only [neg_mul, neg_inj]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring

/-! ### The determinant -/

theorem det_stairMat (L : ℕ) (M : ℕ → Matrix n n K) (C : ℕ → ℕ → Matrix n n K) :
    (stairMat L M C).det = ∏ a : Fin (L + 1), (M a).det := by
  have h : (stairMat L M C)ᵀ.BlockTriangular (fun p => p.1) := by
    intro i j hij
    simp only at hij
    have h1 : (i.1 : ℕ) ≠ j.1 := fun h => hij.ne' (Fin.ext h)
    have h3 : ¬ (i.1 < j.1) := not_lt.mpr hij.le
    simp [stairMat, transpose_apply, h3, Ne.symm h1]
  rw [← det_transpose, BlockTriangular.det_fintype h]
  refine Finset.prod_congr rfl fun k _ => ?_
  let e : n ≃ {i : Fin (L + 1) × n // i.1 = k} :=
    { toFun := fun a => ⟨(k, a), rfl⟩
      invFun := fun i => i.1.2
      left_inv := fun a => rfl
      right_inv := by rintro ⟨⟨a, b⟩, h⟩; simp only at h; subst h; rfl }
  rw [← det_submatrix_equiv_self e, ← det_transpose (M k)]
  congr 1
  ext a b
  simp [toSquareBlock, toSquareBlockProp, e, stairMat, transpose_apply]

/-! ### The bordered determinant with varying blocks -/

/-- The end column `c` placed at band `0`. -/
def stairEndCol (L : ℕ) (c : n → K) : Matrix (Fin (L + 1) × n) Unit K :=
  Matrix.of fun p _ => if (p.1 : ℕ) = 0 then c p.2 else 0

/-- The end row `r` placed at band `L`. -/
def stairEndRow (L : ℕ) (r : n → K) : Matrix Unit (Fin (L + 1) × n) K :=
  Matrix.of fun _ p => if (p.1 : ℕ) = L then r p.2 else 0

/-- The bordered rank-one band matrix. -/
def stairBorder (L : ℕ) (M : ℕ → Matrix n n K) (x : ℕ → K) (j0 k0 : n) (c r : n → K) :
    Matrix ((Fin (L + 1) × n) ⊕ Unit) ((Fin (L + 1) × n) ⊕ Unit) K :=
  fromBlocks (stairMat L M (fun a b => rankOne j0 k0 (x (a - b)))) (stairEndCol L c)
    (stairEndRow L r) 0

/-- The entry `(L, 0)` of the inverse of the rank-one band matrix, `L > 0`. -/
theorem stairInvBlock_last_zero (M : ℕ → Matrix n n K) (x : ℕ → K) (j0 k0 : n) {L : ℕ}
    (hL : 0 < L) (i j : n) :
    stairInvBlock M (fun a c => rankOne j0 k0 (x (a - c))) L 0 i j =
      -((M L)⁻¹ i j0 * ((∑ c ∈ Finset.range L,
        x (L - c) * portTV (fun a => (M a)⁻¹ k0 j0) x 0 c) * (M 0)⁻¹ k0 j)) := by
  rw [stairInvBlock_gt _ _ hL]
  simp only [Matrix.neg_apply, Matrix.mul_apply, neg_inj]
  have h1 : ∀ t, (∑ c ∈ Finset.Ico 0 L, rankOne j0 k0 (x (L - c)) *
      stairInvBlock M (fun a c => rankOne j0 k0 (x (a - c))) c 0) t j =
        if t = j0 then ∑ c ∈ Finset.Ico 0 L, x (L - c) *
          (portTV (fun a => (M a)⁻¹ k0 j0) x 0 c * (M 0)⁻¹ k0 j) else 0 := by
    intro t
    rw [Matrix.sum_apply t j (Finset.Ico 0 L)]
    simp only [rankOne_mul_apply]
    by_cases ht : t = j0
    · simp only [ht, if_true]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [stairInvBlock_row_rankOne]
    · simp [ht]
  simp only [h1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.range_eq_Ico, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem stairEnds_apply (L : ℕ) (M : ℕ → Matrix n n K) (C : ℕ → ℕ → Matrix n n K) (c r : n → K) :
    (stairEndRow L r * stairInv L M C * stairEndCol L c) () () =
      ∑ i : n, ∑ j : n, r i * stairInvBlock M C L 0 i j * c j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, stairEndRow, stairEndCol, stairInv,
    Matrix.of_apply]
  have hA : ∀ (x : Fin (L + 1)) (x1 : n),
      ∑ x2 : Fin (L + 1), ∑ x3 : n, (if (x2 : ℕ) = L then r x3 else 0) *
        stairInvBlock M C (x2 : ℕ) (x : ℕ) x3 x1 =
      ∑ x3 : n, r x3 * stairInvBlock M C L (x : ℕ) x3 x1 := by
    intro x x1
    rw [Finset.sum_eq_single (Fin.last L)]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ L := fun h => hb (Fin.ext (by simpa using h))
      simp [this]
    · simp
  simp only [hA]
  rw [Finset.sum_eq_single (0 : Fin (L + 1))]
  · simp only [Fin.val_zero, if_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext (by simpa using h))
    simp [this]
  · simp

/-- **The bordered determinant with varying blocks.**  For the rank-one band matrix bordered by an
end column `c` at band `0` and an end row `r` at band `L`, with every `M_a` of unit determinant,
`det = (∏ det M_a) · (M_0⁻¹ c)_{k₀} · (r · M_L⁻¹ e_{j₀}) · ∑_{c<L} x_{L-c} t_{0,c}`, where `t` is the
port recursion with the varying ratios `q_a = (M_a⁻¹)_{k₀,j₀}`. -/
theorem det_stairBorder (L : ℕ) (M : ℕ → Matrix n n K) (x : ℕ → K) (j0 k0 : n) (c r : n → K)
    (hM : ∀ a ≤ L, IsUnit (M a).det) (hL : 0 < L) :
    (stairBorder L M x j0 k0 c r).det =
      (∏ a : Fin (L + 1), (M a).det) *
        (((M 0)⁻¹ *ᵥ c) k0 * (r ⬝ᵥ ((M L)⁻¹ *ᵥ Pi.single j0 1)) *
          ∑ c' ∈ Finset.range L, x (L - c') * portTV (fun a => (M a)⁻¹ k0 j0) x 0 c') := by
  set C : ℕ → ℕ → Matrix n n K := fun a b => rankOne j0 k0 (x (a - b)) with hC
  have hA : IsUnit (stairMat L M C).det := by
    rw [det_stairMat]
    exact Finset.prod_induction _ IsUnit (fun a b => IsUnit.mul) isUnit_one
      (fun a _ => hM a (by have := a.2; omega))
  let _ : Invertible (stairMat L M C) := Matrix.invertibleOfIsUnitDet _ hA
  have hinv : ⅟(stairMat L M C) = stairInv L M C := by
    rw [invOf_eq_nonsing_inv]; exact stairMat_inv L M C hM
  unfold stairBorder
  rw [det_fromBlocks₁₁, det_stairMat, Matrix.det_unique, Matrix.sub_apply, Matrix.zero_apply,
    hinv, stairEnds_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [zero_sub, ← Finset.sum_neg_distrib]
  simp only [hC, stairInvBlock_last_zero M x j0 k0 hL]
  generalize (∑ c ∈ Finset.range L, x (L - c) * portTV (fun a => (M a)⁻¹ k0 j0) x 0 c) = S
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end SkewRibbonPeriod
