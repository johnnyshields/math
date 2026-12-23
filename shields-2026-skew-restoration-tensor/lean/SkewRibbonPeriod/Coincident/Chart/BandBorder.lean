-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Chart/BandBorder.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Chart/BandBorder.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Chart/BandBorder.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Chart.PortChain
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The bordered marked-band matrix

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant";
`eq:weighted-seam-ribbon`).

`bandMat L M j0 k0 x` is the `(L+1)`-band matrix with the square block `M` on every diagonal band
and the single port entry `x_{a-b}` at row `(a, j0)` and column `(b, k0)` for `b < a`.  The
coincident source adds one end column (carrying a vector `c` in band `0`) and one end row
(carrying a vector `r` in band `L`), giving the bordered matrix `borderMat`.  For invertible `M`, with
`q = (M⁻¹)_{k0,j0}`,
`det borderMat = (det M)^(L+1) · (M⁻¹ c)_{k0} · (r · M⁻¹ e_{j0}) · W_L(x; q)`
(`det_borderMat`): the entire weighted seam polynomial times the endpoint factors, with
`W_L(x; q) = seamSum x (fun _ => q) 0 L`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix Finset

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The band matrix with block `M` and ports `x_{a-b}` at row `(a, j0)`, column `(b, k0)`. -/
def bandMat (L : ℕ) (M : Matrix n n K) (j0 k0 : n) (x : ℕ → K) :
    Matrix (Fin (L + 1) × n) (Fin (L + 1) × n) K :=
  Matrix.of fun p q => (if p.1 = q.1 then M p.2 q.2 else 0) +
    (if q.1 < p.1 ∧ p.2 = j0 ∧ q.2 = k0 then x ((p.1 : ℕ) - q.1) else 0)

/-- The end column `c` placed at band `0`. -/
def endCol (L : ℕ) (c : n → K) : Matrix (Fin (L + 1) × n) Unit K :=
  Matrix.of fun p _ => if p.1 = 0 then c p.2 else 0

/-- The end row `r` placed at band `L`. -/
def endRow (L : ℕ) (r : n → K) : Matrix Unit (Fin (L + 1) × n) K :=
  Matrix.of fun _ p => if p.1 = Fin.last L then r p.2 else 0

/-- The bordered matrix. -/
def borderMat (L : ℕ) (M : Matrix n n K) (j0 k0 : n) (x : ℕ → K) (c r : n → K) :
    Matrix ((Fin (L + 1) × n) ⊕ Unit) ((Fin (L + 1) × n) ⊕ Unit) K :=
  fromBlocks (bandMat L M j0 k0 x) (endCol L c) (endRow L r) 0

theorem det_bandMat (L : ℕ) (M : Matrix n n K) (j0 k0 : n) (x : ℕ → K) :
    (bandMat L M j0 k0 x).det = M.det ^ (L + 1) := by
  have h : (bandMat L M j0 k0 x)ᵀ.BlockTriangular (fun p => p.1) := by
    intro i j hij
    simp only at hij
    have h1 : i.1 ≠ j.1 := hij.ne'
    have h2 : ¬ (i.1 < j.1) := not_lt.mpr hij.le
    simp [bandMat, transpose_apply, h2, Ne.symm h1]
  rw [← det_transpose, BlockTriangular.det_fintype h]
  have key : ∀ k : Fin (L + 1),
      ((bandMat L M j0 k0 x)ᵀ.toSquareBlock (fun p => p.1) k).det = M.det := by
    intro k
    let e : n ≃ {i : Fin (L + 1) × n // i.1 = k} :=
      { toFun := fun a => ⟨(k, a), rfl⟩
        invFun := fun i => i.1.2
        left_inv := fun a => rfl
        right_inv := by rintro ⟨⟨a, b⟩, h⟩; simp only at h; subst h; rfl }
    rw [← det_submatrix_equiv_self e, ← det_transpose M]
    congr 1
    ext a b
    simp [toSquareBlock, toSquareBlockProp, e, bandMat, transpose_apply]
  simp [key]

section Solve

variable (L : ℕ) (M : Matrix n n K) (j0 k0 : n) (x : ℕ → K) (c r : n → K)

/-- The weights `∑_{b<a} x_{a-b} γ T_b` of the earlier ports read by band `a`. -/
noncomputable def portW (q γ : K) (a : ℕ) : K := ∑ b ∈ range a, x (a - b) * (γ * portT q x b)

/-- The solution of `bandMat · z = endCol c`, band by band. -/
noncomputable def bandSol : Fin (L + 1) × n → K := fun p =>
  ∑ j, M⁻¹ p.2 j * ((if p.1 = 0 then c j else 0) -
    (if j = j0 then portW x (M⁻¹ k0 j0) ((M⁻¹ *ᵥ c) k0) p.1 else 0))

theorem bandSol_port (a : Fin (L + 1)) :
    bandSol L M j0 k0 x c (a, k0) = (M⁻¹ *ᵥ c) k0 * portT (M⁻¹ k0 j0) x a := by
  have h1 : ∑ j, M⁻¹ k0 j * (if a = 0 then c j else 0) =
      if a = 0 then (M⁻¹ *ᵥ c) k0 else 0 := by
    split_ifs
    · simp [mulVec, dotProduct]
    · simp
  have h2 : ∑ j, M⁻¹ k0 j * (if j = j0 then portW x (M⁻¹ k0 j0) ((M⁻¹ *ᵥ c) k0) a else 0) =
      M⁻¹ k0 j0 * portW x (M⁻¹ k0 j0) ((M⁻¹ *ᵥ c) k0) a := by
    simp [Finset.sum_ite_eq']
  have e : bandSol L M j0 k0 x c (a, k0) = (if (a : ℕ) = 0 then (M⁻¹ *ᵥ c) k0 else 0) -
      M⁻¹ k0 j0 * portW x (M⁻¹ k0 j0) ((M⁻¹ *ᵥ c) k0) a := by
    unfold bandSol
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h1, h2]
    simp [Fin.val_eq_zero_iff]
  rw [e, portT_eq (M⁻¹ k0 j0) x a]
  unfold portW
  have hs : ∑ b ∈ range a, x (a - b) * ((M⁻¹ *ᵥ c) k0 * portT (M⁻¹ k0 j0) x b) =
      (M⁻¹ *ᵥ c) k0 * ∑ b ∈ range a, x (a - b) * portT (M⁻¹ k0 j0) x b := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs]
  split_ifs <;> ring

theorem sum_fin_lt (f : ℕ → K) (a : Fin (L + 1)) :
    ∑ b : Fin (L + 1), (if b < a then f b else 0) = ∑ b ∈ range a, f b := by
  have := Fin.sum_univ_eq_sum_range (fun b => if b < (a : ℕ) then f b else 0) (L + 1)
  simp only [Fin.lt_def]
  rw [this, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext b
  simp only [Finset.mem_filter, Finset.mem_range]
  have := a.2
  omega

theorem bandMat_mulVec_sol (hM : M.det ≠ 0) :
    bandMat L M j0 k0 x *ᵥ bandSol L M j0 k0 x c = fun p => if p.1 = 0 then c p.2 else 0 := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
  funext ⟨a, j⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, bandMat, of_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul]
  have p1 : ∑ b : Fin (L + 1), ∑ k, (if a = b then M j k * bandSol L M j0 k0 x c (b, k) else 0) =
      (if a = 0 then c j else 0) -
        (if j = j0 then portW x (M⁻¹ k0 j0) ((M⁻¹ *ᵥ c) k0) a else 0) := by
    have e1 : ∀ b : Fin (L + 1), ∑ k, (if a = b then M j k * bandSol L M j0 k0 x c (b, k) else 0) =
        if a = b then ∑ k, M j k * bandSol L M j0 k0 x c (b, k) else 0 := by
      intro b; split_ifs <;> simp
    simp only [e1, Finset.sum_ite_eq, Finset.mem_univ]
    unfold bandSol
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have e2 : ∀ l, ∑ k, M j k * (M⁻¹ k l * ((if a = 0 then c l else 0) -
        if l = j0 then portW x (M⁻¹ k0 j0) ((M⁻¹ *ᵥ c) k0) a else 0)) =
        (M * M⁻¹) j l * ((if a = 0 then c l else 0) -
        if l = j0 then portW x (M⁻¹ k0 j0) ((M⁻¹ *ᵥ c) k0) a else 0) := by
      intro l
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [e2, hMM, Matrix.one_apply]
    simp
  have p2 : ∑ b : Fin (L + 1), ∑ k, (if b < a ∧ j = j0 ∧ k = k0 then
      x ((a : ℕ) - b) * bandSol L M j0 k0 x c (b, k) else 0) =
      if j = j0 then portW x (M⁻¹ k0 j0) ((M⁻¹ *ᵥ c) k0) a else 0 := by
    have e1 : ∀ b : Fin (L + 1), ∑ k, (if b < a ∧ j = j0 ∧ k = k0 then
        x ((a : ℕ) - b) * bandSol L M j0 k0 x c (b, k) else 0) =
        if j = j0 then (if b < a then x ((a : ℕ) - b) *
          ((M⁻¹ *ᵥ c) k0 * portT (M⁻¹ k0 j0) x b) else 0) else 0 := by
      intro b
      by_cases hj : j = j0
      · by_cases hb : b < a
        · simp [hj, hb, bandSol_port]
        · simp [hj, hb]
      · simp [hj]
    simp only [e1]
    by_cases hj : j = j0
    · simp only [hj, ↓reduceIte]
      rw [sum_fin_lt L (fun b => x ((a : ℕ) - b) * ((M⁻¹ *ᵥ c) k0 * portT (M⁻¹ k0 j0) x b)) a]
      rfl
    · simp [hj]
  rw [p1, p2]
  split_ifs <;> simp

theorem det_borderMat (hM : M.det ≠ 0) (hL : 0 < L) :
    (borderMat L M j0 k0 x c r).det =
      M.det ^ (L + 1) * ((M⁻¹ *ᵥ c) k0) * (r ⬝ᵥ (M⁻¹ *ᵥ Pi.single j0 1)) *
        seamSum x (fun _ => M⁻¹ k0 j0) 0 L := by
  have hA : IsUnit (bandMat L M j0 k0 x).det := by
    rw [det_bandMat]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hM)
  let _ : Invertible (bandMat L M j0 k0 x) := Matrix.invertibleOfIsUnitDet _ hA
  have hz : ⅟(bandMat L M j0 k0 x) *ᵥ
      (fun p : Fin (L + 1) × n => if p.1 = 0 then c p.2 else 0) = bandSol L M j0 k0 x c := by
    rw [← bandMat_mulVec_sol L M j0 k0 x c hM, Matrix.mulVec_mulVec, invOf_mul_self,
      Matrix.one_mulVec]
  have hlast : (Fin.last L : Fin (L + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  unfold borderMat
  rw [det_fromBlocks₁₁, det_bandMat, Matrix.det_unique (n := Unit)]
  have hent : ((0 : Matrix Unit Unit K) - endRow L r * ⅟(bandMat L M j0 k0 x) * endCol L c)
      default default =
      portW x (M⁻¹ k0 j0) ((M⁻¹ *ᵥ c) k0) L * (r ⬝ᵥ (M⁻¹ *ᵥ Pi.single j0 1)) := by
    have e1 : (endRow L r * ⅟(bandMat L M j0 k0 x) * endCol L c) default default =
        ∑ p : Fin (L + 1) × n, (if p.1 = Fin.last L then r p.2 else 0) * bandSol L M j0 k0 x c p := by
      have hmul : ∀ (p : Fin (L + 1) × n) (u : Unit), (⅟(bandMat L M j0 k0 x) * endCol L c) p u =
          (⅟(bandMat L M j0 k0 x) *ᵥ (fun p : Fin (L + 1) × n => if p.1 = 0 then c p.2 else 0)) p := by
        intro p u
        simp [Matrix.mul_apply, mulVec, dotProduct, endCol]
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [hmul, hz, endRow, of_apply]
    have e2 : ∀ k, bandSol L M j0 k0 x c (Fin.last L, k) =
        - (M⁻¹ k j0 * portW x (M⁻¹ k0 j0) ((M⁻¹ *ᵥ c) k0) L) := by
      intro k
      unfold bandSol
      simp only [Fin.val_last, hlast, ↓reduceIte]
      simp [Finset.sum_ite_eq']
    have e3 : (0 : Matrix Unit Unit K) default default = 0 := rfl
    simp only [Matrix.sub_apply, e3, e1, zero_sub]
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul]
    have e4 : ∀ b : Fin (L + 1), ∑ k, (if b = Fin.last L then r k * bandSol L M j0 k0 x c (b, k)
        else 0) = if b = Fin.last L then ∑ k, r k * bandSol L M j0 k0 x c (b, k) else 0 := by
      intro b; split_ifs <;> simp
    simp only [e4, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, e2]
    rw [Matrix.mulVec_single_one, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : M⁻¹.col j0 k = M⁻¹ k j0 := rfl
    rw [hc]; ring
  have hw : portW x (M⁻¹ k0 j0) ((M⁻¹ *ᵥ c) k0) L =
      (M⁻¹ *ᵥ c) k0 * portSum (M⁻¹ k0 j0) x L := by
    unfold portW portSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hent, seamSum_const_eq x _ L hL, hw]
  ring

end Solve

end SkewRibbonPeriod
