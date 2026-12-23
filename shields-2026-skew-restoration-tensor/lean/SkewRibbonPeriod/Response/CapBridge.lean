-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/CapBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/CapBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/CapBridge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.BlockInverse
import SkewRibbonPeriod.Response.GradientProduct
import Mathlib.Logic.Equiv.Finset

/-!
# From index sets to core-and-unit blocks

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response`, `eq:vacancy-resolvent`) and section "The complete
scalar and its second channel" (`sec:response`, `lem:boolean`).

The matrix `(h_{i-j})` with `h_0 = ν` on rows `I₀ ∪ Z` and columns `C₀ ∪ Z`, where the core lists
`I₀`, `C₀` and the unit set `Z` are pairwise disjoint in the sense that `Z` meets neither core list
and the core lists are disjoint, is the block matrix `retMat A X Y E` of `BlockInverse`, after
identifying the core rows with the core columns through a bijection.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Matrix HahnSeries SkewGluing

/-- The constant value `h_z` for `z ≠ 0` (`h_z = 0` for `z < 0`). -/
noncomputable def hK (z : ℤ) : LamK := if 0 < z then iota (hh z) else 0

/-- The Jacobi--Trudi entry as a Laurent series, with `h_0 = ν`. -/
noncomputable def hnu (z : ℤ) : HahnSeries ℤ LamK := if z = 0 then nuS else cK (hK z)

theorem hnu_of_ne {z : ℤ} (h : z ≠ 0) : hnu z = cK (hK z) := by unfold hnu; rw [if_neg h]

theorem hnu_zero : hnu 0 = nuS := by unfold hnu; rw [if_pos rfl]

theorem hnu_of_neg {z : ℤ} (h : z < 0) : hnu z = 0 := by
  rw [hnu_of_ne (by omega)]
  unfold hK; rw [if_neg (by omega)]; simp

/-- The data of a return block: core rows `I₀`, core columns `C₀`, units `Z`. -/
structure ProjSetup where
  I₀ : Finset ℤ
  C₀ : Finset ℤ
  Z : Finset ℤ
  hIZ : Disjoint I₀ Z
  hCZ : Disjoint C₀ Z
  hIC : Disjoint I₀ C₀
  e : I₀ ≃ C₀

namespace ProjSetup

variable (S : ProjSetup)

/-- The core block `A i i' = h_{i - e i'}`. -/
noncomputable def A : Matrix S.I₀ S.I₀ LamK := Matrix.of fun i i' => hK (i - (S.e i' : ℤ))

/-- The core-to-unit block. -/
noncomputable def X : Matrix S.I₀ S.Z LamK := Matrix.of fun i z => hK (i - z)

/-- The unit-to-core block. -/
noncomputable def Y : Matrix S.Z S.I₀ LamK := Matrix.of fun z i' => hK (z - (S.e i' : ℤ))

/-- The constant part of the unit block. -/
noncomputable def E : Matrix S.Z S.Z LamK := Matrix.of fun z z' => if z = z' then 0 else hK (z - z')

/-- The row equivalence. -/
def rowEquiv : S.I₀ ⊕ S.Z ≃ ↥(S.I₀ ∪ S.Z) := Equiv.Finset.union S.I₀ S.Z S.hIZ

/-- The column equivalence (core columns through `e`). -/
def colEquiv : S.I₀ ⊕ S.Z ≃ ↥(S.C₀ ∪ S.Z) :=
  (Equiv.sumCongr S.e (Equiv.refl S.Z)).trans (Equiv.Finset.union S.C₀ S.Z S.hCZ)

/-- The return matrix on the row set `I₀ ∪ Z` and column set `C₀ ∪ Z`. -/
noncomputable def mat : Matrix ↥(S.I₀ ∪ S.Z) ↥(S.C₀ ∪ S.Z) (HahnSeries ℤ LamK) :=
  Matrix.of fun i j => hnu ((i : ℤ) - j)

theorem mat_submatrix : S.mat.submatrix S.rowEquiv S.colEquiv = retMat S.A S.X S.Y S.E := by
  ext a b
  rcases a with i | z <;> rcases b with i' | z'
  · have : (i : ℤ) - (S.e i' : ℤ) ≠ 0 := by
      intro h
      have : (i : ℤ) = (S.e i' : ℤ) := by omega
      exact (Finset.disjoint_left.mp S.hIC) i.2 (this ▸ (S.e i').2)
    simp [mat, retMat, rowEquiv, colEquiv, A, hnu_of_ne this]
  · have : (i : ℤ) - (z' : ℤ) ≠ 0 := by
      intro h
      have : (i : ℤ) = (z' : ℤ) := by omega
      exact (Finset.disjoint_left.mp S.hIZ) i.2 (this ▸ z'.2)
    simp [mat, retMat, rowEquiv, colEquiv, X, hnu_of_ne this]
  · have : (z : ℤ) - (S.e i' : ℤ) ≠ 0 := by
      intro h
      have : (z : ℤ) = (S.e i' : ℤ) := by omega
      exact (Finset.disjoint_left.mp S.hCZ) (this ▸ (S.e i').2) z.2
    simp [mat, retMat, rowEquiv, colEquiv, Y, hnu_of_ne this]
  · by_cases hz : z = z'
    · subst hz
      simp [mat, retMat, rowEquiv, colEquiv, E, hnu_zero, nuAdd, Matrix.one_apply]
    · have : (z : ℤ) - (z' : ℤ) ≠ 0 := fun h => hz (Subtype.ext (by omega))
      simp [mat, retMat, rowEquiv, colEquiv, E, hnu_of_ne this, nuAdd, hz, Matrix.one_apply]

/-- `y` solves the projection problem `y · H[R, C] = v` on the row set `I₀ ∪ Z`, column set
`C₀ ∪ Z`: supported on the rows and matching `v` on the columns. -/
def IsProj (v y : ℤ → HahnSeries ℤ LamK) : Prop :=
  (∀ i, i ∉ S.I₀ ∪ S.Z → y i = 0) ∧
    ∀ j ∈ S.C₀ ∪ S.Z, ∑ i ∈ S.I₀ ∪ S.Z, y i * hnu (i - j) = v j

/-- The solution vector built from a block vector. -/
noncomputable def lift (ys : S.I₀ ⊕ S.Z → HahnSeries ℤ LamK) : ℤ → HahnSeries ℤ LamK :=
  fun i => if h : i ∈ S.I₀ ∪ S.Z then ys (S.rowEquiv.symm ⟨i, h⟩) else 0

/-- The block form of a column vector `v`. -/
noncomputable def blockVec (v : ℤ → HahnSeries ℤ LamK) : S.I₀ ⊕ S.Z → HahnSeries ℤ LamK :=
  fun b => v ((S.colEquiv b : ↥(S.C₀ ∪ S.Z)) : ℤ)

theorem sum_rows (f : ℤ → HahnSeries ℤ LamK) (g : S.I₀ ⊕ S.Z → HahnSeries ℤ LamK)
    (hfg : ∀ a, f ((S.rowEquiv a : ↥(S.I₀ ∪ S.Z)) : ℤ) = g a) :
    ∑ i ∈ S.I₀ ∪ S.Z, f i = ∑ a, g a := by
  rw [← Finset.sum_coe_sort]
  rw [← Equiv.sum_comp S.rowEquiv]
  exact Finset.sum_congr rfl fun a _ => hfg a

theorem isProj_iff (v y : ℤ → HahnSeries ℤ LamK) :
    S.IsProj v y ↔ (∀ i, i ∉ S.I₀ ∪ S.Z → y i = 0) ∧
      (fun a => y ((S.rowEquiv a : ↥(S.I₀ ∪ S.Z)) : ℤ)) ᵥ* retMat S.A S.X S.Y S.E
        = S.blockVec v := by
  rw [← mat_submatrix]
  unfold IsProj
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    funext b
    have := h ((S.colEquiv b : ↥(S.C₀ ∪ S.Z)) : ℤ) (S.colEquiv b).2
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, blockVec]
    rw [← this]
    symm
    apply sum_rows
    intro a
    simp [mat]
  · intro h j hj
    have := congrFun h (S.colEquiv.symm ⟨j, hj⟩)
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, blockVec,
      Equiv.apply_symm_apply] at this
    rw [← this]
    apply sum_rows
    intro a
    simp [mat]

theorem lift_rowEquiv (ys : S.I₀ ⊕ S.Z → HahnSeries ℤ LamK) (a : S.I₀ ⊕ S.Z) :
    S.lift ys ((S.rowEquiv a : ↥(S.I₀ ∪ S.Z)) : ℤ) = ys a := by
  unfold lift
  rw [dif_pos (S.rowEquiv a).2]
  congr 1
  simp

/-- Existence, uniqueness and the exact block formulas of the projection `y = v H[R,C]⁻¹`. -/
theorem proj_exists (hdet : S.A.det ≠ 0) (v : ℤ → HahnSeries ℤ LamK) :
    ∃ (y : ℤ → HahnSeries ℤ LamK) (T : Matrix S.Z S.Z (HahnSeries ℤ LamK)),
      S.IsProj v y ∧ (∀ y', S.IsProj v y' → y' = y) ∧
      (∀ i j, Small 1 (T i j)) ∧
      (∀ i j, Small 2 (T i j - if i = j then (tinv : HahnSeries ℤ LamK) else 0)) ∧
      (∀ z : S.Z, y z = ∑ z' : S.Z, v z' * T z' z
          - ∑ k : S.I₀, v (S.e k) * ((S.A⁻¹).map cK * S.X.map cK * T) k z) ∧
      (∀ i : S.I₀, y i = ∑ k : S.I₀, v (S.e k) * ((S.A⁻¹).map cK
            + (S.A⁻¹).map cK * S.X.map cK * T * S.Y.map cK * (S.A⁻¹).map cK) k i
          - ∑ z : S.Z, v z * (T * S.Y.map cK * (S.A⁻¹).map cK) z i) := by
  obtain ⟨T, hs1, hs2, hm1, hm2⟩ := exists_inv_retMat S.A hdet S.X S.Y S.E
  set N := fromBlocks ((S.A⁻¹).map cK + (S.A⁻¹).map cK * S.X.map cK * T * S.Y.map cK
      * (S.A⁻¹).map cK) (-((S.A⁻¹).map cK * S.X.map cK * T))
      (-(T * S.Y.map cK * (S.A⁻¹).map cK)) T with hN
  set ys := S.blockVec v ᵥ* N with hys
  have hlift : ∀ a, S.lift ys ((S.rowEquiv a : ↥(S.I₀ ∪ S.Z)) : ℤ) = ys a := S.lift_rowEquiv ys
  have hproj : S.IsProj v (S.lift ys) := by
    rw [isProj_iff]
    refine ⟨fun i hi => by unfold lift; rw [dif_neg hi], ?_⟩
    have : (fun a => S.lift ys ((S.rowEquiv a : ↥(S.I₀ ∪ S.Z)) : ℤ)) = ys := funext hlift
    rw [this, hys, Matrix.vecMul_vecMul, hm2, Matrix.vecMul_one]
  refine ⟨S.lift ys, T, hproj, ?_, hs1, hs2, ?_, ?_⟩
  · intro y' hy'
    rw [isProj_iff] at hy'
    obtain ⟨h0, h1⟩ := hy'
    funext i
    by_cases hi : i ∈ S.I₀ ∪ S.Z
    · obtain ⟨a, ha⟩ := S.rowEquiv.surjective ⟨i, hi⟩
      have e1 : i = ((S.rowEquiv a : ↥(S.I₀ ∪ S.Z)) : ℤ) := by rw [ha]
      rw [e1, hlift]
      have : (fun a => y' ((S.rowEquiv a : ↥(S.I₀ ∪ S.Z)) : ℤ)) = ys := by
        calc (fun a => y' ((S.rowEquiv a : ↥(S.I₀ ∪ S.Z)) : ℤ))
            = (fun a => y' ((S.rowEquiv a : ↥(S.I₀ ∪ S.Z)) : ℤ)) ᵥ* (retMat S.A S.X S.Y S.E * N) := by
              rw [hm1, Matrix.vecMul_one]
          _ = ys := by rw [← Matrix.vecMul_vecMul, h1]
      exact congrFun this a
    · rw [h0 i hi]; unfold lift; rw [dif_neg hi]
  · intro z
    have h1 : S.lift ys (z : ℤ) = ys (Sum.inr z) := hlift (Sum.inr z)
    rw [h1, hys]
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, hN, Matrix.fromBlocks,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply, mul_neg,
      Finset.sum_neg_distrib, blockVec]
    have c1 : ∀ k : S.I₀, ((S.colEquiv (Sum.inl k) : ↥(S.C₀ ∪ S.Z)) : ℤ) = (S.e k : ℤ) := fun k => rfl
    have c2 : ∀ z' : S.Z, ((S.colEquiv (Sum.inr z') : ↥(S.C₀ ∪ S.Z)) : ℤ) = (z' : ℤ) := fun z' => rfl
    have hneg : ∀ {m n : Type} (M : Matrix m n (HahnSeries ℤ LamK)) x y, (-M) x y = -(M x y) :=
      fun _ _ _ => rfl
    have hnegU : ∀ (M : Matrix S.I₀ S.Z (HahnSeries ℤ LamK)) x y, (-M) x y = -(M x y) :=
      fun _ _ _ => rfl
    have hnegV : ∀ (M : Matrix S.Z S.I₀ (HahnSeries ℤ LamK)) x y, (-M) x y = -(M x y) :=
      fun _ _ _ => rfl
    simp only [c1, c2, hnegU, hnegV, mul_neg, Finset.sum_neg_distrib]
    generalize (S.A⁻¹.map cK * S.X.map cK * T) = M
    rw [sub_eq_add_neg, add_comm]
    refine congrArg _ ?_
    exact (Finset.sum_congr rfl (fun k _ => mul_neg (v _) (M k _))).trans (Finset.sum_neg_distrib _)
  · intro i
    have h1 : S.lift ys (i : ℤ) = ys (Sum.inl i) := hlift (Sum.inl i)
    rw [h1, hys]
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, hN, Matrix.fromBlocks,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply, mul_neg,
      Finset.sum_neg_distrib, blockVec]
    have c1 : ∀ k : S.I₀, ((S.colEquiv (Sum.inl k) : ↥(S.C₀ ∪ S.Z)) : ℤ) = (S.e k : ℤ) := fun k => rfl
    have c2 : ∀ z' : S.Z, ((S.colEquiv (Sum.inr z') : ↥(S.C₀ ∪ S.Z)) : ℤ) = (z' : ℤ) := fun z' => rfl
    have hneg : ∀ {m n : Type} (M : Matrix m n (HahnSeries ℤ LamK)) x y, (-M) x y = -(M x y) :=
      fun _ _ _ => rfl
    have hnegU : ∀ (M : Matrix S.I₀ S.Z (HahnSeries ℤ LamK)) x y, (-M) x y = -(M x y) :=
      fun _ _ _ => rfl
    have hnegV : ∀ (M : Matrix S.Z S.I₀ (HahnSeries ℤ LamK)) x y, (-M) x y = -(M x y) :=
      fun _ _ _ => rfl
    simp only [c1, c2, hnegU, hnegV, mul_neg, Finset.sum_neg_distrib]
    generalize (T * S.Y.map cK * S.A⁻¹.map cK) = M
    have hh : ∑ x : S.Z, v ↑x * -M x i = -∑ z : S.Z, v ↑z * M z i :=
      (Finset.sum_congr rfl (fun k _ => mul_neg (v _) (M k _))).trans (Finset.sum_neg_distrib _)
    rw [hh, sub_eq_add_neg, add_comm]

/-- The cap-vector right-hand side: minus the row `c` of the Jacobi--Trudi matrix on the columns
`C₀ ∪ Z`, a constant since `c` exceeds every column. -/
noncomputable def capRhs (c : ℤ) : ℤ → HahnSeries ℤ LamK := fun j => -cK (hK (c - j))

theorem capRhs_small (c j : ℤ) : Small 0 (capRhs c j) := by
  unfold capRhs
  have := (small_const (K := LamK) (hK (c - j))).neg
  exact this

/-- All entries of a matrix are `O(ν^{-s})`. -/
def SmallMat {m n : Type*} (s : ℤ) (M : Matrix m n (HahnSeries ℤ LamK)) : Prop :=
  ∀ i j, Small s (M i j)

theorem SmallMat.mul {m n o : Type*} [Fintype n] {a b : ℤ} {M : Matrix m n (HahnSeries ℤ LamK)}
    {N : Matrix n o (HahnSeries ℤ LamK)} (hM : SmallMat a M) (hN : SmallMat b N) :
    SmallMat (a + b) (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  exact Small.sum _ fun k _ => (hM i k).mul (hN k j)

theorem SmallMat.add {m n : Type*} {s : ℤ} {M N : Matrix m n (HahnSeries ℤ LamK)}
    (hM : SmallMat s M) (hN : SmallMat s N) : SmallMat s (M + N) := fun i j => (hM i j).add (hN i j)

theorem SmallMat.neg {m n : Type*} {s : ℤ} {M : Matrix m n (HahnSeries ℤ LamK)}
    (hM : SmallMat s M) : SmallMat s (-M) := fun i j => (hM i j).neg

theorem smallMat_map_cK {m n : Type*} (M : Matrix m n LamK) : SmallMat 0 (M.map cK) :=
  fun i j => small_const _

theorem SmallMat.mono {m n : Type*} {s s' : ℤ} {M : Matrix m n (HahnSeries ℤ LamK)}
    (hM : SmallMat s M) (h : s' ≤ s) : SmallMat s' M := fun i j => (hM i j).mono h

/-- **Cap-vector bound.**  If the top row `c` lies above every column of the cap, the normalized
cap vector `ℓ` (with `ℓ_c = 1`, supported on `{c} ∪ I₀ ∪ Z`, annihilating the columns `C₀ ∪ Z`) is
the projection of `capRhs c`; it exists, is unique, its entries on the units are `O(ν⁻¹)` and on
the core rows `O(1)`. -/
theorem capVector_bound (hdet : S.A.det ≠ 0) (c : ℤ) :
    ∃ y : ℤ → HahnSeries ℤ LamK, S.IsProj (capRhs c) y ∧ (∀ y', S.IsProj (capRhs c) y' → y' = y) ∧
      (∀ z : S.Z, Small 1 (y z)) ∧ (∀ i : S.I₀, Small 0 (y i)) := by
  obtain ⟨y, T, hp, hu, hT1, hT2, hz, hi⟩ := S.proj_exists hdet (capRhs c)
  have hTm : SmallMat 1 T := hT1
  have hA : SmallMat 0 ((S.A⁻¹).map cK) := smallMat_map_cK _
  have hX : SmallMat 0 (S.X.map cK) := smallMat_map_cK _
  have hY : SmallMat 0 (S.Y.map cK) := smallMat_map_cK _
  have m1 : SmallMat 1 ((S.A⁻¹).map cK * S.X.map cK * T) := by
    simpa using (hA.mul hX).mul hTm
  have m2 : SmallMat 0 ((S.A⁻¹).map cK + (S.A⁻¹).map cK * S.X.map cK * T * S.Y.map cK
      * (S.A⁻¹).map cK) := by
    have := (((hA.mul hX).mul hTm).mul hY).mul hA
    exact hA.add (by simpa using this.mono (by norm_num : (0:ℤ) ≤ 1 + 0 + 0))
  have m3 : SmallMat 1 (T * S.Y.map cK * (S.A⁻¹).map cK) := by
    simpa using (hTm.mul hY).mul hA
  refine ⟨y, hp, hu, fun z => ?_, fun i => ?_⟩
  · rw [hz z]
    refine Small.sub (Small.sum _ fun z' _ => ?_) (Small.sum _ fun k _ => ?_)
    · simpa using (capRhs_small c z').mul (hT1 z' z)
    · simpa using (capRhs_small c (S.e k)).mul (m1 k z)
  · rw [hi i]
    refine Small.sub (Small.sum _ fun k _ => ?_) (Small.sum _ fun z _ => ?_)
    · simpa using (capRhs_small c (S.e k)).mul (m2 k i)
    · exact ((capRhs_small c z).mul (m3 z i)).mono (by norm_num)

/-- **First-order projection on a `ProjSetup`.**  If `v` vanishes on the core columns and is
`O(1)` on the units, the projection `y` of `v` is, up to `O(ν⁻²)`, `ν⁻¹ v_z` on the unit `z` and
`-ν⁻¹ ∑_z v_z (Y A⁻¹)_{z i}` on the core row `i`. -/
theorem proj_first_order_setup (hdet : S.A.det ≠ 0) (v : ℤ → HahnSeries ℤ LamK)
    (hv0 : ∀ k : S.I₀, v (S.e k) = 0) (hv : ∀ z : S.Z, Small 0 (v z)) :
    ∃ y : ℤ → HahnSeries ℤ LamK, S.IsProj v y ∧ (∀ y', S.IsProj v y' → y' = y) ∧
      (∀ z : S.Z, Small 2 (y z - tinv * v z)) ∧
      (∀ i : S.I₀, Small 2 (y i + tinv * ∑ z : S.Z, v z * (S.Y * S.A⁻¹).map cK z i)) := by
  obtain ⟨y, T, hp, hu, hT1, hT2, hz, hi⟩ := S.proj_exists hdet v
  refine ⟨y, hp, hu, fun z => ?_, fun i => ?_⟩
  · rw [hz z]
    simp only [hv0, zero_mul, Finset.sum_const_zero, sub_zero]
    have : ∑ z' : S.Z, v z' * T z' z - tinv * v z
        = ∑ z' : S.Z, v z' * (T z' z - if z' = z then tinv else 0) := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, mul_comm]
    rw [this]
    exact Small.sum _ fun z' _ => by simpa using (hv z').mul (hT2 z' z)
  · rw [hi i]
    simp only [hv0, zero_mul, Finset.sum_const_zero, zero_sub]
    have hW : (S.Y * S.A⁻¹).map cK = S.Y.map cK * (S.A⁻¹).map cK := Matrix.map_mul
    have e : ∀ z : S.Z, (T * S.Y.map cK * (S.A⁻¹).map cK) z i
        = ∑ m : S.Z, T z m * (S.Y * S.A⁻¹).map cK m i := by
      intro z
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [hW]
    have : -∑ z : S.Z, v z * (T * S.Y.map cK * (S.A⁻¹).map cK) z i
        + tinv * ∑ z : S.Z, v z * (S.Y * S.A⁻¹).map cK z i
        = -∑ z : S.Z, v z * ∑ m : S.Z, (T z m - if z = m then tinv else 0)
            * (S.Y * S.A⁻¹).map cK m i := by
      simp only [e, sub_mul, Finset.sum_sub_distrib, mul_sub, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite, mul_zero, Finset.mul_sum]
      have : ∀ z : S.Z, tinv * (v z * (S.Y * S.A⁻¹).map cK z i)
          = v z * (tinv * (S.Y * S.A⁻¹).map cK z i) := fun z => by ring
      simp only [this]
      ring
    rw [this]
    refine Small.neg (Small.sum _ fun z _ => ?_)
    have := (hv z).mul (Small.sum Finset.univ fun m _ =>
      (hT2 z m).mul (small_const ((S.Y * S.A⁻¹) m i)))
    simpa using this

end ProjSetup

end SkewRibbonPeriod.Response
