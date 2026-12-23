/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ResidueCoarsePivots
import SkewRestorationBash.LivePoleInventory

/-!
# Recovering the grid quotient from actual fixed rows

The nonvariable probe minor determines the fixed columns after the actual
variable coefficients are read off. The proof uses homogeneous uniqueness on
that literal minor, without assuming the desired module factorization.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

section

variable {K : Type*} [CommRing K] {n : ℕ}
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) K
local notation "Vec" => Fin (n + 1) → K

private theorem column_on_flag {I C : Type*} [Fintype I] [Fintype C]
    (H : Mat) (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1)) (B : Matrix C I K)
    (i : Fin (n + 1)) (hi : i ∉ Set.range cols) :
    creationColumn (embeddedNegativeInverse rows cols B) H (Pi.single 0 1) i =
      (Pi.single (0 : Fin (n + 1)) (1 : K) : Vec) i := by
  have hz (j : Fin (n + 1)) : embeddedNegativeInverse rows cols B i j = 0 :=
    embedded_entry_zero rows cols B i j (Or.inl hi)
  simp only [creationColumn, Pi.add_apply, Matrix.mulVec, dotProduct, hz, zero_mul,
    Finset.sum_const_zero, add_zero]

private theorem grid_column_mul {J : Type*} [Fintype J] (G : Mat)
    (grid : J ↪ Fin (n + 1)) (x : J → K) (i : Fin (n + 1)) :
    (G *ᵥ gridQuotientColumn grid x) i = G i 0 + ∑ j : J, G i (grid j) * x j := by
  classical
  have hx : gridQuotientColumn grid x = Pi.single 0 1 + ∑ j : J, Pi.single (grid j) (x j) := rfl
  rw [hx]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_single, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, mul_one]

/-- Reading the real variable columns determines a grid quotient once the
fixed probe columns and their positive grid translates have the required
retained supports. The fixed probe minor must be the real invertible minor
on the nonvariable flags, not a stipulated inverse of a new coarse system. -/
theorem native_grid_factorization_from_actual_solves
    {I C I₀ C₀ J : Type*} [Fintype I] [Fintype C] [Fintype I₀] [Finite C₀]
    [Fintype J] [DecidableEq I] [DecidableEq C₀] [DecidableEq J]
    (H G : Mat) (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1))
    (rows₀ : I₀ ↪ Fin (n + 1)) (cols₀ : C₀ ↪ Fin (n + 1))
    (grid : J ↪ Fin (n + 1)) (B : Matrix C I K) (B₀ : Matrix C₀ I₀ K)
    (hAB : H.submatrix rows cols * B = 1)
    (hBA₀ : B₀ * H.submatrix rows₀ cols₀ = 1)
    (hrow : Set.range rows₀ ⊆ Set.range rows)
    (hcol : Set.range cols = Set.range cols₀ ∪ Set.range grid)
    (hzero : (0 : Fin (n + 1)) ∉ Set.range cols)
    (hG0 : G 0 0 = 1) (hG0grid : ∀ j, G 0 (grid j) = 0)
    (hGgrid0 : ∀ j, G (grid j) 0 = 0)
    (hGgrid : G.submatrix grid grid = 1)
    (hGsupport : ∀ i ≠ (0 : Fin (n + 1)), i ∉ Set.range cols →
      G i 0 = 0 ∧ ∀ j, G i (grid j) = 0)
    (hGrow : ∀ i : I₀, (H * G) (rows₀ i) 0 = 0 ∧
      ∀ j, (H * G) (rows₀ i) (grid j) = 0) :
    let g := creationColumn (embeddedNegativeInverse rows cols B) H (Pi.single 0 1)
    g = G *ᵥ gridQuotientColumn grid (g ∘ grid) := by
  classical
  let : Fintype C₀ := Fintype.ofFinite C₀
  let g : Vec := creationColumn (embeddedNegativeInverse rows cols B) H (Pi.single 0 1)
  let g' : Vec := G *ᵥ gridQuotientColumn grid (g ∘ grid)
  let u : Vec := g - g'
  have hg0 : g 0 = 1 := by
    exact (column_on_flag H rows cols B 0 hzero).trans (Pi.single_eq_same _ _)
  have hg'0 : g' 0 = 1 := by
    simp only [g', grid_column_mul, hG0, hG0grid, zero_mul, Finset.sum_const_zero, add_zero]
  have hg'grid (i : J) : g' (grid i) = g (grid i) := by
    have he (j : J) : G (grid i) (grid j) = (1 : Matrix J J K) i j :=
      congrFun (congrFun hGgrid i) j
    simp only [g', grid_column_mul, hGgrid0, zero_add, Function.comp_apply, he]
    change ((1 : Matrix J J K) *ᵥ (g ∘ grid)) i = (g ∘ grid) i
    exact congrFun (Matrix.one_mulVec (g ∘ grid)) i
  have hu (i : Fin (n + 1)) (hi : i ∉ Set.range cols₀) : u i = 0 := by
    change g i - g' i = 0
    by_cases hi0 : i = 0
    · subst i
      rw [hg0, hg'0, sub_self]
    · by_cases hij : i ∈ Set.range grid
      · obtain ⟨j, rfl⟩ := hij
        rw [hg'grid, sub_self]
      · have hnot : i ∉ Set.range cols := by
          rw [hcol]
          exact fun h => h.elim hi hij
        have hz := column_on_flag H rows cols B i hnot
        change g i = _ at hz
        have hs := hGsupport i hi0 hnot
        simp only [hz, Pi.single_eq_of_ne hi0, g', grid_column_mul, hs.1, hs.2,
          zero_mul, Finset.sum_const_zero, add_zero, sub_self]
  have hgr : (H *ᵥ g) ∘ rows = 0 := creation_column_on_retained_rows rows cols H B _ hAB
  have hur : (H *ᵥ u) ∘ rows₀ = 0 := by
    funext i
    obtain ⟨j, hj⟩ := hrow ⟨i, rfl⟩
    have hz : (H *ᵥ g) (rows₀ i) = 0 := hj ▸ congrFun hgr j
    change (H *ᵥ (g - g')) (rows₀ i) = 0
    rw [Matrix.mulVec_sub, Pi.sub_apply, hz]
    change 0 - (H *ᵥ (G *ᵥ gridQuotientColumn grid (g ∘ grid))) (rows₀ i) = 0
    rw [Matrix.mulVec_mulVec, grid_column_mul]
    have hs := hGrow i
    simp only [hs.1, hs.2, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
  have hs : H.submatrix rows₀ cols₀ *ᵥ (u ∘ cols₀) = 0 := by
    funext i
    have hz : (H *ᵥ u) (rows₀ i) = 0 := congrFun hur i
    change (∑ j : C₀, H (rows₀ i) (cols₀ j) * u (cols₀ j)) = 0
    calc
      _ = ∑ j ∈ (Finset.univ : Finset C₀).image cols₀, H (rows₀ i) j * u j :=
        (Finset.sum_image cols₀.injective.injOn).symm
      _ = (H *ᵥ u) (rows₀ i) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        rw [hu j (fun ⟨l, hl⟩ => hj (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩)),
          mul_zero]
      _ = 0 := hz
  have hh : u ∘ cols₀ = 0 := by
    have he := congrArg (B₀ *ᵥ ·) hs
    rwa [Matrix.mulVec_mulVec, hBA₀, Matrix.one_mulVec, Matrix.mulVec_zero] at he
  funext i
  have he : u i = 0 := by
    by_cases hi : i ∈ Set.range cols₀
    · obtain ⟨j, rfl⟩ := hi
      exact congrFun hh j
    · exact hu i hi
  exact sub_eq_zero.mp he

/-- Finite shift closure of the actual nonvariable flags supplies the native
module. The baseline is an actual row-probe creation solve, so its fixed
rows vanish by its own submatrix inverse. -/
theorem native_grid_factorization_of_shift_closed_flags
    {I C I₀ C₀ J : Type*} [Fintype I] [Fintype C] [Fintype I₀] [Fintype C₀]
    [Fintype J] [DecidableEq I] [DecidableEq I₀] [DecidableEq C₀]
    (raw : ℕ → K) (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1))
    (rows₀ : I₀ ↪ Fin (n + 1)) (cols₀ : C₀ ↪ Fin (n + 1))
    (grid : J ↪ Fin (n + 1)) (B : Matrix C I K) (B₀ : Matrix C₀ I₀ K)
    (hAB : (Shields.toeplitzLower raw (n + 1)).submatrix rows cols * B = 1)
    (hAB₀ : (Shields.toeplitzLower raw (n + 1)).submatrix rows₀ cols₀ * B₀ = 1)
    (hBA₀ : B₀ * (Shields.toeplitzLower raw (n + 1)).submatrix rows₀ cols₀ = 1)
    (hrow : Set.range rows₀ ⊆ Set.range rows)
    (hcol : Set.range cols = Set.range cols₀ ∪ Set.range grid)
    (hzero : (0 : Fin (n + 1)) ∉ Set.range cols)
    (p : ℕ) (hgrid : ∀ j, p ∣ (grid j).val) (hnongrid : ∀ i, ¬ p ∣ (cols₀ i).val)
    (hrowShift : ∀ (i : I₀) (j : J), (grid j).val ≤ (rows₀ i).val →
      ∃ k : I₀, (rows₀ k).val = (rows₀ i).val - (grid j).val)
    (hcolShift : ∀ (i : C₀) (j : J) (k : Fin (n + 1)),
      k.val = (cols₀ i).val + (grid j).val → k ∈ Set.range cols₀) :
    let H := Shields.toeplitzLower raw (n + 1)
    let g₀ := creationColumn (embeddedNegativeInverse rows₀ cols₀ B₀) H (Pi.single 0 1)
    let g := creationColumn (embeddedNegativeInverse rows cols B) H (Pi.single 0 1)
    g = Shields.toeplitzLower (columnCoefficients g₀) (n + 1) *ᵥ
      gridQuotientColumn grid (g ∘ grid) := by
  classical
  let H := Shields.toeplitzLower raw (n + 1)
  let g₀ : Vec := creationColumn (embeddedNegativeInverse rows₀ cols₀ B₀) H (Pi.single 0 1)
  let γ := columnCoefficients g₀
  let G := Shields.toeplitzLower γ (n + 1)
  have hzero₀ : (0 : Fin (n + 1)) ∉ Set.range cols₀ := by
    intro hh
    apply hzero
    rw [hcol]
    exact Or.inl hh
  have hzeroGrid (j : J) : grid j ≠ 0 := by
    intro hh
    apply hzero
    rw [hcol]
    exact Or.inr ⟨j, hh⟩
  have hγ (i : Fin (n + 1)) : γ i.val = g₀ i := by
    simp only [γ, columnCoefficients, dite_eq_left i.isLt]
  have hγ0 : γ 0 = 1 := by
    exact (hγ (0 : Fin (n + 1))).trans
      ((column_on_flag H rows₀ cols₀ B₀ 0 hzero₀).trans (Pi.single_eq_same _ _))
  have hγoff (i : Fin (n + 1)) (hi : i ∉ Set.range cols₀) (hi0 : i ≠ 0) :
      γ i.val = 0 := by
    rw [hγ]
    change creationColumn (embeddedNegativeInverse rows₀ cols₀ B₀) H (Pi.single 0 1) i = 0
    rw [column_on_flag H rows₀ cols₀ B₀ i hi, Pi.single_eq_of_ne hi0]
  have hγmultiple (i : Fin (n + 1)) (hi : p ∣ i.val) (hi0 : i ≠ 0) : γ i.val = 0 := by
    apply hγoff i _ hi0
    rintro ⟨k, rfl⟩
    exact hnongrid k hi
  have hG (i j : Fin (n + 1)) : G i j = if j.val ≤ i.val then γ (i.val - j.val) else 0 :=
    Shields.toeplitzLower_apply γ (n + 1) i j
  have hGc (i : Fin (n + 1)) : G i 0 = γ i.val := by
    rw [hG]
    simp only [Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero]
  have hGG : G.submatrix grid grid = 1 := by
    apply Matrix.ext
    intro i j
    change G (grid i) (grid j) = _
    rw [hG, Matrix.one_apply]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left le_rfl, ite_eq_left rfl, Nat.sub_self, hγ0]
    · rw [ite_eq_right he]
      by_cases hle : (grid j).val ≤ (grid i).val
      · rw [ite_eq_left hle]
        let d : Fin (n + 1) := ⟨(grid i).val - (grid j).val,
          (Nat.sub_le _ _).trans_lt (grid i).isLt⟩
        have hd : d ≠ 0 := by
          intro h
          apply he
          apply grid.injective
          apply Fin.ext
          have hv := congrArg Fin.val h
          change (grid i).val - (grid j).val = 0 at hv
          omega
        exact hγmultiple d (Nat.dvd_sub (hgrid i) (hgrid j)) hd
      · rw [ite_eq_right hle]
  have hgs (i : Fin (n + 1)) (hi0 : i ≠ 0) (hi : i ∉ Set.range cols) :
      G i 0 = 0 ∧ ∀ j, G i (grid j) = 0 := by
    have hh : i ∉ Set.range cols₀ := fun h => hi (hcol.symm ▸ Or.inl h)
    constructor
    · exact (hGc i).trans (hγoff i hh hi0)
    · intro j
      rw [hG]
      by_cases hle : (grid j).val ≤ i.val
      · rw [ite_eq_left hle]
        let d : Fin (n + 1) := ⟨i.val - (grid j).val, (Nat.sub_le _ _).trans_lt i.isLt⟩
        have hd : d ≠ 0 := by
          intro h
          have hdv := congrArg Fin.val h
          change i.val - (grid j).val = 0 at hdv
          have he : grid j = i := Fin.ext (by omega)
          exact hi (hcol.symm ▸ Or.inr ⟨j, he⟩)
        apply hγoff d _ hd
        rintro ⟨l, hl⟩
        have hlv := congrArg Fin.val hl
        change (cols₀ l).val = i.val - (grid j).val at hlv
        exact hh (hcolShift l j i (by omega))
      · rw [ite_eq_right hle]
  have hHG : H * G = Shields.toeplitzLower (Shields.convCoeff raw γ) (n + 1) :=
    Shields.toeplitzLower_mul raw γ (n + 1)
  let e : Vec := Pi.single 0 1
  have hbase : G *ᵥ e = g₀ := by
    rw [show G = Shields.toeplitzLower γ (n + 1) from rfl,
      show e = Pi.single 0 1 from rfl, toeplitz_lower_mulVec_first]
    exact funext hγ
  have hκ (i : I₀) : Shields.convCoeff raw γ (rows₀ i).val = 0 := by
    have hz := congrFun (creation_column_on_retained_rows rows₀ cols₀ H B₀ e hAB₀) i
    change (H *ᵥ g₀) (rows₀ i) = 0 at hz
    rwa [← hbase, Matrix.mulVec_mulVec, hHG, show e = Pi.single 0 1 from rfl,
      toeplitz_lower_mulVec_first] at hz
  have hgr (i : I₀) : (H * G) (rows₀ i) 0 = 0 ∧
      ∀ j, (H * G) (rows₀ i) (grid j) = 0 := by
    constructor
    · rw [hHG]
      simpa only [Shields.toeplitzLower_apply, Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero]
        using hκ i
    · intro j
      rw [hHG, Shields.toeplitzLower_apply]
      by_cases hj : (grid j).val ≤ (rows₀ i).val
      · obtain ⟨k, hk⟩ := hrowShift i j hj
        rw [ite_eq_left hj, ← hk]
        exact hκ k
      · rw [ite_eq_right hj]
  apply native_grid_factorization_from_actual_solves H G rows cols rows₀ cols₀ grid B B₀ hAB
    hBA₀ hrow hcol hzero ((hGc 0).trans hγ0) _ _ hGG hgs hgr
  · intro j
    have h : ¬ (grid j).val ≤ (0 : Fin (n + 1)).val := by
      change ¬ (grid j).val ≤ 0
      exact fun h => hzeroGrid j (Fin.ext (by simpa only [Fin.val_zero] using Nat.le_zero.mp h))
    rw [hG, ite_eq_right h]
  · intro j
    exact (hGc (grid j)).trans (hγmultiple (grid j) (hgrid j) (hzeroGrid j))

end

end SkewRestorationBash
