/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCreationColumn
import SkewRestorationBash.Exit.RibbonOrdinaryAsymMinorBoard

/-!
# The creation column of the whole inverse on a window

When the closed words at the start of a diagram are those of a live window with one row slot
deleted, and the first columns agree, the first `w + 1` coefficients of the creation column of the
whole inverse are the normalized pivot column of the live window's inverse.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- The first `w + 1` creation coefficients are the normalized pivot column of a live window. -/
theorem window_creation_column (D : Diagram) (hD : IsConnectedSkew D) {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {t₁ w : ℕ} (h1 : 1 ≤ t₁)
    (ht₁ : t₁ + (w + 1) ≤ n + 1)
    {s : Type} [Fintype s] [DecidableEq s]
    (r c : s ↪ Fin (w + 1)) (V : Matrix s s CohField)
    (iAB : (physicalRawMatrix (w + 1)).submatrix r c * V = 1)
    (hR : ∀ x, x ∈ Set.range r ↔ strideWindow ht₁ x ∈
      Set.range (wholeProperRows (cellProfile D).2 hN))
    (hC : ∀ x, x ∈ Set.range c ↔ strideWindow ht₁ x ∈
      Set.range (wholeProperCols (cellProfile D).2 hN))
    (t bot : s) {a : ℕ} (ht : (r t).val = a) (hb : (c bot).val = 0)
    (hne : V bot t ≠ 0)
    (hX0 : ∀ x : ℕ, x < w + 1 →
      Xw D (x : ℤ) = Xw D ((t₁ + x : ℕ) : ℤ) - (if x = a then 1 else 0))
    (hY0 : ∀ x : ℕ, x < w + 1 → Yw D (x : ℤ) = Yw D ((t₁ + x : ℕ) : ℤ)) :
    (fun x : Fin (w + 1) => wholeCreationCoefficients (cellProfile D).2 hN x.val) =
      fun b => ∑ j, if c j = b then V j t / V bot t else 0 := by
  have hwn : w + 1 ≤ n + 1 := by omega
  set P := (cellProfile D).2 with hP
  let rows := wholeProperRows P hN
  let cols := wholeProperCols P hN
  let B := wholeProperInverse P
  obtain ⟨hAB, -⟩ := whole_proper_inverse_laws P hN
  let Wh := embeddedNegativeInverse rows cols B
  let H := physicalRawMatrix (n + 1)
  let e₀ : Fin (n + 1) → CohField := Pi.single 0 1
  let gf := creationColumn Wh H e₀
  have hg : wholeCreationCoefficients P hN = columnCoefficients gf := rfl
  have hgf : ∀ x : Fin (w + 1), wholeCreationCoefficients P hN x.val =
      gf ⟨x.val, by omega⟩ := by
    intro x
    rw [hg]
    simp [columnCoefficients, show x.val < n + 1 by omega]
  have hg0 : wholeCreationCoefficients P hN 0 = 1 :=
    embedded_creation_coefficient_zero rows cols B (whole_proper_cols_ne_zero P hN)
  refine creation_eq_pivot_column (physicalRawMatrix (w + 1)) r c V iAB t bot hne 0
    (Fin.ext hb) _ ?_ ?_ ?_
  · simpa using hg0
  · -- support
    intro x hx
    have hx0 : x.val ≠ 0 := fun h0 => hx ⟨bot, Fin.ext (by rw [hb, h0])⟩
    have hx1 : ¬ Yw D ((t₁ + x.val : ℕ) : ℤ) = 1 := by
      intro hy
      exact hx ((hC x).mpr ((proper_col_mem_iff_Yw D hD hN (p := t₁ + x.val) (by omega)
        (by omega) (by omega)).mpr hy))
    have hx2 : ¬ Yw D (x.val : ℤ) = 1 := by rwa [hY0 x.val x.isLt]
    have hnc : (⟨x.val, by omega⟩ : Fin (n + 1)) ∉ Set.range cols := fun hm =>
      hx2 ((proper_col_mem_iff_Yw D hD hN (p := x.val) (by omega) (by omega) (by omega)).mp hm)
    rw [hgf x]
    simp only [gf, creationColumn, Pi.add_apply]
    have : (Wh *ᵥ (H *ᵥ e₀)) ⟨x.val, by omega⟩ = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun b _ => by
        have := embed_apply_not_col rows cols B hnc b
        simp only [Wh]
        rw [this, zero_mul]
    rw [this]
    simp only [e₀, Pi.single_apply]
    rw [if_neg (fun h => hx0 (by simpa using congrArg Fin.val h))]
    simp
  · -- retained rows
    intro i hi
    have hri : (r i).val ≠ a := fun h => hi (r.injective (Fin.ext (h.trans ht.symm)))
    have hrx := (hR (r i)).mp ⟨i, rfl⟩
    have hXr : Xw D ((t₁ + (r i).val : ℕ) : ℤ) = 1 :=
      (proper_row_mem_iff_Xw D hD hN (p := t₁ + (r i).val) (by omega) (by omega) (by omega)).mp hrx
    have hX1 : Xw D ((r i).val : ℤ) = 1 := by
      rw [hX0 _ (r i).isLt, hXr, if_neg hri]; simp
    have hpos : 1 ≤ (r i).val := by
      by_contra h0
      have : (r i).val = 0 := by omega
      rw [this, Nat.cast_zero, Xw_zero] at hX1
      omega
    have hmem := (proper_row_mem_iff_Xw D hD hN (p := (r i).val) hpos (by omega)
      (by omega)).mpr hX1
    obtain ⟨iw, hiw⟩ := hmem
    have hz := congrFun (creation_column_on_retained_rows rows cols H B e₀ hAB) iw
    simp only [Function.comp_apply, Pi.zero_apply] at hz
    have hiw' : rows iw = ⟨(r i).val, by omega⟩ := hiw
    rw [hiw'] at hz
    -- the two truncations of the lower Toeplitz product agree
    set x := (r i).val with hxdef
    let g := wholeCreationCoefficients P hN
    let f : ℕ → CohField := fun j => if j ≤ x then physicalLetters (x - j) * g j else 0
    have hsum : ∀ m, x < m → ∑ j : Fin m, f j.val = ∑ j ∈ Finset.range (x + 1), f j := by
      intro m hm
      rw [Fin.sum_univ_eq_sum_range f m]
      symm
      apply Finset.sum_subset (Finset.range_mono (show x + 1 ≤ m by omega))
      intro j _ hj
      simp only [f]
      rw [if_neg (by simpa [Nat.lt_succ_iff] using hj)]
    have gfun : ∀ j : Fin (n + 1), g j.val = gf j := by
      intro j
      simp [g, hg, columnCoefficients, j.isLt]
    have e1 : (physicalRawMatrix (w + 1) *ᵥ fun y : Fin (w + 1) => g y.val) (r i) =
        ∑ j : Fin (w + 1), f j.val := by
      simp only [Matrix.mulVec, dotProduct, physicalRawMatrix, Shields.toeplitzLower_apply, f]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [hxdef]
    have e2 : (H *ᵥ gf) ⟨x, by omega⟩ = ∑ j : Fin (n + 1), f j.val := by
      simp only [Matrix.mulVec, dotProduct, H, physicalRawMatrix, Shields.toeplitzLower_apply, f]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [gfun j]
      split_ifs <;> simp [hxdef]
    rw [e1, hsum (w + 1) (r i).isLt, ← hsum (n + 1) (by omega), ← e2]
    exact hz

/-- The first `w + 1` creation coefficients are a multiple of the pivot column, with the column
of position zero a free pivot. -/
theorem window_creation_column' (D : Diagram) (hD : IsConnectedSkew D) {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {t₁ w : ℕ} (h1 : 1 ≤ t₁)
    (ht₁ : t₁ + (w + 1) ≤ n + 1)
    {s : Type} [Fintype s] [DecidableEq s]
    (r c : s ↪ Fin (w + 1)) (V : Matrix s s CohField)
    (iAB : (physicalRawMatrix (w + 1)).submatrix r c * V = 1)
    (hR : ∀ x, x ∈ Set.range r ↔ strideWindow ht₁ x ∈
      Set.range (wholeProperRows (cellProfile D).2 hN))
    (hC : ∀ x, x ∈ Set.range c ↔ strideWindow ht₁ x ∈
      Set.range (wholeProperCols (cellProfile D).2 hN))
    (t bot : s) {a : ℕ} (ht : (r t).val = a) (hb : (c bot).val = 0)
    (hX0 : ∀ x : ℕ, x < w + 1 →
      Xw D (x : ℤ) = Xw D ((t₁ + x : ℕ) : ℤ) - (if x = a then 1 else 0))
    (hY0 : ∀ x : ℕ, x < w + 1 → Yw D (x : ℤ) = Yw D ((t₁ + x : ℕ) : ℤ)) :
    ∃ lam : CohField, V bot t * lam = 1 ∧
      (fun x : Fin (w + 1) => wholeCreationCoefficients (cellProfile D).2 hN x.val) =
        fun b => ∑ j, if c j = b then lam * V j t else 0 := by
  have hwn : w + 1 ≤ n + 1 := by omega
  set P := (cellProfile D).2 with hP
  let rows := wholeProperRows P hN
  let cols := wholeProperCols P hN
  let B := wholeProperInverse P
  obtain ⟨hAB, -⟩ := whole_proper_inverse_laws P hN
  let Wh := embeddedNegativeInverse rows cols B
  let H := physicalRawMatrix (n + 1)
  let e₀ : Fin (n + 1) → CohField := Pi.single 0 1
  let gf := creationColumn Wh H e₀
  have hg : wholeCreationCoefficients P hN = columnCoefficients gf := rfl
  have hgf : ∀ x : Fin (w + 1), wholeCreationCoefficients P hN x.val =
      gf ⟨x.val, by omega⟩ := by
    intro x
    rw [hg]
    simp [columnCoefficients, show x.val < n + 1 by omega]
  have hg0 : wholeCreationCoefficients P hN 0 = 1 :=
    embedded_creation_coefficient_zero rows cols B (whole_proper_cols_ne_zero P hN)
  refine creation_eq_smul_pivot_column (physicalRawMatrix (w + 1)) r c V iAB t bot 0
    (Fin.ext hb) _ ?_ ?_ ?_
  · simpa using hg0
  · -- support
    intro x hx
    have hx0 : x.val ≠ 0 := fun h0 => hx ⟨bot, Fin.ext (by rw [hb, h0])⟩
    have hx1 : ¬ Yw D ((t₁ + x.val : ℕ) : ℤ) = 1 := by
      intro hy
      exact hx ((hC x).mpr ((proper_col_mem_iff_Yw D hD hN (p := t₁ + x.val) (by omega)
        (by omega) (by omega)).mpr hy))
    have hx2 : ¬ Yw D (x.val : ℤ) = 1 := by rwa [hY0 x.val x.isLt]
    have hnc : (⟨x.val, by omega⟩ : Fin (n + 1)) ∉ Set.range cols := fun hm =>
      hx2 ((proper_col_mem_iff_Yw D hD hN (p := x.val) (by omega) (by omega) (by omega)).mp hm)
    rw [hgf x]
    simp only [gf, creationColumn, Pi.add_apply]
    have : (Wh *ᵥ (H *ᵥ e₀)) ⟨x.val, by omega⟩ = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun b _ => by
        have := embed_apply_not_col rows cols B hnc b
        simp only [Wh]
        rw [this, zero_mul]
    rw [this]
    simp only [e₀, Pi.single_apply]
    rw [if_neg (fun h => hx0 (by simpa using congrArg Fin.val h))]
    simp
  · -- retained rows
    intro i hi
    have hri : (r i).val ≠ a := fun h => hi (r.injective (Fin.ext (h.trans ht.symm)))
    have hrx := (hR (r i)).mp ⟨i, rfl⟩
    have hXr : Xw D ((t₁ + (r i).val : ℕ) : ℤ) = 1 :=
      (proper_row_mem_iff_Xw D hD hN (p := t₁ + (r i).val) (by omega) (by omega) (by omega)).mp hrx
    have hX1 : Xw D ((r i).val : ℤ) = 1 := by
      rw [hX0 _ (r i).isLt, hXr, if_neg hri]; simp
    have hpos : 1 ≤ (r i).val := by
      by_contra h0
      have : (r i).val = 0 := by omega
      rw [this, Nat.cast_zero, Xw_zero] at hX1
      omega
    have hmem := (proper_row_mem_iff_Xw D hD hN (p := (r i).val) hpos (by omega)
      (by omega)).mpr hX1
    obtain ⟨iw, hiw⟩ := hmem
    have hz := congrFun (creation_column_on_retained_rows rows cols H B e₀ hAB) iw
    simp only [Function.comp_apply, Pi.zero_apply] at hz
    have hiw' : rows iw = ⟨(r i).val, by omega⟩ := hiw
    rw [hiw'] at hz
    -- the two truncations of the lower Toeplitz product agree
    set x := (r i).val with hxdef
    let g := wholeCreationCoefficients P hN
    let f : ℕ → CohField := fun j => if j ≤ x then physicalLetters (x - j) * g j else 0
    have hsum : ∀ m, x < m → ∑ j : Fin m, f j.val = ∑ j ∈ Finset.range (x + 1), f j := by
      intro m hm
      rw [Fin.sum_univ_eq_sum_range f m]
      symm
      apply Finset.sum_subset (Finset.range_mono (show x + 1 ≤ m by omega))
      intro j _ hj
      simp only [f]
      rw [if_neg (by simpa [Nat.lt_succ_iff] using hj)]
    have gfun : ∀ j : Fin (n + 1), g j.val = gf j := by
      intro j
      simp [g, hg, columnCoefficients, j.isLt]
    have e1 : (physicalRawMatrix (w + 1) *ᵥ fun y : Fin (w + 1) => g y.val) (r i) =
        ∑ j : Fin (w + 1), f j.val := by
      simp only [Matrix.mulVec, dotProduct, physicalRawMatrix, Shields.toeplitzLower_apply, f]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [hxdef]
    have e2 : (H *ᵥ gf) ⟨x, by omega⟩ = ∑ j : Fin (n + 1), f j.val := by
      simp only [Matrix.mulVec, dotProduct, H, physicalRawMatrix, Shields.toeplitzLower_apply, f]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [gfun j]
      split_ifs <;> simp [hxdef]
    rw [e1, hsum (w + 1) (r i).isLt, ← hsum (n + 1) (by omega), ← e2]
    exact hz

end SkewRestorationBash
