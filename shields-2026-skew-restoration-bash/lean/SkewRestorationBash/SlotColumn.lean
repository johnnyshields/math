/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SlotHterm

/-!
# The column coefficient of a long probe at a column slot is a constant

The column twin of `slot_row_residual_fixed`.  Let `Y` be a profile that retains no column at `n`,
let `W` be a profile with the flags of `Y` together with the column `n` and the pivot row `S` only,
with square cuts at `a` and at `S + 1`, and let `Q` be a longer profile with the flags of `W` up to
`S`.  Then the creation column of `Q` at `n` is the monic response of `Y` at `S` times the entry of
the pivot column of `W` at `n`, a local block quantity.

Sorry-free.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

namespace Rational

open PeriodicModule

/-- The entry of the pivot column at a window position is a constant. -/
theorem window_pivot_entry_fixed {X : CornerGluing.Diagram}
    {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {δ : OtherField c.top → OtherField c.top} (hδ : IsDer δ) {N a d : ℕ} (hd : a + d ≤ N)
    {I : Type*} [Fintype I] [DecidableEq I] (r s : I ↪ Fin N) (B : Matrix I I (OtherField c.top))
    (hAB : (residuePhysicalRawMatrix c N).submatrix r s * B = 1)
    (hBA : B * (residuePhysicalRawMatrix c N).submatrix r s = 1)
    (hL : HasSquareCutBefore (fun i => (r i).val) (fun i => (s i).val) a)
    (hR : HasSquareCutBefore (fun i => (r i).val) (fun i => (s i).val) (a + d))
    (hraw : ∀ k, k < d → δ (residuePhysicalLetters c k) = 0)
    (p n : Fin N) (hpa : a ≤ p.val) (hpd : p.val < a + d) (han : a ≤ n.val)
    (hnd : n.val < a + d) :
    δ ((embeddedNegativeInverse r s B *ᵥ Pi.single p (1 : OtherField c.top)) n) = 0 := by
  classical
  let W := residueWindowOfCuts c r s B hAB hBA hd hL hR
  obtain ⟨h1, h2, h3⟩ := W.child_receipt
  let pl : Fin d := ⟨p.val - a, by omega⟩
  let nl : Fin d := ⟨n.val - a, by omega⟩
  have hpl : strideWindow hd pl = p := by
    apply Fin.ext; change a + (p.val - a) = p.val; omega
  have hnl : strideWindow hd nl = n := by
    apply Fin.ext; change a + (n.val - a) = n.val; omega
  have hFB := Fixed.inverse hδ h1 h2 (fun i j => raw_matrix_fixed c hδ hraw _ _)
  have hp2 : strideWindow W.fits pl = p := hpl
  have hn2 : strideWindow W.fits nl = n := hnl
  have h4 := congrFun (congrFun h3 nl) pl
  simp only [Matrix.submatrix_apply] at h4
  rw [hp2, hn2] at h4
  rw [Matrix.mulVec_single_one]
  change δ (W.negative n p) = 0
  rw [h4]
  exact embedded_inverse_fixed hδ _ _ _ hFB nl pl

/-- **The column coefficient of the long probe at a column slot is a constant.** -/
theorem slot_col_coefficient_fixed {X : CornerGluing.Diagram}
    {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {δ : OtherField c.top → OtherField c.top} (hδ : IsDer δ)
    {d : ℕ} {I J K0 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K0] [DecidableEq K0]
    (rowsW colsW : I ↪ Fin (d + 1)) (BW : Matrix I I (OtherField c.top))
    (hABW : (residuePhysicalRawMatrix c (d + 1)).submatrix rowsW colsW * BW = 1)
    (hBAW : BW * (residuePhysicalRawMatrix c (d + 1)).submatrix rowsW colsW = 1)
    (rowsY colsY : J ↪ Fin (d + 1)) (BY : Matrix J J (OtherField c.top))
    (hABY : (residuePhysicalRawMatrix c (d + 1)).submatrix rowsY colsY * BY = 1)
    (rowsQ colsQ : K0 ↪ Fin (d + 1)) (BQ : Matrix K0 K0 (OtherField c.top))
    (hABQ : (residuePhysicalRawMatrix c (d + 1)).submatrix rowsQ colsQ * BQ = 1)
    (S n : Fin (d + 1)) {a : ℕ} (haS : a ≤ S.val) (han : a ≤ n.val) (hnS : n.val ≤ S.val)
    (hn0 : n.val ≠ 0)
    (hrowsW : Set.range rowsW ⊆ insert S (Set.range rowsY))
    (hcolsY : Set.range colsY ⊆ Set.range colsW) (hSW : S ∈ Set.range rowsW)
    (hnY : n ∉ Set.range colsY)
    (hL : HasSquareCutBefore (fun i => (rowsW i).val) (fun i => (colsW i).val) a)
    (hR : HasSquareCutBefore (fun i => (rowsW i).val) (fun i => (colsW i).val) (S.val + 1))
    (hraw : ∀ k, k < S.val + 1 - a → δ (residuePhysicalLetters c k) = 0)
    (hχ : δ (rawProdCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse rowsY colsY BY) (Shields.toeplitzLower (residuePhysicalLetters c)
        (d + 1)) (Pi.single 0 1))) S.val) = 0)
    (hrowsQ : Set.range rowsW ⊆ Set.range rowsQ) (hrowL : ∀ i, (rowsW i).val ≤ S.val)
    (hcolsQ : ∀ k : Fin (d + 1), k.val ≤ S.val → (k ∈ Set.range colsW ↔ k ∈ Set.range colsQ)) :
    δ (columnCoefficients (creationColumn
      (embeddedNegativeInverse rowsQ colsQ BQ) (Shields.toeplitzLower (residuePhysicalLetters c)
        (d + 1)) (Pi.single 0 1)) n.val) = 0 := by
  classical
  set H := residuePhysicalRawMatrix c (d + 1) with hH
  have hHt : H = Shields.toeplitzLower (residuePhysicalLetters c) (d + 1) := rfl
  obtain ⟨χ, hχeq, hχval⟩ := Contact.terminal_correction_row_residual H S rowsY colsY rowsW colsW
    BY BW hABY hABW hBAW hrowsW hcolsY hSW (Pi.single 0 1)
  have hpre := creation_prefix_eq_of_literal_flags (residuePhysicalLetters c) rowsW colsW rowsQ colsQ
    BW BQ S.val hABW hBAW hABQ hrowsQ hrowL hcolsQ
  have hgQ := hpre n hnS
  have hχδ : δ χ = 0 := by
    rw [hχval]
    have := toeplitz_mulVec_eq_rawProdCoeff (residuePhysicalLetters c)
      (creationColumn (embeddedNegativeInverse rowsY colsY BY) H (Pi.single 0 1))
      (Nat.lt_succ_iff.mp S.isLt)
    rw [Fin.eta] at this
    exact (congrArg δ this).trans hχ
  have hd1 : a + (S.val + 1 - a) ≤ d + 1 := by have := S.isLt; omega
  have hν := window_pivot_entry_fixed c hδ hd1 rowsW colsW BW hABW hBAW hL
    (by rw [show a + (S.val + 1 - a) = S.val + 1 by omega]; exact hR) hraw S n haS
    (by omega) han (by omega)
  have hgY : creationColumn (embeddedNegativeInverse rowsY colsY BY) H (Pi.single 0 1) n = 0 := by
    rw [creationColumn, Pi.add_apply, Contact.embedded_apply_eq_zero rowsY colsY BY _ hnY]
    have : (Pi.single 0 (1 : OtherField c.top) : Fin (d + 1) → OtherField c.top) n = 0 :=
      Pi.single_eq_of_ne (fun h => hn0 (by rw [h]; rfl)) _
    rw [this, add_zero]
  have e1 : columnCoefficients (creationColumn
      (embeddedNegativeInverse rowsQ colsQ BQ) H (Pi.single 0 1)) n.val =
      creationColumn (embeddedNegativeInverse rowsW colsW BW) H (Pi.single 0 1) n := by
    have := hgQ
    simp only [columnCoefficients, n.isLt, dite_true]
    exact this.symm
  have e2 : creationColumn (embeddedNegativeInverse rowsW colsW BW) H (Pi.single 0 1) n =
      χ * (embeddedNegativeInverse rowsW colsW BW *ᵥ Pi.single S (1 : OtherField c.top)) n := by
    rw [hχeq, Pi.add_apply, Pi.smul_apply, hgY, zero_add, smul_eq_mul]
  change δ (columnCoefficients (creationColumn
      (embeddedNegativeInverse rowsQ colsQ BQ) H (Pi.single 0 1)) n.val) = 0
  rw [e1, e2]
  exact hδ.mul_fixed hχδ hν

/-- **The column coefficient of the long probe, from flag position statements.** -/
theorem slot_col_of_flags {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) {δ : OtherField c.top → OtherField c.top} (hδ : IsDer δ)
    {d : ℕ} {J K0 : Type*} [Fintype J] [DecidableEq J] [Fintype K0] [DecidableEq K0]
    (rowsY colsY : J ↪ Fin (d + 1)) (BY : Matrix J J (OtherField c.top))
    (hABY : (residuePhysicalRawMatrix c (d + 1)).submatrix rowsY colsY * BY = 1)
    (rowsQ colsQ : K0 ↪ Fin (d + 1)) (BQ : Matrix K0 K0 (OtherField c.top))
    (hABQ : (residuePhysicalRawMatrix c (d + 1)).submatrix rowsQ colsQ * BQ = 1)
    (S n : Fin (d + 1)) {a : ℕ} (haS : a ≤ S.val) (han : a ≤ n.val) (hnS : n.val ≤ S.val)
    (hn0 : n.val ≠ 0)
    (hQY : ∀ i, (rowsQ i).val < S.val → ∃ j, rowsY j = rowsQ i)
    (hYQ : ∀ j, ∃ i, colsQ i = colsY j) (hYlt : ∀ j, (colsY j).val < S.val)
    (hnY : n ∉ Set.range colsY) (hSQ : ∃ i, rowsQ i = S)
    (hL : HasSquareCutBefore (fun i => (rowsQ i).val) (fun i => (colsQ i).val) a)
    (hR : HasSquareCutBefore (fun i => (rowsQ i).val) (fun i => (colsQ i).val) (S.val + 1))
    (hraw : ∀ k, k < S.val + 1 - a → δ (residuePhysicalLetters c k) = 0)
    (hχ : δ (rawProdCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse rowsY colsY BY) (Shields.toeplitzLower (residuePhysicalLetters c)
        (d + 1)) (Pi.single 0 1))) S.val) = 0) :
    δ (columnCoefficients (creationColumn
      (embeddedNegativeInverse rowsQ colsQ BQ) (Shields.toeplitzLower (residuePhysicalLetters c)
        (d + 1)) (Pi.single 0 1)) n.val) = 0 := by
  classical
  obtain ⟨hAW, hBW⟩ := cut_truncation (residuePhysicalLetters c) rowsQ colsQ BQ hABQ hR
  let Jc := {i : K0 // (rowsQ i).val < S.val + 1}
  let e : Jc ↪ K0 := ⟨Subtype.val, Subtype.val_injective⟩
  refine slot_col_coefficient_fixed c hδ (e.trans rowsQ) (e.trans colsQ) (BQ.submatrix e e) hAW hBW
    rowsY colsY BY hABY rowsQ colsQ BQ hABQ S n haS han hnS hn0 ?_ ?_ ?_ hnY ?_ ?_ hraw hχ ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩
    by_cases hlt : (rowsQ i.val).val < S.val
    · obtain ⟨j, hj⟩ := hQY i.val hlt
      exact Or.inr ⟨j, hj⟩
    · have : (rowsQ i.val).val = S.val := by have := i.property; omega
      exact Or.inl (Fin.ext this)
  · rintro _ ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := hYQ j
    have hc : (colsQ i).val < S.val + 1 := by rw [hi]; have := hYlt j; omega
    exact ⟨⟨i, (hR i).mpr hc⟩, hi⟩
  · obtain ⟨i, hi⟩ := hSQ
    exact ⟨⟨i, by rw [hi]; omega⟩, hi⟩
  · intro i
    change (rowsQ i.val).val < a ↔ (colsQ i.val).val < a
    exact hL i.val
  · intro i
    constructor
    · intro _; exact (hR i.val).mp i.property
    · intro _; exact i.property
  · rintro _ ⟨i, rfl⟩; exact ⟨i.val, rfl⟩
  · intro i; exact Nat.lt_succ_iff.mp i.property
  · intro k hk
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.val, rfl⟩
    · rintro ⟨i, hi⟩
      have hc : (colsQ i).val < S.val + 1 := by rw [hi]; omega
      exact ⟨⟨i, (hR i).mpr hc⟩, hi⟩

/-- A square cut forces the pivot row when the long profile has a column that the short one lacks. -/
theorem pivot_row_of_col_count {N : ℕ} {J K0 : Type*} [Fintype J] [DecidableEq J] [Fintype K0]
    [DecidableEq K0] (rowsY colsY : J ↪ Fin N) (rowsQ colsQ : K0 ↪ Fin N) {S : ℕ} {n : Fin N}
    (hQY : ∀ i, (rowsQ i).val < S → ∃ j, rowsY j = rowsQ i)
    (hYQ : ∀ j, ∃ i, colsQ i = colsY j) (hYlt : ∀ j, (colsY j).val < S)
    (hnQ : n ∈ Set.range colsQ) (hnY : n ∉ Set.range colsY) (hnS : n.val < S + 1)
    (hR : HasSquareCutBefore (fun i => (rowsQ i).val) (fun i => (colsQ i).val) (S + 1)) :
    ∃ i, (rowsQ i).val = S := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨i0, hi0⟩ := hnQ
  let Jc := {i : K0 // (rowsQ i).val < S + 1}
  have hcol : ∀ j, ∃ i : Jc, colsQ i.val = colsY j := by
    intro j
    obtain ⟨i, hi⟩ := hYQ j
    have hc : (colsQ i).val < S + 1 := by rw [hi]; have := hYlt j; omega
    exact ⟨⟨i, (hR i).mpr hc⟩, hi⟩
  choose f hf using hcol
  have hfinj : Function.Injective f := by
    intro a b hab
    have : colsY a = colsY b := by rw [← hf a, ← hf b, hab]
    exact colsY.injective this
  have hrow : ∀ i : Jc, ∃ j : J, rowsY j = rowsQ i.val := by
    intro i
    have hlt : (rowsQ i.val).val < S := by
      have h1 := i.property
      have h2 := hno i.val
      omega
    exact hQY i.val hlt
  choose g hg using hrow
  have hginj : Function.Injective g := by
    intro a b hab
    have : rowsQ a.val = rowsQ b.val := by rw [← hg a, ← hg b, hab]
    exact Subtype.ext (rowsQ.injective this)
  have hi0c : (rowsQ i0).val < S + 1 := (hR i0).mpr (show (colsQ i0).val < S + 1 by rw [hi0]; exact hnS)
  have hnot : ¬ Function.Surjective f := by
    intro hsurj
    obtain ⟨j, hj⟩ := hsurj ⟨i0, hi0c⟩
    have h1 := hf j
    rw [hj] at h1
    simp only at h1
    exact hnY ⟨j, by rw [← h1, hi0]⟩
  have h1 : Fintype.card J < Fintype.card Jc :=
    Fintype.card_lt_of_injective_not_surjective f hfinj hnot
  have h2 : Fintype.card Jc ≤ Fintype.card J := Fintype.card_le_of_injective g hginj
  omega

end Rational

end SkewRestorationBash
