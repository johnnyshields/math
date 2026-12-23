-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LowBlockMem.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LowBlockMem.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LowBlockMem.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.FixedLowMem

/-!
# The low unknowns of a square interlaced Jacobi-Trudi system lie in a subfield

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:zero-matrix`, `ph:ordinary-zero`: the
general form of `fixed_low_mem`.  For finite sets of rows `R` and columns `C` of equal size with
equally many entries at most `v`, an invertible board `JT(R, C)` and a solution `g` of
`h_{x-n} + ∑_y g_y h_{x-y} = 0` at every row, the unknowns at the columns at most `v` lie in any
subfield containing the letters `h_m`, `m ≤ v`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison
open scoped Matrix

/-- **The low unknowns lie in any subfield containing the low letters.**  A solution of the
fixed-word equations has its unknowns at the columns at most `v` in a subfield containing
`h_m`, `m ≤ v`: the rows at most `v` meet only those columns, and by the equal counts of
`fixed_low_count` their block is square and invertible because the whole board is. -/
theorem low_block_mem_gen {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
    (S : Subfield K) (v : ℤ) (hS : ∀ m : ℤ, m ≤ v → hk m ∈ S) {n : ℤ} (R C : Finset ℤ)
    (hcard : C.card = R.card) (hCnn : ∀ y ∈ C, 0 ≤ y)
    (hlow : (R.filter (· ≤ v)).card = (C.filter (· ≤ v)).card)
    (hdet : ∀ hcard' : C.card = R.card,
      (jtK hk (decEnum R rfl) (decEnum C hcard')).det ≠ 0)
    (g : ℤ → K)
    (hrow : ∀ x ∈ R, hk (x - n) + ∑ y ∈ C, g y * hk (x - y) = 0) (hn0 : 0 ≤ n) (hnv : n ≤ v) :
    ∀ y ∈ C, y ≤ v → g y ∈ S := by
  classical
  set Rl := R.filter (· ≤ v) with hRl
  set Cl := C.filter (· ≤ v) with hCl
  have hlc : Cl.card = Rl.card := hlow.symm
  set m := Rl.card with hm
  set ξl : Fin m → ℤ := decEnum Rl (rfl : Rl.card = m) with hξl
  set ζl : Fin m → ℤ := decEnum Cl hlc with hζl
  have hξlmem : ∀ i, ξl i ∈ Rl := fun i => decEnum_mem Rl rfl i
  have hζlmem : ∀ j, ζl j ∈ Cl := fun j => decEnum_mem Cl hlc j
  have hξlv : ∀ i, ξl i ≤ v := fun i => (Finset.mem_filter.mp (hξlmem i)).2
  have hζlv : ∀ j, ζl j ≤ v := fun j => (Finset.mem_filter.mp (hζlmem j)).2
  have hξlR : ∀ i, ξl i ∈ R := fun i => (Finset.mem_filter.mp (hξlmem i)).1
  have hζlC : ∀ j, ζl j ∈ C := fun j => (Finset.mem_filter.mp (hζlmem j)).1
  have hζl0 : ∀ j, 0 ≤ ζl j := fun j => hCnn _ (hζlC j)
  have hξinj : Function.Injective ξl := (decEnum_strictAnti Rl rfl).injective
  set D : Matrix (Fin m) (Fin m) K := jtK hk ξl ζl with hD
  -- the low block is invertible
  have hDdet : D.det ≠ 0 := by
    intro h0
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    set ξ : Fin R.card → ℤ := decEnum R rfl with hξ
    set ζ : Fin R.card → ℤ := decEnum C hcard with hζ
    have hdet' := hdet hcard
    set W : ℤ → K := fun x => if h : ∃ i, ξl i = x then w h.choose else 0 with hW
    have hWξ : ∀ i, W (ξl i) = w i := by
      intro i
      have hex : ∃ i', ξl i' = ξl i := ⟨i, rfl⟩
      simp only [hW, dite_eq_left hex]
      rw [hξinj hex.choose_spec]
    have hWoff : ∀ x, x ∉ Rl → W x = 0 := by
      intro x hx
      simp only [hW]
      exact dite_eq_right fun ⟨i, hi⟩ => hx (hi ▸ hξlmem i)
    have hu : (fun i => W (ξ i)) ᵥ* jtK hk ξ ζ = 0 := by
      funext j
      have hjC : ζ j ∈ C := decEnum_mem C hcard j
      have e1 : ∑ i, W (ξ i) * hk (ξ i - ζ j) = ∑ x ∈ R, W x * hk (x - ζ j) :=
        sum_decEnum R rfl (fun x => W x * hk (x - ζ j))
      have e2 : ∑ x ∈ R, W x * hk (x - ζ j) = ∑ x ∈ Rl, W x * hk (x - ζ j) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxl => ?_
        rw [hWoff x hxl, zero_mul]
      have e3 : ∑ x ∈ Rl, W x * hk (x - ζ j) = ∑ i, w i * hk (ξl i - ζ j) := by
        rw [← sum_decEnum Rl rfl (fun x => W x * hk (x - ζ j))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hWξ]
      change ∑ i, W (ξ i) * hk (ξ i - ζ j) = 0
      rw [e1, e2, e3]
      by_cases hy : ζ j ≤ v
      · obtain ⟨j', hj'⟩ := exists_decEnum Cl hlc (Finset.mem_filter.mpr ⟨hjC, hy⟩)
        have := congrFun hw j'
        simp only [Matrix.vecMul, dotProduct, hD, jtK, Matrix.of_apply, Pi.zero_apply] at this
        rw [← hj'] at *
        exact this
      · refine Finset.sum_eq_zero fun i _ => ?_
        rw [hneg _ (by have := hξlv i; omega), mul_zero]
    have hz := Matrix.eq_zero_of_vecMul_eq_zero hdet' hu
    apply hw0
    funext i
    obtain ⟨i', hi'⟩ := exists_decEnum R rfl (hξlR i)
    have := congrFun hz i'
    simp only [Pi.zero_apply] at this
    have hi'' : ξ i' = ξl i := hi'
    rw [hi'', hWξ] at this
    exact this
  -- the low unknowns solve the low block system
  set gl : Fin m → K := fun j => g (ζl j) with hgl
  set b : Fin m → K := fun i => hk (ξl i - n) with hb
  have hsol : D *ᵥ gl = -b := by
    funext i
    have e := hrow (ξl i) (hξlR i)
    have e1 : ∑ y ∈ C, g y * hk (ξl i - y) = ∑ y ∈ Cl, g y * hk (ξl i - y) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hyl => ?_
      have : v < y := by
        by_contra h; exact hyl (Finset.mem_filter.mpr ⟨hy, not_lt.mp h⟩)
      rw [hneg _ (by have := hξlv i; omega), mul_zero]
    have e2 : ∑ j, g (ζl j) * hk (ξl i - ζl j) = ∑ y ∈ Cl, g y * hk (ξl i - y) :=
      sum_decEnum Cl hlc (fun y => g y * hk (ξl i - y))
    simp only [Matrix.mulVec, dotProduct, hD, jtK, Matrix.of_apply, Pi.neg_apply, hgl, hb]
    rw [show ∑ j, hk (ξl i - ζl j) * g (ζl j) = ∑ j, g (ζl j) * hk (ξl i - ζl j) from
      Finset.sum_congr rfl fun j _ => mul_comm _ _, e2, ← e1]
    linear_combination e
  -- the same system over the subfield
  have hentry : ∀ i j, hk (ξl i - ζl j) ∈ S := fun i j =>
    hS _ (by have := hξlv i; have := hζl0 j; omega)
  have hbmem : ∀ i, hk (ξl i - n) ∈ S := fun i => hS _ (by have := hξlv i; omega)
  set D' : Matrix (Fin m) (Fin m) S := Matrix.of fun i j => ⟨hk (ξl i - ζl j), hentry i j⟩
    with hD'
  set b' : Fin m → S := fun i => ⟨hk (ξl i - n), hbmem i⟩ with hb'
  have hmap : D'.map S.subtype = D := by
    ext i j; simp [hD', hD, jtK]
  have hD'det : D'.det ≠ 0 := by
    intro h0
    apply hDdet
    have := RingHom.map_det S.subtype D'
    rw [h0, map_zero, RingHom.mapMatrix_apply, hmap] at this
    exact this.symm
  set y' : Fin m → S := -(D'⁻¹ *ᵥ b') with hy'
  have hy'sol : D' *ᵥ y' = -b' := by
    rw [hy', Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD'det), Matrix.one_mulVec]
  have hyK : D *ᵥ (fun j => (y' j : K)) = -b := by
    funext i
    have := RingHom.map_mulVec S.subtype D' y' i
    rw [hy'sol, hmap] at this
    simp only [Pi.neg_apply, map_neg] at this
    exact this.symm.trans (by simp [hb, hb'])
  have heq : gl = fun j => (y' j : K) := by
    have h1 : D *ᵥ (gl - fun j => (y' j : K)) = 0 := by
      rw [Matrix.mulVec_sub, hsol, hyK, sub_self]
    have := Matrix.eq_zero_of_mulVec_eq_zero hDdet h1
    exact sub_eq_zero.mp this
  intro y hy hyv
  obtain ⟨j, hj'⟩ := exists_decEnum Cl hlc (Finset.mem_filter.mpr ⟨hy, hyv⟩)
  have hj : ζl j = y := hj'
  have := congrFun heq j
  simp only [hgl] at this
  rw [hj] at this
  rw [this]
  exact (y' j).2

end SkewRibbonRecognition
