-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/FixedLowMem.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/FixedLowMem.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/FixedLowMem.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.FixedBoardAgree

/-!
# The low unknowns of the fixed-word system lie in the letter field of the mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): at a mixed landing the fixed rows and
the unknown columns have equally many entries at most `v`, and the rows at most `v` meet no
column above `v`.  The fixed board is therefore block triangular at `v` with square blocks, and
the unknowns at columns at most `v` solve the low block system alone.  They lie in any subfield
containing the letters `h_0, …, h_v`.

* `fixed_low_count`: the fixed rows and the unknown columns have equally many entries at most `v`.
* `fixed_low_mem`: a solution of the fixed-word equations has its low unknowns in the subfield.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison
open scoped Matrix

theorem card_gt_split (S : Finset ℤ) {v r : ℤ} (h : v < r) :
    (S.filter (v < ·)).card =
      (S.filter fun x => v < x ∧ x < r).card + (S.filter (r ≤ ·)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, h1⟩
      by_cases h2 : x < r
      · exact Or.inl ⟨hx, h1, h2⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, h1, -⟩ | ⟨hx, h1⟩)
      · exact ⟨hx, h1⟩
      · exact ⟨hx, by omega⟩
  · exact Finset.disjoint_filter.2 fun x _ h1 h2 => by omega

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

/-- **The fixed rows and columns have equally many entries at most `v`.** -/
theorem fixed_low_count {n : ℤ} (hn : n ∈ betaY μ.E) (hnv : n ≤ μ.width) :
    ((fixedRows μ).filter (· ≤ (μ.width : ℤ))).card =
      ((fixedCols μ s n).filter (· ≤ (μ.width : ℤ))).card := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  set r := μ.period
  set v : ℤ := (μ.width : ℤ) with hvdef
  have hvr : v < r := by omega
  have hv0 : 0 ≤ v := by omega
  have hX : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ (span μ.E : ℤ) ∧ Xw μ.E x = 1 :=
    mem_betaX_iff_Xw hJ
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < (span μ.E : ℤ) ∧ Yw μ.E y = 1 :=
    mem_betaY_iff_Yw hJ
  have hhi := fixed_hi_count hl hc hph hn (by omega)
  obtain ⟨hcard, -⟩ := fixed_counts hl hc hph hn
  -- the private counts
  have hcardp : (privY μ).card = (privX μ).card := by
    have hmid := legal_mid_card hl
    have eX : (privX μ).card =
        ((Finset.Ioo (μ.width : ℤ) r).filter fun i => Xw μ.E i = 1).card := by
      congr 1; ext x
      simp only [privX, Finset.mem_filter, Finset.mem_Ioo, hX]
      constructor
      · rintro ⟨⟨-, -, h⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, h⟩
      · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨by omega, by omega, h⟩, h1, h2⟩
    have eY : (privY μ).card =
        ((Finset.Ioo (μ.width : ℤ) r).filter fun i => Yw μ.E i = 1).card := by
      congr 1; ext x
      simp only [privY, Finset.mem_filter, Finset.mem_Ioo, hY]
      constructor
      · rintro ⟨⟨-, -, h⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, h⟩
      · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨by omega, by omega, h⟩, h1, h2⟩
    rw [← eX, ← eY] at hmid; exact_mod_cast hmid
  have hRmid : (fixedRows μ).filter (fun x => v < x ∧ x < r) = privX μ := by
    ext x
    simp only [fixedRows, privX, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨h | ⟨a, ha, rfl⟩, h1, h2⟩
      · exact ⟨h, h1, h2⟩
      · have := ha.2.1; omega
    · rintro ⟨h, h1, h2⟩; exact ⟨Or.inl h, h1, h2⟩
  have hCmid : (fixedCols μ s n).filter (fun x => v < x ∧ x < r) = privY μ := by
    ext x
    simp only [fixedCols, privY, Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
      Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨((h | h) | ⟨a, ha, rfl⟩), h1, h2⟩
      · omega
      · exact ⟨h.2, h1, h2⟩
      · have := ha.2.1; omega
    · rintro ⟨h, h1, h2⟩; exact ⟨Or.inl (Or.inr ⟨by omega, h⟩), h1, h2⟩
  have e1 := card_gt_split (fixedRows μ) hvr
  have e2 := card_gt_split (fixedCols μ s n) hvr
  rw [hRmid] at e1
  rw [hCmid] at e2
  have e3 := Finset.card_filter_add_card_filter_not (s := fixedRows μ) (fun x => x ≤ v)
  have e4 := Finset.card_filter_add_card_filter_not (s := fixedCols μ s n) (fun x => x ≤ v)
  have e5 : ((fixedRows μ).filter fun x => ¬ x ≤ v) = (fixedRows μ).filter (v < ·) := by
    ext x; simp
  have e6 : ((fixedCols μ s n).filter fun x => ¬ x ≤ v) = (fixedCols μ s n).filter (v < ·) := by
    ext x; simp
  rw [e5] at e3
  rw [e6] at e4
  have hhi' : ((fixedRows μ).filter (r ≤ ·)).card = ((fixedCols μ s n).filter (r ≤ ·)).card :=
    hhi
  omega

/-- **The low unknowns lie in any subfield containing the low letters.**  A solution of the
fixed-word equations has its unknowns at the columns at most `v` in a subfield containing
`h_m`, `m ≤ v`: the rows at most `v` meet only those columns, and by the equal counts of
`fixed_low_count` their block is square and invertible because the whole board is. -/
theorem fixed_low_mem {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
    (S : Subfield K) (hS : ∀ m : ℤ, m ≤ (μ.width : ℤ) → hk m ∈ S) {n : ℤ}
    (hn : n ∈ betaY μ.E) (hn0 : 0 ≤ n) (hnv : n ≤ μ.width)
    (hdet : ∀ hcard' : (fixedCols μ s n).card = (fixedRows μ).card,
      (jtK hk (decEnum (fixedRows μ) rfl) (decEnum (fixedCols μ s n) hcard')).det ≠ 0)
    (g : ℤ → K)
    (hrow : ∀ x ∈ fixedRows μ, hk (x - n) + ∑ y ∈ fixedCols μ s n, g y * hk (x - y) = 0) :
    ∀ y ∈ fixedCols μ s n, y ≤ (μ.width : ℤ) → g y ∈ S := by
  classical
  set v : ℤ := (μ.width : ℤ) with hvdef
  set R := fixedRows μ with hR
  set C := fixedCols μ s n with hC
  obtain ⟨hcard, -⟩ := fixed_counts hl hc hph hn
  have hCnn : ∀ y ∈ C, 0 ≤ y := fixedCols_nonneg hl hc hph
  have hlow := fixed_low_count hl hc hph hn hnv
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

end Actual

end SkewRibbonRecognition
