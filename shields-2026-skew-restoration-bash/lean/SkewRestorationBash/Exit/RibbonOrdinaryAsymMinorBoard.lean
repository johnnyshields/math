/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymEmbedRange
import SkewRestorationBash.Exit.RibbonOrdinaryAsymMinorDiff
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFlagWords
import SkewRestorationBash.Exit.RibbonOrdinaryAsymZeroLiveNorm
import SkewRestorationBash.Exit.RibbonLiveWindowNative
import SkewRestorationBash.Exit.AsymCapInverse

/-!
# A window with one slot pair deleted is the minor of the full window

Two windows of one diagram whose closed words differ by deleting one row slot and one column slot
of the first have normalized inverses that are the embedded inverse of a board and of its minor, with
the same Toeplitz gauge.  The deleted entry of the first inverse is nonzero.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

section Kernel

variable {ι I C I' C' K : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C] [Fintype I'] [DecidableEq I'] [Fintype C'] [DecidableEq C']
  [Field K]

/-- A board with a left inverse on flag lists of the same ranges has trivial column kernel. -/
theorem kernel_trivial_of_range (M : Matrix ι ι K) (rows : I ↪ ι) (cols : C ↪ ι)
    (rows' : I' ↪ ι) (cols' : C' ↪ ι) (V' : Matrix C' I' K)
    (hr : Set.range rows = Set.range rows') (hc : Set.range cols = Set.range cols')
    (hVA' : V' * M.submatrix rows' cols' = 1) :
    ∀ u : C → K, (∀ i, ∑ k, M (rows i) (cols k) * u k = 0) → u = 0 := by
  obtain ⟨e1, he1⟩ := exists_equiv_of_range_eq rows rows' hr
  obtain ⟨e2, he2⟩ := exists_equiv_of_range_eq cols cols' hc
  intro u hu
  let u' : C' → K := fun k' => u (e2.symm k')
  have hA : (M.submatrix rows' cols').mulVec u' = 0 := by
    ext i'
    have hi := hu (e1.symm i')
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply]
    rw [← Equiv.sum_comp e2 (fun k' => M (rows' i') (cols' k') * u' k')]
    simp only [u', Equiv.symm_apply_apply]
    rw [← hi]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he2 k]
    have : rows' i' = rows (e1.symm i') := by
      rw [← he1 (e1.symm i'), Equiv.apply_symm_apply]
    rw [this]
  have hu' : u' = 0 := by
    calc u' = (V' * M.submatrix rows' cols').mulVec u' := by rw [hVA', Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hA, Matrix.mulVec_zero]
  ext k
  have := congrFun hu' (e2 k)
  simpa [u'] using this

end Kernel

section Window

variable {ι s : Type*} [DecidableEq ι] [Fintype ι] [Fintype s] [DecidableEq s]

/-- The range of a flag list with one flag removed. -/
theorem mem_range_rowsWithout (r : s ↪ ι) (t : s) (x : ι) :
    x ∈ Set.range (rowsWithout r t) ↔ x ∈ Set.range r ∧ x ≠ r t := by
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    exact ⟨⟨i, rfl⟩, fun h => hi (r.injective h)⟩
  · rintro ⟨⟨i, rfl⟩, hx⟩
    exact ⟨⟨i, fun h => hx (by rw [h])⟩, rfl⟩

/-- The range of a flag list with one flag removed, columns. -/
theorem mem_range_colsWithout (r : s ↪ ι) (t : s) (x : ι) :
    x ∈ Set.range (colsWithout r t) ↔ x ∈ Set.range r ∧ x ≠ r t :=
  mem_range_rowsWithout r t x

end Window

/-- Two windows whose closed words differ by one row slot and one column slot: the second is the
minor of the first, in one Toeplitz gauge. -/
theorem window_minor_board (D : Diagram) (hD : IsConnectedSkew D) {n : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {t₁ t₀ d : ℕ}
    (h1 : 1 ≤ t₁) (h0 : 1 ≤ t₀) (ht₁ : t₁ + d ≤ n + 1) (ht₀ : t₀ + d ≤ n + 1)
    (hl₁ : HasPhysicalSquareCutBefore D t₁) (hr₁ : HasPhysicalSquareCutBefore D (t₁ + d))
    (hl₀ : HasPhysicalSquareCutBefore D t₀) (hr₀ : HasPhysicalSquareCutBefore D (t₀ + d))
    {a b : ℕ} (ha : a < d) (hb : b < d)
    (hXa : Xw D ((t₁ + a : ℕ) : ℤ) = 1) (hYb : Yw D ((t₁ + b : ℕ) : ℤ) = 1)
    (hw : ∀ x : ℕ, x < d →
      Xw D ((t₀ + x : ℕ) : ℤ) = Xw D ((t₁ + x : ℕ) : ℤ) - (if x = a then 1 else 0) ∧
      Yw D ((t₀ + x : ℕ) : ℤ) = Yw D ((t₁ + x : ℕ) : ℤ) - (if x = b then 1 else 0)) :
    let P := (cellProfile D).2
    let g := wholeCreationCoefficients P hN
    ∃ hg : g 0 = 1, ∃ (s : Finset (Fin (cellProfile D).1)) (r c : ↥s ↪ Fin d)
      (V : Matrix ↥s ↥s CohField) (t bot : ↥s),
      (r t).val = a ∧ (c bot).val = b ∧ V bot t ≠ 0 ∧
      (physicalRawMatrix d).submatrix r c * V = 1 ∧
      (∀ x, x ∈ Set.range r ↔ strideWindow ht₁ x ∈
        Set.range (wholeProperRows (cellProfile D).2 hN)) ∧
      (∀ x, x ∈ Set.range c ↔ strideWindow ht₁ x ∈
        Set.range (wholeProperCols (cellProfile D).2 hN)) ∧
      (emptyRibbonPhysicalQ D hN).submatrix (strideWindow ht₁) (strideWindow ht₁) =
        normalizedInverse (toeplitzGaugeUnit d hg) (embeddedNegativeInverse r c V) ∧
      (emptyRibbonPhysicalQ D hN).submatrix (strideWindow ht₀) (strideWindow ht₀) =
        normalizedInverse (toeplitzGaugeUnit d hg) (embeddedNegativeInverse (rowsWithout r t)
          (colsWithout c bot) (minorInverse V t bot)) := by
  intro P g
  obtain ⟨hg, s₁, r₁, c₁, V₁, iAB₁, iBA₁, hR₁, hC₁, hQ₁, -, -⟩ := link_window_data' D hN ht₁ hl₁ hr₁
  obtain ⟨hg', s₀, r₀, c₀, V₀, iAB₀, iBA₀, hR₀, hC₀, hQ₀, -, -⟩ := link_window_data' D hN ht₀ hl₀ hr₀
  have rowIff : ∀ (tt : ℕ) (hx : 1 ≤ tt) (htt : tt + d ≤ n + 1) (x : Fin d),
      strideWindow htt x ∈ Set.range (wholeProperRows (cellProfile D).2 hN) ↔
        Xw D ((tt + x.val : ℕ) : ℤ) = 1 := fun tt hx htt x =>
    proper_row_mem_iff_Xw D hD hN (p := tt + x.val) (by omega) (by omega) (by omega)
  have colIff : ∀ (tt : ℕ) (hx : 1 ≤ tt) (htt : tt + d ≤ n + 1) (x : Fin d),
      strideWindow htt x ∈ Set.range (wholeProperCols (cellProfile D).2 hN) ↔
        Yw D ((tt + x.val : ℕ) : ℤ) = 1 := fun tt hx htt x =>
    proper_col_mem_iff_Yw D hD hN (p := tt + x.val) (by omega) (by omega) (by omega)
  obtain ⟨t, ht⟩ := (hR₁ ⟨a, ha⟩).mpr ((rowIff t₁ h1 ht₁ ⟨a, ha⟩).mpr hXa)
  obtain ⟨bot, hbot⟩ := (hC₁ ⟨b, hb⟩).mpr ((colIff t₁ h1 ht₁ ⟨b, hb⟩).mpr hYb)
  have hrr : Set.range r₀ = Set.range (rowsWithout r₁ t) := by
    ext x
    rw [mem_range_rowsWithout, hR₀ x, rowIff t₀ h0 ht₀ x, hR₁ x, rowIff t₁ h1 ht₁ x, ht]
    have hx := (hw x.val x.isLt).1
    constructor
    · intro h
      rw [hx] at h
      by_cases hxa : x.val = a
      · rw [if_pos hxa, hxa, hXa] at h
        norm_num at h
      · refine ⟨by simpa [hxa] using h, fun hh => hxa (by rw [hh])⟩
    · rintro ⟨h, hne⟩
      rw [hx]
      have : x.val ≠ a := fun hh => hne (Fin.ext hh)
      simpa [this] using h
  have hcc : Set.range c₀ = Set.range (colsWithout c₁ bot) := by
    ext x
    rw [mem_range_colsWithout, hC₀ x, colIff t₀ h0 ht₀ x, hC₁ x, colIff t₁ h1 ht₁ x, hbot]
    have hx := (hw x.val x.isLt).2
    constructor
    · intro h
      rw [hx] at h
      by_cases hxb : x.val = b
      · rw [if_pos hxb, hxb, hYb] at h
        norm_num at h
      · refine ⟨by simpa [hxb] using h, fun hh => hxb (by rw [hh])⟩
    · rintro ⟨h, hne⟩
      rw [hx]
      have : x.val ≠ b := fun hh => hne (Fin.ext hh)
      simpa [this] using h
  have hne : V₁ bot t ≠ 0 :=
    corner_ne_zero_of_minor_kernel ((physicalRawMatrix d).submatrix r₁ c₁) V₁ iAB₁ t bot
      (fun u hu => kernel_trivial_of_range (physicalRawMatrix d) (rowsWithout r₁ t)
        (colsWithout c₁ bot) r₀ c₀ V₀ hrr.symm hcc.symm iBA₀ u hu)
  have hmin := (inverse_minor_eq_schur ((physicalRawMatrix d).submatrix r₁ c₁) V₁ iAB₁ iBA₁ t bot
    hne).1
  have hemb := embedded_eq_of_range (physicalRawMatrix d) (rowsWithout r₁ t) (colsWithout c₁ bot)
    (minorInverse V₁ t bot) r₀ c₀ V₀ hrr.symm hcc.symm hmin iBA₀
  refine ⟨hg, s₁, r₁, c₁, V₁, t, bot, by rw [ht], by rw [hbot], hne, iAB₁, hR₁, hC₁, hQ₁, ?_⟩
  rw [hQ₀, hemb]

end SkewRestorationBash
