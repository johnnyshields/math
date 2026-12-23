/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.EmptyRibbonEnergy
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkEmbed
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkWindow

/-!
# Window data with the flag positions

The restriction of the complete physical inverse to a cut window, with the positions of the
restricted flags recorded: the window flag of each index sits at the original position minus the
window start, so a monotone pairing of the original flags restricts to a monotone pairing.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohRing CohField)
open SkewGluing MarkedInner

variable {n : ℕ}

private theorem link_phys_toeplitz_cut (c : ℕ → CohField) (L : ℕ) :
    ordinarySeatCut (Shields.toeplitzLower c (n + 1)) L := by
  intro i j hi hj
  rw [Shields.toeplitzLower_apply, ite_eq_right (by omega)]

private theorem link_phys_raw_window (c : ℕ → CohField) {a d : ℕ}
    (h : a + d ≤ n + 1) :
    (Shields.toeplitzLower c (n + 1)).submatrix (strideWindow h) (strideWindow h) =
      Shields.toeplitzLower c d := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, Shields.toeplitzLower_apply]
  change (if a + j.val ≤ a + i.val then c ((a + i.val) - (a + j.val)) else 0) = _
  have he : a + j.val ≤ a + i.val ↔ j.val ≤ i.val := by omega
  have hs : (a + i.val) - (a + j.val) = i.val - j.val := by omega
  simp only [he, hs]

-- TODO-COPIED from SkewRestorationBash/EmptyRibbonEnergy.lean `empty_window_native`; the only
-- additions are the two position conclusions at the end of the statement.
theorem link_window_native {I : Type*} [Fintype I] [DecidableEq I] {a d : ℕ}
    (h : a + d ≤ n + 1) (rows cols : I ↪ Fin (n + 1)) (B : Matrix I I CohField)
    (hAB : (physicalRawMatrix (n + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (n + 1)).submatrix rows cols = 1)
    (hl : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) a)
    (hr : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (a + d)) :
    ∃ (s : Finset I) (r c : ↥s ↪ Fin d) (D : Matrix ↥s ↥s CohField),
      (physicalRawMatrix d).submatrix r c * D = 1 ∧
      D * (physicalRawMatrix d).submatrix r c = 1 ∧
      (∀ x, x ∈ Set.range r ↔ strideWindow h x ∈ Set.range rows) ∧
      (∀ x, x ∈ Set.range c ↔ strideWindow h x ∈ Set.range cols) ∧
      (embeddedNegativeInverse rows cols B).submatrix (strideWindow h) (strideWindow h) =
        embeddedNegativeInverse r c D ∧
      (∀ i, a + (r i).val = (rows i.val).val) ∧ (∀ i, a + (c i).val = (cols i.val).val) := by
  classical
  let s : Finset I := Finset.univ.filter fun i => a ≤ (rows i).val ∧ (rows i).val < a + d
  have hrows (i : I) : i ∈ s ↔ a ≤ (rows i).val ∧ (rows i).val < a + d := by simp [s]
  have hcols (i : I) : i ∈ s ↔ a ≤ (cols i).val ∧ (cols i).val < a + d := by
    rw [hrows i, hr i, row_col_from_cut_iff hl i]
  let w := strideWindow h
  have hw : Function.Injective w := by
    intro x y hxy
    apply Fin.ext
    have hv := congrArg Fin.val hxy
    change a + x.val = a + y.val at hv
    omega
  let restrict (e : I ↪ Fin (n + 1))
      (he : ∀ i : ↥s, a ≤ (e i.val).val ∧ (e i.val).val < a + d) : ↥s ↪ Fin d :=
    { toFun := fun i => ⟨(e i.val).val - a, by have := he i; omega⟩
      inj' := by
        intro i j hij
        apply Subtype.ext
        apply e.injective
        apply Fin.ext
        have ht := congrArg Fin.val hij
        change (e i.val).val - a = (e j.val).val - a at ht
        have := he i
        have := he j
        omega }
  let r := restrict rows (fun i => (hrows i.val).mp i.property)
  let c := restrict cols (fun i => (hcols i.val).mp i.property)
  let D := B.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)
  have hrestrict (e : I ↪ Fin (n + 1))
      (he : ∀ i : ↥s, a ≤ (e i.val).val ∧ (e i.val).val < a + d) (i : ↥s) :
      w (restrict e he i) = e i.val := by
    apply Fin.ext
    change a + ((e i.val).val - a) = (e i.val).val
    have := he i
    omega
  have hrw (i : ↥s) : w (r i) = rows i.val :=
    hrestrict rows (fun k => (hrows k.val).mp k.property) i
  have hcw (i : ↥s) : w (c i) = cols i.val :=
    hrestrict cols (fun k => (hcols k.val).mp k.property) i
  have hmem (e : I ↪ Fin (n + 1)) (he : ∀ i, i ∈ s ↔
      a ≤ (e i).val ∧ (e i).val < a + d) (x : Fin d) :
      x ∈ Set.range (restrict e (fun i => (he i.val).mp i.property)) ↔
        w x ∈ Set.range e := by
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, (hrestrict e (fun k => (he k.val).mp k.property) i).symm⟩
    · rintro ⟨i, hi⟩
      have hwi : (w x).val = a + x.val := rfl
      have hpos := x.isLt
      have hi' := congrArg Fin.val hi
      have hsi : i ∈ s := (he i).mpr (by omega)
      exact ⟨⟨i, hsi⟩, hw ((hrestrict e (fun k => (he k.val).mp k.property) ⟨i, hsi⟩).trans hi)⟩
  have hR (x : Fin d) : x ∈ Set.range r ↔ w x ∈ Set.range rows := hmem rows hrows x
  have hC (x : Fin d) : x ∈ Set.range c ↔ w x ∈ Set.range cols := hmem cols hcols x
  let H := (physicalRawMatrix (n + 1)).submatrix rows cols
  have hraw (i j : ↥s) : physicalRawMatrix d (r i) (c j) = H i.val j.val := by
    have he := congrFun (congrFun (link_phys_raw_window physicalLetters h) (r i)) (c j)
    change physicalRawMatrix (n + 1) (w (r i)) (w (c j)) =
      physicalRawMatrix d (r i) (c j) at he
    rw [hrw, hcw] at he
    exact he.symm
  have hrawzero (i j : I) (hij : (rows i).val < (cols j).val) : H i j = 0 := by
    change physicalRawMatrix (n + 1) (rows i) (cols j) = 0
    exact link_phys_toeplitz_cut physicalLetters (cols j).val _ _ hij le_rfl
  have hBzero (L : ℕ)
      (hsq : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) L)
      (i j : I) (hi : (cols i).val < L) (hj : L ≤ (rows j).val) : B i j = 0 := by
    let raw := SkewCoframeRigidity.Coframe.letterOf physicalLetters
    let R (k : I) := (rows k).val
    let C (k : I) := (cols k).val
    let A := cutRawMatrix raw R C
    have hA : A = H := by
      apply Matrix.ext
      intro l k
      exact (physical_raw_matrix_apply (rows l) (cols k)).symm
    have hInv : B * A = 1 := hA.symm ▸ hBA
    have hunit : IsUnit A :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hInv)
    have hs := full_inverse_reindexed_at_cut raw
      (fun _ h => SkewCoframeRigidity.Coframe.letterOf_of_neg physicalLetters h)
      R C L hsq hunit
    let l : BeforeCut R L := ⟨i, (hsq i).mpr hi⟩
    let k : FromCut R L := ⟨j, not_lt.mpr hj⟩
    have hz := congrFun (congrFun hs (Sum.inl l)) (Sum.inr k)
    change A⁻¹ i j = 0 at hz
    have hB : A⁻¹ = B := Matrix.inv_eq_left_inv hInv
    exact (congrArg (fun X : Matrix I I CohField => X i j) hB).symm.trans hz
  have hsum (f : I → CohField) (hf : ∀ k, k ∉ s → f k = 0) :
      (∑ k : ↥s, f k.val) = ∑ k : I, f k := by
    rw [← Finset.sum_subtype s (fun _ => Iff.rfl) f]
    exact Finset.sum_subset (Finset.subset_univ s) (fun k _ hk => hf k hk)
  have hsubset (k : I) (hk : k ∉ s) : (rows k).val < a ∨ a + d ≤ (rows k).val := by
    have hn := (hrows k).not.mp hk
    omega
  have horI (i j : ↥s) :
      (1 : Matrix I I CohField) i.val j.val = (1 : Matrix ↥s ↥s CohField) i j := by
    simp only [Matrix.one_apply, Subtype.coe_inj]
  have hlaw : (physicalRawMatrix d).submatrix r c * D = 1 := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, D, hraw]
    have hzero : ∀ k : I, k ∉ s → H i.val k * B k j.val = 0 := by
      intro k hk
      rcases hsubset k hk with bk | bk
      · have hkc := (hl k).mp bk
        rw [hBzero a hl k j.val hkc ((hrows j.val).mp j.property).1, mul_zero]
      · have hkc := (row_col_from_cut_iff hr k).mp bk
        rw [hrawzero i.val k (((hrows i.val).mp i.property).2.trans_le hkc), zero_mul]
    have he := congrFun (congrFun hAB i.val) j.val
    change (∑ k : I, H i.val k * B k j.val) = _ at he
    exact (hsum (fun k : I => H i.val k * B k j.val) hzero).trans (he.trans (horI i j))
  have hrlaw : D * (physicalRawMatrix d).submatrix r c = 1 := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, D, hraw]
    have hzero : ∀ k : I, k ∉ s → B i.val k * H k j.val = 0 := by
      intro k hk
      rcases hsubset k hk with bk | bk
      · rw [hrawzero k j.val (bk.trans_le ((hcols j.val).mp j.property).1), mul_zero]
      · rw [hBzero (a + d) hr i.val k ((hcols i.val).mp i.property).2 bk, zero_mul]
    have he := congrFun (congrFun hBA i.val) j.val
    change (∑ k : I, B i.val k * H k j.val) = _ at he
    exact (hsum (fun k : I => B i.val k * H k j.val) hzero).trans (he.trans (horI i j))
  refine ⟨s, r, c, D, hlaw, hrlaw, hR, hC, ?_, fun i => congrArg Fin.val (hrw i),
    fun i => congrArg Fin.val (hcw i)⟩
  apply Matrix.ext
  intro x y
  change embeddedNegativeInverse rows cols B (w x) (w y) = embeddedNegativeInverse r c D x y
  by_cases hx : x ∈ Set.range c
  · by_cases hy : y ∈ Set.range r
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      simp only [hrw, hcw, embed_apply_flags, D, Matrix.submatrix_apply]
    · rw [embed_apply_not_row _ _ _ _ ((hR y).not.mp hy),
        embed_apply_not_row _ _ _ _ hy]
  · rw [embed_apply_not_col _ _ _ ((hC x).not.mp hx) _,
      embed_apply_not_col _ _ _ hx _]

section WindowData

local notation "Top" => ((n + 1 : ℕ) : ℤ)

theorem link'_embedding_positions (D : Diagram) (hD : (cellProfile D).2.xi 0 = Top)
    (i : Fin (cellProfile D).1) :
    (wholeProperRows (cellProfile D).2 hD i).val =
        SkewCoframeRigidity.Coframe.rowPos (SkewAreaInduction.profileBetaDiagram (cellProfile D).2) i ∧
    (wholeProperCols (cellProfile D).2 hD i).val =
      SkewCoframeRigidity.Coframe.colPos (SkewAreaInduction.profileBetaDiagram (cellProfile D).2) i := by
  let P := (cellProfile D).2
  let B := SkewAreaInduction.profileBetaDiagram P
  have hr := SkewCoframeRigidity.Coframe.rowPos_cast B i
  have hc := SkewCoframeRigidity.Coframe.colPos_cast B i
  change (SkewCoframeRigidity.Coframe.rowPos B i : ℤ) =
    wholeProperRowFlags P i - P.zeta (Fin.last _) at hr
  change (SkewCoframeRigidity.Coframe.colPos B i : ℤ) =
    wholeProperColFlags P i - P.zeta (Fin.last _) at hc
  rw [P.zeta_last, sub_zero] at hr hc
  exact ⟨by exact_mod_cast (whole_proper_row_int P hD i).trans hr.symm,
    by exact_mod_cast (whole_proper_col_int P hD i).trans hc.symm⟩

private theorem link'_square_embeddings (D : Diagram) (hD : (cellProfile D).2.xi 0 = Top)
    {x : ℕ} (hc : HasPhysicalSquareCutBefore D x) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hD i).val)
      (fun i => (wholeProperCols (cellProfile D).2 hD i).val) x := by
  intro i
  obtain ⟨hr, hc'⟩ := link'_embedding_positions D hD i
  change (wholeProperRows (cellProfile D).2 hD i).val < x ↔
    (wholeProperCols (cellProfile D).2 hD i).val < x
  rw [hr, hc']
  exact hc i

/-- The flag data of one cut window, with the positions of the window flags. -/
theorem link_window_data' (D : Diagram) (hD : (cellProfile D).2.xi 0 = Top) {t d : ℕ}
    (ht : t + d ≤ n + 1) (hl : HasPhysicalSquareCutBefore D t)
    (hr : HasPhysicalSquareCutBefore D (t + d)) :
    let P := (cellProfile D).2
    let g := wholeCreationCoefficients P hD
    ∃ hg : g 0 = 1,
      ∃ (s : Finset (Fin (cellProfile D).1)) (r c : ↥s ↪ Fin d) (V : Matrix ↥s ↥s CohField),
        (physicalRawMatrix d).submatrix r c * V = 1 ∧
        V * (physicalRawMatrix d).submatrix r c = 1 ∧
        (∀ x, x ∈ Set.range r ↔ strideWindow ht x ∈
          Set.range (wholeProperRows (cellProfile D).2 hD)) ∧
        (∀ x, x ∈ Set.range c ↔ strideWindow ht x ∈
          Set.range (wholeProperCols (cellProfile D).2 hD)) ∧
        (emptyRibbonPhysicalQ D hD).submatrix (strideWindow ht) (strideWindow ht) =
          normalizedInverse (toeplitzGaugeUnit d hg) (embeddedNegativeInverse r c V) ∧
        (∀ i, t + (r i).val = (wholeProperRows (cellProfile D).2 hD i.val).val) ∧
        (∀ i, t + (c i).val = (wholeProperCols (cellProfile D).2 hD i.val).val) := by
  intro P g
  let rows := wholeProperRows P hD
  let cols := wholeProperCols P hD
  let B := wholeProperInverse P
  have hg : g 0 = 1 :=
    embedded_creation_coefficient_zero rows cols B (whole_proper_cols_ne_zero P hD)
  obtain ⟨hAB, hBA⟩ := whole_proper_inverse_laws P hD
  have hl' := link'_square_embeddings D hD hl
  have hr' := link'_square_embeddings D hD hr
  obtain ⟨s, r, c, V, iAB, iBA, hR, hC, hV, hrv, hcv⟩ :=
    link_window_native ht rows cols B hAB hBA hl' hr'
  refine ⟨hg, s, r, c, V, iAB, iBA, hR, hC, ?_, hrv, hcv⟩
  change (normalizedInverse (toeplitzGaugeUnit (n + 1) hg)
    (embeddedNegativeInverse rows cols B)).submatrix _ _ = _
  rw [ordinary_normalized_window _ ht g hg
    (ordinary_raw_cut_of_square_flags rows cols B hBA _ hl')
    (ordinary_raw_cut_of_square_flags rows cols B hBA _ hr')]
  exact congrArg (normalizedInverse (toeplitzGaugeUnit d hg)) hV

end WindowData

end SkewRestorationBash
