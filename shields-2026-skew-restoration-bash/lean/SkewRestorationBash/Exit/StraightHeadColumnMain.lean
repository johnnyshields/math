/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadColumnNative
import SkewRestorationBash.Exit.StraightHeadNoReturnRank
import SkewRestorationBash.Exit.StraightHeadFreeCard

/-!
# `a27geometry:straight-head-consumer`, the straight-column case

For a mark whose overlap is a straight column (case `(V,H)` with the column words) every interior
free head of the mate is `N_0` (all flags) or `N_1` (rows `1..w` and columns `0..w-1`), with no
hypothesis on the mate's central boards.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField CohRing)

open scoped Classical in
theorem cells_free_heads_native_col {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTHr : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTFr : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hWne : η.W.Nonempty) (hb : η.case = .b) (hwpos : 1 ≤ η.width)
    (hWx : ∀ x : ℤ, 0 ≤ x → x ≤ (η.width : ℤ) → Xw η.W x = (if 1 ≤ x then 1 else 0))
    (hWy : ∀ x : ℤ, 0 ≤ x → x ≤ (η.width : ℤ) → Yw η.W x = (if x ≤ (η.width : ℤ) - 1 then 1 else 0)) :
    ∀ j ∈ (Finset.Icc 1 (span C - 1)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)) ∧
          ¬ PlacedPositiveComponent (chartBeta H) ((j - 1) * η.period.toNat)
            ((j - 1) * η.period.toNat + (η.period.toNat + η.width))),
      (∀ i : ℕ, i ≤ η.width → Xw H ((j * η.period.toNat + i : ℕ) : ℤ) = (if 1 ≤ i then 1 else 0) ∧
          Yw H ((j * η.period.toNat + i : ℕ) : ℤ) = (if i ≤ η.width - 1 then 1 else 0)) ∨
      (∀ i : ℕ, i ≤ η.width → Xw H ((j * η.period.toNat + i : ℕ) : ℤ) = 1 ∧
          Yw H ((j * η.period.toNat + i : ℕ) : ℤ) = 1) := by
  have hF : IsConnectedSkew (η.compose C) := hη.isConnectedSkew_compose hC
  have hspanF : span (η.compose C) = n + 1 := by
    rw [← hspan]; exact span_eq_of_cellSchur_eq hF hH hwhole.symm
  have hgridF : ∀ j, j < span C →
      GridBoundaryReturn (η.compose C) (j * η.period.toNat) (η.period.toNat + η.width)
          (η.width + 1) ∧
        GridBoundaryReturn (η.compose C) (j * η.period.toNat) (η.period.toNat + η.width)
          η.period.toNat := by
    intro j hj
    have h1 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inl rfl)
    have h2 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inr rfl)
    exact ⟨h1.1.1, h2.1.1⟩
  have hgridH : ∀ j, j < span C →
      GridBoundaryReturn H (j * η.period.toNat) (η.period.toNat + η.width) (η.width + 1) ∧
        GridBoundaryReturn H (j * η.period.toNat) (η.period.toNat + η.width) η.period.toNat := by
    intro j hj
    have h1 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inl rfl)
    have h2 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inr rfl)
    exact ⟨h1.2.1, h2.2.1⟩
  obtain ⟨A, B, ρA, ρB, hprodF, hrankF, h11, h00⟩ := free_heads_source_eval hη hq hC hC₂ hd hne hN
    hw hTF hgridF
  have hdetH := cells_head_budget_det_noreturn hη hq hC hC₂ hd hne hH hwhole hM hspan hp hN hw hTH
    hTF hTHr hTFr A B hprodF
  have hrankH := cells_head_budget_rank_noreturn hη hq hC hC₂ hd hne hH hwhole hM hspan hp hN hw
    hTH hTF hTHr hTFr ρA ρB hrankF
  set p := η.period.toNat with hpdef
  set M := span C with hMdef
  set S11 := (Finset.Icc 1 (M - 1)).filter (fun j => coarseX C j = 1 ∧ coarseY C j = 1) with hS11
  set S00 := (Finset.Icc 1 (M - 1)).filter (fun j => coarseX C j = 0 ∧ coarseY C j = 0) with hS00
  -- the source values
  have hfreeF : ∀ j ∈ Finset.Icc 1 (M - 1), ((coarseX C j = 1 ∧ coarseY C j = 1) ∨
      (coarseX C j = 0 ∧ coarseY C j = 0)) →
      (¬ PlacedPositiveComponent (chartBeta (η.compose C)) (j * p) (j * p + (p + η.width)) ∧
        ¬ PlacedPositiveComponent (chartBeta (η.compose C)) ((j - 1) * p)
          ((j - 1) * p + (p + η.width))) := by
    intro j hj hb
    have := Finset.mem_Icc.mp hj
    exact (free_grid_iff_bits hη hq hC hC₂ hd hne this.1 (by omega)).mpr hb
  have hsrc : ∀ j ∈ Finset.Icc 1 (M - 1), ((coarseX C j = 1 ∧ coarseY C j = 1) ∨
      (coarseX C j = 0 ∧ coarseY C j = 0)) →
      ((coarseX C j = 1 ∧ coarseY C j = 1) →
        properWindowDet (cellProfile (η.compose C)).2 hTF (j * p) (j * p + (η.width + 1)) =
            physEval (colDet η.width) ∧
          properWindowRank (cellProfile (η.compose C)).2 hTF (j * p) (j * p + (η.width + 1)) =
            η.width) ∧
      ((coarseX C j = 0 ∧ coarseY C j = 0) →
        properWindowDet (cellProfile (η.compose C)).2 hTF (j * p) (j * p + (η.width + 1)) = 1 ∧
          properWindowRank (cellProfile (η.compose C)).2 hTF (j * p) (j * p + (η.width + 1)) =
            η.width + 1) := by
    intro j hj hb'
    have hj' := Finset.mem_Icc.mp hj
    obtain ⟨hv, hv'⟩ := hfreeF j hj hb'
    have hbal := free_head_window_balanced hTF hN hw hgridF (by omega) hv (Or.inr hv')
    exact col_source_window hη hq hWne hb hwpos hWx hWy hC rfl hN hw hTF hj'.1 (by omega) hbal
  have hAu : A ^ S11.card = (physEval (colDet η.width)) ^ S11.card := by
    rcases Nat.eq_zero_or_pos S11.card with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      have hjm := (Finset.mem_filter.mp hj)
      have e1 := (h11 j hj).1
      rw [(hsrc j hjm.1 (Or.inl hjm.2)).1 hjm.2 |>.1] at e1
      rw [← e1]
  have hBz : B ^ S00.card = 1 := by
    rcases Nat.eq_zero_or_pos S00.card with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      have hjm := (Finset.mem_filter.mp hj)
      have e1 := (h00 j hj).1
      rw [(hsrc j hjm.1 (Or.inr hjm.2)).2 hjm.2 |>.1] at e1
      rw [← e1]; simp
  have hrho : S11.card * ρA + S00.card * ρB =
      S11.card * η.width + S00.card * (η.width + 1) := by
    have hA' : S11.card * ρA = S11.card * η.width := by
      rcases Nat.eq_zero_or_pos S11.card with h0 | hpos
      · rw [h0]; simp
      · obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
        have hjm := (Finset.mem_filter.mp hj)
        have e1 := (h11 j hj).2
        have e2 := (hsrc j hjm.1 (Or.inl hjm.2)).1 hjm.2 |>.2
        have : ρA = η.width := by rw [← e1]; exact e2
        rw [this]
    have hB' : S00.card * ρB = S00.card * (η.width + 1) := by
      rcases Nat.eq_zero_or_pos S00.card with h0 | hpos
      · rw [h0]; simp
      · obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
        have hjm := (Finset.mem_filter.mp hj)
        have e1 := (h00 j hj).2
        have e2 := (hsrc j hjm.1 (Or.inr hjm.2)).2 hjm.2 |>.2
        have : ρB = η.width + 1 := by rw [← e1]; exact e2
        rw [this]
    omega
  -- the mate's free heads as a family of flag sets
  set J' := (Finset.Icc 1 (M - 1)).filter (fun j =>
      ¬ PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + η.width)) ∧
      ¬ PlacedPositiveComponent (chartBeta H) ((j - 1) * p) ((j - 1) * p + (p + η.width))) with hJ'
  let R : J' → Finset (Fin (η.width + 1)) := fun i =>
    Finset.univ.filter fun a : Fin (η.width + 1) => Xw H ((i.1 * p + a.val : ℕ) : ℤ) = 1
  let C' : J' → Finset (Fin (η.width + 1)) := fun i =>
    Finset.univ.filter fun a : Fin (η.width + 1) => Yw H ((i.1 * p + a.val : ℕ) : ℤ) = 1
  have key : ∀ i : J', ∃ (k : ℕ) (hR : (R i).card = k) (hC : (C' i).card = k),
      properWindowRank (cellProfile H).2 hTH (i.1 * p) (i.1 * p + (η.width + 1)) = k ∧
      properWindowDet (cellProfile H).2 hTH (i.1 * p) (i.1 * p + (η.width + 1)) =
        setDetK (R i) (C' i) k hR hC := by
    intro i
    have hi := Finset.mem_filter.mp i.2
    have hi1 := Finset.mem_Icc.mp hi.1
    have hbal := free_head_window_balanced hTH hN hw hgridH (j := i.1) (by omega) hi.2.1
      (Or.inr hi.2.2)
    have hpp : 0 < p := by have := hη.period_pos; omega
    have hb : i.1 * p + (η.width + 1) ≤ n + 1 := by
      have : (i.1 + 1) * p ≤ M * p := Nat.mul_le_mul_right _ (by omega)
      have h2 : (i.1 + 1) * p = i.1 * p + p := by ring
      omega
    exact properWindow_words_flags hH hTH (Nat.mul_pos (by omega) hpp) hb hbal
  choose k hRk hCk hrk hdt using key
  have hprod' : ∏ i : J', setDetK (R i) (C' i) (k i) (hRk i) (hCk i) =
      (physEval (colDet η.width)) ^ S11.card := by
    have h1 : ∏ i : J', setDetK (R i) (C' i) (k i) (hRk i) (hCk i) =
        ∏ i : J', properWindowDet (cellProfile H).2 hTH (i.1 * p) (i.1 * p + (η.width + 1)) :=
      Finset.prod_congr rfl fun i _ => (hdt i).symm
    rw [h1, Finset.prod_coe_sort J' (fun j => properWindowDet (cellProfile H).2 hTH (j * p)
      (j * p + (η.width + 1)))]
    rw [hdetH, hAu, hBz, mul_one]
  have hsum' : ∑ i : J', k i = S11.card * η.width + S00.card * (η.width + 1) := by
    have h1 : ∑ i : J', k i = ∑ i : J', (properWindowRows (cellProfile H).2 hTH (i.1 * p)
        (i.1 * p + (η.width + 1))).card :=
      Finset.sum_congr rfl fun i _ => (hrk i).symm
    rw [h1, Finset.sum_coe_sort J' (fun j => (properWindowRows (cellProfile H).2 hTH (j * p)
      (j * p + (η.width + 1))).card), hrankH, hrho]
  have hJcard : J'.card = S11.card + S00.card :=
    free_heads_card_eq hη hq hC hC₂ hd hne hH hwhole (by omega) hspan hN
  have hnat := native_col_flags_of_budget' (Finset.univ : Finset J') hwpos k R C' hRk hCk
    (u := S11.card) (z := S00.card) hprod' (by simpa using hJcard) (by simpa using hsum')
  intro j hj
  have hj' : j ∈ J' := hj
  have hn := hnat ⟨j, hj'⟩ (Finset.mem_univ _)
  have hjb := Finset.mem_filter.mp hj'
  have hj1 := Finset.mem_Icc.mp hjb.1
  have hbitX : ∀ i : ℕ, i ≤ η.width → (Xw H ((j * p + i : ℕ) : ℤ) = 0 ∨ Xw H ((j * p + i : ℕ) : ℤ) = 1) := by
    intro i hi
    have : j * p + i ≤ n + 1 := by
      have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right _ (by omega)
      have h2 : (j + 1) * p = j * p + p := by ring
      omega
    exact Xw_bit hH (by positivity) (by rw [show (span H : ℤ) = ((n + 1 : ℕ) : ℤ) by exact_mod_cast hspan]; exact_mod_cast this)
  have hbitY : ∀ i : ℕ, i ≤ η.width → (Yw H ((j * p + i : ℕ) : ℤ) = 0 ∨ Yw H ((j * p + i : ℕ) : ℤ) = 1) := by
    intro i hi
    have : j * p + i ≤ n + 1 := by
      have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right _ (by omega)
      have h2 : (j + 1) * p = j * p + p := by ring
      omega
    exact Yw_bit hH (by positivity) (by rw [show (span H : ℤ) = ((n + 1 : ℕ) : ℤ) by exact_mod_cast hspan]; exact_mod_cast this)
  rcases hn with ⟨hR1, hC1⟩ | ⟨hR0, hC0⟩
  · left
    intro i hi
    have hi' : i < η.width + 1 := by omega
    have mx : (⟨i, hi'⟩ : Fin (η.width + 1)) ∈ R ⟨j, hj'⟩ ↔ 1 ≤ i := by
      rw [hR1]; simp
    have my : (⟨i, hi'⟩ : Fin (η.width + 1)) ∈ C' ⟨j, hj'⟩ ↔ i ≤ η.width - 1 := by
      rw [hC1]; simp
    simp only [R, C', Finset.mem_filter, Finset.mem_univ, true_and] at mx my
    refine ⟨?_, ?_⟩
    · by_cases h1 : 1 ≤ i
      · rw [if_pos h1]; exact mx.mpr h1
      · rw [if_neg h1]; exact (hbitX i hi).resolve_right (fun h => h1 (mx.mp h))
    · by_cases h1 : i ≤ η.width - 1
      · rw [if_pos h1]; exact my.mpr h1
      · rw [if_neg h1]; exact (hbitY i hi).resolve_right (fun h => h1 (my.mp h))
  · right
    intro i hi
    have hi' : i < η.width + 1 := by omega
    have mx : (⟨i, hi'⟩ : Fin (η.width + 1)) ∈ R ⟨j, hj'⟩ := by rw [hR0]; simp
    have my : (⟨i, hi'⟩ : Fin (η.width + 1)) ∈ C' ⟨j, hj'⟩ := by rw [hC0]; simp
    simp only [R, C', Finset.mem_filter, Finset.mem_univ, true_and] at mx my
    exact ⟨mx, my⟩

end SkewRestorationBash
