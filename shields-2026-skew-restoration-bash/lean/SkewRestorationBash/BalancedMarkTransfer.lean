/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.MarkTransfer
import SkewGluing.Aligned.OrdinaryEdge
import SkewAreaInduction.SingleAnchorRestoration
import SkewAreaInduction.MarkedFlagCalibration
import SkewRestorationBash.CellMarkTransport
import SkewRestorationBash.PrefixSquare

/-!
# Balanced lower heads carry the original mark

The two original lower-outer readings have the same one-seat head. The
physical pair observation supplies its square on the complete mate readings.
The returned endpoint steps give actual cells in both end windows through the
closed compiler. Full mark locality then transfers all legality conditions,
including the hatted mark, with no change of attachment case.
-/

namespace SkewRestorationBash

open scoped Matrix Polynomial
open SkewGluing MarkedInner SkewAreaInduction

private noncomputable abbrev BetaOf (A : Diagram) := profileBetaDiagram (cellProfile A).2

private theorem proper_range_one {A : Diagram} (hA : IsConnectedSkew A)
    (hM : 2 ≤ SkewGluing.span A) :
    (1 ∈ Set.range (SkewCoframeRigidity.Coframe.rowPos (BetaOf A)) ↔ Xw A 1 = 1) ∧
    (1 ∈ Set.range (SkewCoframeRigidity.Coframe.colPos (BetaOf A)) ↔ Yw A 1 = 1) := by
  let D := BetaOf A
  have hn : SkewCoframeRigidity.IsNorm D := (cellProfile A).2.zeta_last
  have hspan : SkewCoframeRigidity.Coframe.span D = SkewGluing.span A := by
    obtain ⟨v, hv⟩ := hA.exists_translate_cells
    rw [profileBetaDiagram_span]
    exact ((congrArg SkewGluing.span hv).trans (span_translate v)).symm
  have hword := native_beta_words hA (k := 1) (by omega)
    (by exact_mod_cast (by omega : 1 ≤ SkewGluing.span A))
  have hx : (1 : ℤ) ∈ SkewRibbonPeriod.betaX A ↔ (1 : ℤ) ∈ Set.range D.row := by
    change (1 : ℤ) ∈ Finset.univ.image (cellProfile A).2.xi ↔
      (1 : ℤ) ∈ Set.range (cellProfile A).2.xi
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  have hy : (1 : ℤ) ∈ SkewRibbonPeriod.betaY A ↔ (1 : ℤ) ∈ Set.range D.col := by
    change (1 : ℤ) ∈ Finset.univ.image (cellProfile A).2.zeta ↔
      (1 : ℤ) ∈ Set.range (cellProfile A).2.zeta
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  have hr := hx.symm.trans hword.1
  have hc := hy.symm.trans hword.2
  rw [SkewCoframeRigidity.Coframe.mem_range_row D hn, hspan] at hr
  rw [SkewCoframeRigidity.Coframe.mem_range_col D hn] at hc
  have hneq : (1 : ℤ) ≠ (SkewGluing.span A : ℤ) := by omega
  have hr' : (∃ i ∈ SkewCoframeRigidity.Coframe.rowSet D, (1 : ℤ) = (i : ℤ)) ↔ Xw A 1 = 1 :=
    by simpa only [hneq, false_or] using hr
  have hc' : (∃ i ∈ SkewCoframeRigidity.Coframe.colSet D, (1 : ℤ) = (i : ℤ)) ↔ Yw A 1 = 1 :=
    by simpa only [one_ne_zero, false_or] using hc
  have hset (f : Fin (cellProfile A).1 → ℕ) :
      (∃ i ∈ Finset.univ.image f, (1 : ℤ) = (i : ℤ)) ↔ 1 ∈ Set.range f := by
    constructor
    · rintro ⟨i, hi, he⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨j, by omega⟩
    · rintro ⟨j, hj⟩
      exact ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j), by omega⟩
  exact ⟨(hset (SkewCoframeRigidity.Coframe.rowPos D)).symm.trans hr',
    (hset (SkewCoframeRigidity.Coframe.colPos D)).symm.trans hc'⟩

private theorem reflected_head_bits {A : Diagram} (hA : IsConnectedSkew A)
    (hM : 2 ≤ SkewGluing.span A) :
    Xw (SkewGluing.rotate A) 1 = Yw A ((SkewGluing.span A : ℤ) - 1) ∧
      Yw (SkewGluing.rotate A) 1 = Xw A ((SkewGluing.span A : ℤ) - 1) := by
  have hMr : SkewGluing.span (SkewGluing.rotate A) = SkewGluing.span A := span_rotate
  constructor
  · rw [Xw_of_mem (by omega) (by omega), Yw_of_mem (by omega) (by omega), wordB_rotate hA]
  · rw [Yw_of_mem (by omega) (by omega), Xw_of_mem (by omega) (by omega), wordA_rotate hA]

private theorem head_height_one {A : Diagram} (h : Xw A 1 = Yw A 1) : hwd A 1 = 1 := by
  have hh := hwd_succ A (k := 0) le_rfl
  rw [zero_add, hwd_zero, h, sub_self, add_zero] at hh
  exact hh

/-- The complete balanced lower-outer observation, compared at precision two.
The original whole gives the pair identity; neither mate cut is a hypothesis. -/
theorem balanced_outer_head_return {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hM : 2 ≤ SkewGluing.span A) (hAB : cellSchur A = cellSchur B)
    (hleft : Xw A 1 = Yw A 1)
    (hright : Xw A ((SkewGluing.span A : ℤ) - 1) = Yw A ((SkewGluing.span A : ℤ) - 1))
    (hbal : Xw A 1 = Xw A ((SkewGluing.span A : ℤ) - 1)) :
    (Xw A 1 = Xw B 1 ∧ Yw A 1 = Yw B 1) ∧
      (Xw A ((SkewGluing.span A : ℤ) - 1) = Xw B ((SkewGluing.span B : ℤ) - 1) ∧
        Yw A ((SkewGluing.span A : ℤ) - 1) = Yw B ((SkewGluing.span B : ℤ) - 1)) ∧
      HasPhysicalSquareCutBefore B 2 ∧ HasPhysicalSquareCutBefore (SkewGluing.rotate B) 2 := by
  have hAr := isConnectedSkew_rotate hA
  have hBr := isConnectedSkew_rotate hB
  have hMr : 2 ≤ SkewGluing.span (SkewGluing.rotate A) := by rwa [span_rotate]
  have hNB := span_eq_of_cellSchur_eq hA hB hAB
  have hMB : 2 ≤ SkewGluing.span B := hNB ▸ hM
  have hMBr : 2 ≤ SkewGluing.span (SkewGluing.rotate B) := by rwa [span_rotate]
  have hR := reflected_head_bits hA hM
  have hLr : Xw (SkewGluing.rotate A) 1 = Yw (SkewGluing.rotate A) 1 := by
    rw [hR.1, hR.2, hright]
  have hAl := head_height_one hleft
  have hAr' := head_height_one hLr
  have cutA : HasPhysicalSquareCutBefore A 2 :=
    nativeCut_of_hwd_pred hA (by omega) hM (by simpa using hAl)
  have hhead (k : ℕ) (hk : k < 2) :
      (cellPhysicalCoframe (SkewGluing.rotate A)).coeff k = (cellPhysicalCoframe A).coeff k := by
    apply cell_coframe_window_of_words hAr hA (q := 2) (by omega) hMr hM
      (by simpa using hAr') (by simpa using hAl) _ hk
    intro j hj
    interval_cases j
    · simp only [Nat.cast_zero, Xw_zero, Yw_zero, and_self]
    · simp only [Nat.cast_one]
      exact ⟨hR.1.trans (hright.symm.trans hbal.symm), hR.2.trans (hbal.symm.trans hleft)⟩
  have hproduct (k : ℕ) (hk : k < 2) :
      (cellPhysicalCoframe (SkewGluing.rotate B) * cellPhysicalCoframe B).coeff k =
        (cellPhysicalCoframe A * cellPhysicalCoframe A).coeff k := by
    rw [original_paired_coframe_product_before_cut hA hB hAB hM k hk,
      Polynomial.coeff_mul, Polynomial.coeff_mul]
    exact Finset.sum_congr rfl fun i hi => by
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
      rw [hhead _ (by omega)]
  have hreturn := native_prefix_square (l := 1) (U := BetaOf (SkewGluing.rotate B))
    (V := BetaOf B) (G := BetaOf A) (profileBetaDiagram_connected _)
    (profileBetaDiagram_connected _) (profileBetaDiagram_connected _)
    (cellProfile (SkewGluing.rotate B)).2.zeta_last (cellProfile B).2.zeta_last cutA hproduct
  have hret := hreturn.2.2 1 (by omega)
  have hG := proper_range_one hA hM
  have hB₁ := proper_range_one hB hMB
  have hB₂ := proper_range_one hBr hMBr
  have hx : Xw A 1 = Xw B 1 := by
    have he := hG.1.symm.trans (hret.2.2.1.symm.trans hB₁.1)
    rcases Xw_bit hA (k := 1) (by omega) (by omega) with ha | ha <;>
      rcases Xw_bit hB (k := 1) (by omega) (by omega) with hb | hb <;> omega
  have hy : Yw A 1 = Yw B 1 := by
    have he := hG.2.symm.trans (hret.2.2.2.1.symm.trans hB₁.2)
    rcases Yw_bit hA (k := 1) (by omega) (by omega) with ha | ha <;>
      rcases Yw_bit hB (k := 1) (by omega) (by omega) with hb | hb <;> omega
  have hBR := reflected_head_bits hB hMB
  have hxr : Xw A ((SkewGluing.span A : ℤ) - 1) = Xw B ((SkewGluing.span B : ℤ) - 1) := by
    rw [← hbal, hleft, ← hBR.2]
    have he := hG.2.symm.trans (hret.2.1.symm.trans hB₂.2)
    rcases Yw_bit hA (k := 1) (by omega) (by omega) with ha | ha <;>
      rcases Yw_bit hBr (k := 1) (by omega) (by omega) with hb | hb <;> omega
  have hyr : Yw A ((SkewGluing.span A : ℤ) - 1) = Yw B ((SkewGluing.span B : ℤ) - 1) := by
    rw [← hright, ← hbal, ← hBR.1]
    have he := hG.1.symm.trans (hret.1.symm.trans hB₂.1)
    rcases Xw_bit hA (k := 1) (by omega) (by omega) with ha | ha <;>
      rcases Xw_bit hBr (k := 1) (by omega) (by omega) with hb | hb <;> omega
  exact ⟨⟨hx, hy⟩, ⟨hxr, hyr⟩, hreturn.2.1, hreturn.1⟩

private theorem minContent_eq_zero_of_sw {A : Diagram} (hA : IsConnectedSkew A)
    (h : sw A = 0) : minContent A = 0 := by
  have e := content_sw hA.2.1
  rw [h] at e
  simpa [content] using e.symm

private theorem normalized_outer_data {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (ha : sw A = 0) (hb : sw B = 0)
    (hspan : SkewGluing.span A = SkewGluing.span B) (hM : 2 ≤ SkewGluing.span A)
    (hx : Xw A 1 = Xw B 1) (hy : Yw A 1 = Yw B 1) :
    minContent A = 0 ∧ minContent B = 0 ∧ maxContent A = maxContent B ∧
      (∀ J : ℤ, J = 0 ∨ J = 1 → diagLo A J = diagLo B J ∧ diagHi A J = diagHi B J) := by
  have ma := minContent_eq_zero_of_sw hA ha
  have mb := minContent_eq_zero_of_sw hB hb
  have ha' := span_eq_of_isConnectedSkew hA
  have hb' := span_eq_of_isConnectedSkew hB
  have he : maxContent A = maxContent B := by omega
  have loA : diagLo A 0 = 0 := by
    have e := congrArg Prod.fst ha
    change diagLo A (minContent A) = 0 at e
    rwa [ma] at e
  have loB : diagLo B 0 = 0 := by
    have e := congrArg Prod.fst hb
    change diagLo B (minContent B) = 0 at e
    rwa [mb] at e
  have hiA := (D_ends hA).1
  have hiB := (D_ends hB).1
  rw [ma, loA] at hiA
  rw [mb, loB] at hiB
  refine ⟨ma, mb, he, ?_⟩
  intro J hJ
  rcases hJ with rfl | rfl
  · exact ⟨loA.trans loB.symm, hiA.symm.trans hiB⟩
  · rw [Xw_of_mem (by omega) (by omega), Xw_of_mem (by omega) (by omega)] at hx
    rw [Yw_of_mem (by omega) (by omega), Yw_of_mem (by omega) (by omega)] at hy
    unfold wordB bitB at hx
    unfold wordA bitA at hy
    simp only [ma, mb, zero_add, sub_self, loA, loB, ← hiA, ← hiB] at hx hy
    exact ⟨by omega, by omega⟩

private theorem class_prefix_mem_eq {η : MarkedInner} {A B : Diagram}
    {fLo fHi gLo gHi : ℤ → ℤ → ℤ} {m M : ℤ}
    (hA : ClassRows (η.compose A) (minContent η.E) η.period η.widthZ m M fLo fHi)
    (hB : ClassRows (η.compose B) (minContent η.E) η.period η.widthZ m M gLo gHi)
    (h : ∀ J a, J = 0 ∨ J = 1 → fLo J a = gLo J a ∧ fHi J a = gHi J a)
    {x : ℤ × ℤ} (hx : 0 ≤ content x - minContent η.E)
    (hx' : content x - minContent η.E < 2 * η.period) :
    x ∈ η.compose A ↔ x ∈ η.compose B := by
  obtain ⟨J, a, ha, haq, hdecomp⟩ := hA.decomp (content x)
  have hq := hA.hq
  have hJ : J = 0 ∨ J = 1 := by
    by_cases hl : J < 0
    · have hm := mul_le_mul_of_nonneg_right (show J ≤ -1 by omega) hq.le
      nlinarith
    by_cases hu : 2 ≤ J
    · have hm := mul_le_mul_of_nonneg_right hu hq.le
      nlinarith
    omega
  have he : (x.1, x.1 + (minContent η.E + (J * η.period + a))) = x := by
    rw [← hdecomp]
    ext <;> simp [content]
  have hh := h J a hJ
  rw [← he, hA.rows J a x.1 ha haq, hB.rows J a x.1 ha haq, hh.1, hh.2]

private theorem normalized_compose_prefix_mem_ne_c {η : MarkedInner}
    (hη : η.IsLegal) (hc : η.case ≠ .c) {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (ha : sw A = 0) (hb : sw B = 0)
    (hspan : SkewGluing.span A = SkewGluing.span B) (hM : 2 ≤ SkewGluing.span A)
    (hx : Xw A 1 = Xw B 1) (hy : Yw A 1 = Yw B 1)
    {x : ℤ × ℤ} (hx₀ : 0 ≤ content x - minContent η.E)
    (hx₁ : content x - minContent η.E < 2 * η.period) :
    x ∈ η.compose A ↔ x ∈ η.compose B := by
  obtain ⟨ma, mb, hmax, hdiag⟩ := normalized_outer_data hA hB ha hb hspan hM hx hy
  have hmax₁ : 1 ≤ maxContent A := by
    have h := span_eq_of_isConnectedSkew hA
    omega
  have hd0 := hdiag 0 (Or.inl rfl)
  have hd1 := hdiag 1 (Or.inr rfl)
  have hlo (J : ℤ) (hj : J = 0 ∨ J = 1) : diagLo A J = diagLo B J := (hdiag J hj).1
  have hhi (J : ℤ) (hj : J = 0 ∨ J = 1) : diagHi A J = diagHi B J := (hdiag J hj).2
  by_cases hE : η.W = ∅
  · have hη' : η.IsLegalEmpty := ⟨hη, hE⟩
    have cA := hη'.classRows hA
    have cB := hη'.classRows hB
    rw [ma] at cA
    rw [mb, ← hmax] at cB
    apply class_prefix_mem_eq cA cB _ hx₀ hx₁
    intro J a hj
    simp only [oRowLo, oRowHi, hη'.case_a, hlo J hj, hhi J hj, and_self]
  · have hη' : η.IsLegalNonempty := ⟨hη, Finset.nonempty_iff_ne_empty.mpr hE⟩
    by_cases hm : η.case.IsMixed
    · have hcase : η.case = .d := hm.resolve_left hc
      obtain ⟨s, t, hp⟩ := hη'.exists_phases
      have hst := hη'.phases_lt (Or.inr hcase) hp
      have cA := mix_classRows hη' hA hcase hp hst
      have cB := mix_classRows hη' hB hcase hp hst
      rw [ma] at cA
      rw [mb, ← hmax] at cB
      apply class_prefix_mem_eq cA cB _ hx₀ hx₁
      intro J a hj
      rcases hj with rfl | rfl
      · simp [mixLo, ma, mb, ← hmax, oRowLo, hcase, hd0.1, hd0.2,
          show 0 ≤ maxContent A by omega]
      · simp [mixLo, ma, mb, ← hmax, oRowLo, hcase, hd0.1, hd0.2, hd1.1, hd1.2, hmax₁,
          show 0 ≤ maxContent A by omega]
    · have cA := ord_classRows hη' hA hm
      have cB := ord_classRows hη' hB hm
      rw [ma] at cA
      rw [mb, ← hmax] at cB
      apply class_prefix_mem_eq cA cB _ hx₀ hx₁
      intro J a hj
      rcases hj with rfl | rfl
      · cases hcase : η.case <;>
          simp [ordLo, ordHi, ma, mb, ← hmax, oRowLo, oRowHi, hcase, hd0.1, hd0.2,
            show 0 ≤ maxContent A by omega]
      · cases hcase : η.case <;>
          simp [ordLo, ordHi, ma, mb, ← hmax, oRowLo, oRowHi, hcase, hd0.1, hd0.2, hd1.1, hd1.2,
            hmax₁, show 0 ≤ maxContent A by omega]

private theorem normalized_compose_prefix_mem {η : MarkedInner} (hη : η.IsLegal)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (ha : sw A = 0) (hb : sw B = 0) (hspan : SkewGluing.span A = SkewGluing.span B)
    (hM : 2 ≤ SkewGluing.span A) (hx : Xw A 1 = Xw B 1) (hy : Yw A 1 = Yw B 1)
    {x : ℤ × ℤ} (hx₀ : 0 ≤ content x - minContent η.E)
    (hx₁ : content x - minContent η.E < 2 * η.period) :
    x ∈ η.compose A ↔ x ∈ η.compose B := by
  by_cases hc : η.case = .c
  · have hW : η.W.Nonempty := by
      rcases hη.1.2 with he | he
      · have hcase : η.case = .a := he.2.2
        rw [hc] at hcase
        cases hcase
      · exact he.1
    have hη' := isLegal_anti hη hW
    have hcase : η.anti.case ≠ .c := by simp [MarkedInner.anti, hc, AttachCase.anti]
    have hm : minContent η.anti.E = minContent η.E := minContent_antitranspose η.E
    let y : ℤ × ℤ := (-x.2, -x.1)
    have hh : content y = content x := content_antitranspose x
    have H := normalized_compose_prefix_mem_ne_c hη' hcase hA hB ha hb hspan hM hx hy
      (x := y) (by rwa [hh, hm]) (by rwa [hh, hm, period_anti])
    rw [← antitranspose_compose_of_isLegal hη hA, ← antitranspose_compose_of_isLegal hη hB,
      mem_antitranspose, mem_antitranspose] at H
    simpa [y] using H
  · exact normalized_compose_prefix_mem_ne_c hη hc hA hB ha hb hspan hM hx hy hx₀ hx₁

private theorem profile_extreme_rows {n : ℕ} (P : Profile n) :
    (sw P.cells).1 = (n : ℤ) ∧ (ne P.cells).1 = 0 := by
  have hs : (((n : ℕ) : ℤ), (n : ℤ)) ∈ P.cells := by
    have hp := P.r_pos (Fin.last n)
    have he := P.xi_sub_zeta (Fin.last n)
    have hm := (Profile.mem_cells_fin P (Fin.last n) (n : ℤ)).mpr
      (by simp only [Fin.val_last, P.zeta_last] at *; omega)
    simpa only [Fin.val_last] using hm
  have hn : ((0 : ℤ), P.xi 0 - 1) ∈ P.cells := by
    have hp := P.r_pos 0
    have he := P.xi_sub_zeta 0
    have hm := (Profile.mem_cells_fin P 0 (P.xi 0 - 1)).mpr
      (by simp only [Fin.val_zero, Nat.cast_zero, add_zero]; omega)
    simpa only [Fin.val_zero, Nat.cast_zero] using hm
  have hmin : minContent P.cells = 0 := by
    apply minContent_eq_of
    · simpa [content] using content_mem_contents hs
    · intro k hk
      rw [Profile.contents_cells, Finset.mem_Icc] at hk
      exact hk.1
  have hmax : maxContent P.cells = P.xi 0 - 1 := by
    apply maxContent_eq_of
    · simpa [content] using content_mem_contents hn
    · intro k hk
      rw [Profile.contents_cells, Finset.mem_Icc] at hk
      exact hk.2
  have hsw := eq_sw_of_content P.isConnectedSkew_cells hs (by rw [hmin]; simp [content])
  have hne := eq_ne_of_content P.isConnectedSkew_cells hn (by rw [hmax]; simp [content])
  exact ⟨(congrArg Prod.fst hsw).symm, (congrArg Prod.fst hne).symm⟩

/-- Coequal connected diagrams have the same northeast cell in their
common southwest-normalized frame. -/
theorem coequal_normalized_ne {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hAB : cellSchur A = cellSchur B) :
    ne (normalize A) = ne (normalize B) := by
  have hrow (D : Diagram) (hD : IsConnectedSkew D) :
      (ne (normalize D)).1 = -((numRows D : ℤ) - 1) := by
    obtain ⟨v, hv⟩ := hD.exists_translate_cells
    let P := (cellProfile D).2
    have hp : D = translate v P.cells := hv
    have he := profile_extreme_rows P
    have hcount : numRows D = (cellProfile D).1 + 1 :=
      (congrArg numRows hp).trans (numRows_translate_cells P v)
    have hs : (sw D).1 = ((cellProfile D).1 : ℤ) + v.1 := calc
      _ = (sw (translate v P.cells)).1 := congrArg (fun X => (sw X).1) hp
      _ = (sw P.cells).1 + v.1 := congrArg Prod.fst (sw_translate P.cells_nonempty v)
      _ = _ := congrArg (fun r : ℤ => r + v.1) he.1
    have hn : (ne D).1 = v.1 := calc
      _ = (ne (translate v P.cells)).1 := congrArg (fun X => (ne X).1) hp
      _ = (ne P.cells).1 + v.1 := congrArg Prod.fst (ne_translate P.cells_nonempty v)
      _ = _ := by rw [he.2, zero_add]
    unfold SkewGluing.normalize
    rw [ne_translate hD.2.1, Prod.fst_add, Prod.fst_neg, hs, hn, hcount]
    push_cast
    ring
  have hf := (hrow A hA).trans ((congrArg (fun n : ℕ => -((n : ℤ) - 1))
    (numRows_eq_of_cellSchur_eq hA hB hAB)).trans (hrow B hB).symm)
  have hc : content (ne (normalize A)) = content (ne (normalize B)) := by
    rw [content_ne (isConnectedSkew_normalize hA).2.1,
      content_ne (isConnectedSkew_normalize hB).2.1, maxContent_normalize hA,
      maxContent_normalize hB, span_eq_of_cellSchur_eq hA hB hAB]
  exact Prod.ext hf (by
    change (ne (normalize A)).2 - (ne (normalize A)).1 =
      (ne (normalize B)).2 - (ne (normalize B)).1 at hc
    omega)

private theorem normalized_outer_first_bits {A : Diagram} (hA : IsConnectedSkew A)
    (hM : 2 ≤ SkewGluing.span A) :
    Xw (normalize A) 1 = Xw A 1 ∧ Yw (normalize A) 1 = Yw A 1 := by
  have hN : (1 : ℤ) < SkewGluing.span A := by omega
  have hN' : (1 : ℤ) < SkewGluing.span (normalize A) := by rwa [span_normalize]
  rw [Xw_of_mem le_rfl hN', Xw_of_mem le_rfl hN,
    Yw_of_mem le_rfl hN', Yw_of_mem le_rfl hN]
  exact ⟨wordB_translate hA _ le_rfl hN, wordA_translate hA _ le_rfl hN⟩

/-- The complete first two period windows of the actual composites agree after
southwest normalization when the first outer steps agree. -/
theorem normalized_composite_first {η : MarkedInner} (hη : η.IsLegal)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hspan : SkewGluing.span A = SkewGluing.span B) (hM : 2 ≤ SkewGluing.span A)
    (hx : Xw A 1 = Xw B 1) (hy : Yw A 1 = Yw B 1)
    {x : ℤ × ℤ} (hx₀ : 0 ≤ content x) (hx₁ : content x < 2 * η.period) :
    x ∈ normalize (η.compose A) ↔ x ∈ normalize (η.compose B) := by
  have hMB : 2 ≤ SkewGluing.span B := hspan ▸ hM
  have hnA := isConnectedSkew_normalize hA
  have hnB := isConnectedSkew_normalize hB
  have hswA := sw_normalize_eq hA
  have hswB := sw_normalize_eq hB
  have hnormA : normalize (η.compose (normalize A)) = normalize (η.compose A) := by
    change normalize (η.compose (SkewGluing.translate (-(sw A)) A)) = _
    rw [compose_translate_outer _ hA.2.1, normalize_translate (hη.isConnectedSkew_compose hA).2.1]
  have hnormB : normalize (η.compose (normalize B)) = normalize (η.compose B) := by
    change normalize (η.compose (SkewGluing.translate (-(sw B)) B)) = _
    rw [compose_translate_outer _ hB.2.1, normalize_translate (hη.isConnectedSkew_compose hB).2.1]
  have hzero (D : Diagram) (hD : IsConnectedSkew D) (hsw : sw D = 0) :
      sw (η.compose D) = sw η.E := by
    rw [MarkedInner.sw_compose hη hD, hsw]
    have hm := minContent_eq_zero_of_sw hD hsw
    have hlo : diagLo D 0 = 0 := by
      have e := congrArg Prod.fst hsw
      change diagLo D (minContent D) = 0 at e
      rwa [hm] at e
    have hhi := (D_ends hD).1
    rw [hm, hlo] at hhi
    have ho : η.origin D (0 : ℤ × ℤ) = 0 := by
      cases hc : η.case <;> simp [origin, hc, content, hlo, ← hhi]
    rw [ho, add_zero]
  rw [← hnormA, ← hnormB, mem_normalize, mem_normalize, hzero _ hnA hswA, hzero _ hnB hswB]
  obtain ⟨hX, hY⟩ := normalized_outer_first_bits hA hM
  obtain ⟨hX', hY'⟩ := normalized_outer_first_bits hB hMB
  apply normalized_compose_prefix_mem hη hnA hnB hswA hswB
    (by simpa only [span_normalize] using hspan) (by simpa only [span_normalize] using hM)
    (hX.trans (hx.trans hX'.symm)) (hY.trans (hy.trans hY'.symm))
  · rwa [content_add, content_sw hη.1.1.2.1, add_sub_cancel_right]
  · rwa [content_add, content_sw hη.1.1.2.1, add_sub_cancel_right]

/-- Matching final outer steps gives the complete terminal two period windows,
absolutely placed by equality of the two connected whole Schur functions. -/
theorem normalized_composite_last {η : MarkedInner} (hη : η.IsLegal)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hspan : SkewGluing.span A = SkewGluing.span B) (hM : 2 ≤ SkewGluing.span A)
    (hwhole : cellSchur (η.compose A) = cellSchur (η.compose B))
    (hx : Xw A ((SkewGluing.span A : ℤ) - 1) = Xw B ((SkewGluing.span B : ℤ) - 1))
    (hy : Yw A ((SkewGluing.span A : ℤ) - 1) = Yw B ((SkewGluing.span B : ℤ) - 1))
    {x : ℤ × ℤ} (hx₀ : (SkewGluing.span (η.compose A) : ℤ) - 2 * η.period ≤ content x)
    (hx₁ : content x ≤ (SkewGluing.span (η.compose A) : ℤ) - 1) :
    x ∈ normalize (η.compose A) ↔ x ∈ normalize (η.compose B) := by
  let E := η.compose A
  let Y := η.compose B
  have hE := hη.isConnectedSkew_compose hA
  have hY := hη.isConnectedSkew_compose hB
  have hne := coequal_normalized_ne hE hY hwhole
  let y := ne (normalize E) - x
  have hc : content y = (SkewGluing.span E : ℤ) - 1 - content x := by
    rw [show content y = content (ne (normalize E)) - content x from
      MarkedInner.content_sub _ _, content_ne (isConnectedSkew_normalize hE).2.1,
      maxContent_normalize hE]
  have eh {D : Diagram} (hD : IsConnectedSkew D) :
      normalize (SkewGluing.rotate D) = normalize (SkewGluing.rotate (normalize D)) := by
    change normalize (SkewGluing.rotate D) =
      normalize (SkewGluing.rotate (SkewGluing.translate (-(sw D)) D))
    rw [rotate_translate_eq, normalize_translate (isConnectedSkew_rotate hD).2.1]
  have eA : y ∈ normalize (SkewGluing.rotate E) ↔ x ∈ normalize E := by
    rw [eh hE, mem_normalize, sw_rotate (isConnectedSkew_normalize hE), mem_rotate]
    have hv : -(y + -ne (normalize E)) = x := by dsimp [y]; abel
    rw [hv]
  have eB : y ∈ normalize (SkewGluing.rotate Y) ↔ x ∈ normalize Y := by
    rw [eh hY, mem_normalize, sw_rotate (isConnectedSkew_normalize hY), mem_rotate, ← hne]
    have hv : -(y + -ne (normalize E)) = x := by dsimp [y]; abel
    rw [hv]
  have hMB : 2 ≤ SkewGluing.span B := hspan ▸ hM
  have rA := reflected_head_bits hA hM
  have rB := reflected_head_bits hB hMB
  have h := normalized_composite_first (isLegal_rotate hη)
    (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB)
    (by simpa only [span_rotate] using hspan) (by simpa only [span_rotate] using hM)
    (rA.1.trans (hy.trans rB.1.symm)) (rA.2.trans (hx.trans rB.2.symm))
    (x := y) (by rw [hc]; exact sub_nonneg.mpr hx₁)
    (by rw [period_rotate, hc]; change (SkewGluing.span (η.compose A) : ℤ) - 1 - content x < _
        ; omega)
  rw [MarkedInner.rotate_compose hA.2.1 η, MarkedInner.rotate_compose hB.2.1 η] at h
  exact eA.symm.trans (h.trans eB)

/-- The full original mark on one composite transfers to the actual coequal
composite in the same lower frame when the two source endpoint bits balance.
The resulting mark on `Y` has the exact carried overlap, displacement, attachment
case, and all legality conditions. The hatted mark agrees in the common frame
where both whole diagrams have southwest cell zero (`a26admit:balanced-transfer`). -/
theorem balanced_mark_transfer {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {A B Y : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hM : 2 ≤ SkewGluing.span A) (hAB : cellSchur A = cellSchur B)
    (hwhole : cellSchur ω.E = cellSchur Y)
    (hE : ∃ u, ω.E = SkewGluing.translate u (η.compose A))
    (hY : ∃ u, Y = SkewGluing.translate u (η.compose B))
    (hw₀ : 1 ≤ ω.width) (hw₁ : ω.widthZ < 2 * η.period)
    (hl : Xw A 1 = Yw A 1)
    (hr : Xw A ((SkewGluing.span A : ℤ) - 1) = Yw A ((SkewGluing.span A : ℤ) - 1))
    (hbal : Xw A 1 = Xw A ((SkewGluing.span A : ℤ) - 1)) :
    let α := ω.translate (-(sw ω.E))
    let β : MarkedInner := ⟨normalize Y, α.W, ω.v, ω.case⟩
    let γ := β.translate (sw Y)
    γ.IsLegal ∧ γ.E = Y ∧ γ.period = ω.period ∧ γ.width = ω.width ∧
      γ.case = ω.case ∧ γ.v = ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  let α := ω.translate (-(sw ω.E))
  let β : MarkedInner := ⟨normalize Y, α.W, ω.v, ω.case⟩
  let γ := β.translate (sw Y)
  change γ.IsLegal ∧ γ.E = Y ∧ γ.period = ω.period ∧ γ.width = ω.width ∧
    γ.case = ω.case ∧ γ.v = ω.v ∧ β.hatMark β.W = α.hatMark α.W
  have hEc := hω.1.1
  have hAc := hη.isConnectedSkew_compose hA
  have hBc := hη.isConnectedSkew_compose hB
  obtain ⟨v, hv⟩ := hE
  obtain ⟨u, hu⟩ := hY
  have hYc : IsConnectedSkew Y := hu ▸ isConnectedSkew_translate u hBc
  have hSn : normalize ω.E = normalize (η.compose A) := by
    rw [hv, normalize_translate hAc.2.1]
  have hTn : normalize Y = normalize (η.compose B) := by
    rw [hu, normalize_translate hBc.2.1]
  have hABwhole : cellSchur (η.compose A) = cellSchur (η.compose B) := by
    rwa [hv, hu, cellSchur_translate, cellSchur_translate] at hwhole
  have hSA : SkewGluing.span ω.E = SkewGluing.span (η.compose A) := by rw [hv, span_translate]
  have hSY := span_eq_of_cellSchur_eq hAc hBc hABwhole
  have hspan := span_eq_of_cellSchur_eq hA hB hAB
  have hends := balanced_outer_head_return hA hB hM hAB hl hr hbal
  have hSep : 2 * ω.width < SkewGluing.span ω.E := by
    have hp : (SkewGluing.span ω.E : ℤ) = ω.period + ω.widthZ := hω.1.span_eq
    have hw : ω.widthZ < ω.period := hω.2.2.1.2
    change (ω.width : ℤ) < ω.period at hw
    change (SkewGluing.span ω.E : ℤ) = ω.period + (ω.width : ℤ) at hp
    exact_mod_cast (by omega : 2 * (ω.width : ℤ) < SkewGluing.span ω.E)
  have M : MarkWindows (normalize ω.E) (normalize Y) 0 (SkewGluing.span ω.E) ω.width := by
    refine ⟨isConnectedSkew_normalize hEc, isConnectedSkew_normalize hYc,
      sw_normalize_eq hEc, sw_normalize_eq hYc, span_normalize _,
      by rw [hTn, span_normalize, ← hSY, ← hSA], hw₀, hSep, ?_, ?_, by simp [content]⟩
    · intro x h₀ h₁
      rw [hSn, hTn]
      exact normalized_composite_first hη hA hB hspan hM hends.1.1 hends.1.2 h₀
        ((show content x ≤ ω.widthZ from h₁).trans_lt hw₁)
    · intro x h₀ h₁
      rw [hSn, hTn, SkewGluing.translate_zero]
      rw [hSA] at h₀ h₁
      exact (normalized_composite_last hη hA hB hspan hM hABwhole hends.2.1.1 hends.2.1.2
        (by have hw : (ω.width : ℤ) < 2 * η.period := hw₁; omega) h₁).symm
  have hα : α.IsLegal := isLegal_translate _ hω
  have hwα : SkewGluing.span α.W = ω.width := width_translate _ _
  have L : LocalMark (normalize ω.E) (SkewGluing.span ω.E) ω.width α.W ω.v := by
    apply localMark_of_legal M.conn M.sw_eq M.span_eq hwα hw₀
    exact hα
  have hβ : β.IsLegal := by
    simpa only [add_zero] using (mark_locality M L ω.case).mp hα
  have hhat : β.hatMark β.W = α.hatMark α.W := by
    have h := M.hatMark_eq L (cs := ω.case)
    rw [add_zero] at h
    change (MarkedInner.mk (SkewGluing.normalize Y) α.W ω.v ω.case).hatMark α.W =
      (MarkedInner.mk (SkewGluing.normalize ω.E) α.W ω.v ω.case).hatMark α.W
    exact h
  refine ⟨isLegal_translate _ hβ, ?_, rfl, ?_, rfl, rfl, hhat⟩
  · change SkewGluing.translate (sw Y) (normalize Y) = Y
    unfold SkewGluing.normalize
    rw [SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero]
  · exact (width_translate _ β).trans hwα

/-- Consume the actual nondividing fork in the two-period band. The sole balance
input is the equality of the two source row bits, the output of
`a26admit:unequal-exit` in the wider remainder case. -/
theorem NondividingInnerRefinement.balanced_mark_transfer {χ : Chart} {Y : Diagram}
    (C : NondividingInnerRefinement χ Y) (hχ : χ.IsProperLegal)
    (hSchur : cellSchur χ.ω.E = cellSchur Y)
    (hband₀ : C.source.period.toNat ≤ χ.ω.width)
    (hband₁ : χ.ω.width ≤ 2 * C.source.period.toNat - 2)
    (hbal : Xw C.source.D 1 = Xw C.source.D ((SkewGluing.span C.source.D : ℤ) - 1)) :
    ∃ Z : Diagram, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧
      let α := χ.ω.translate (-(sw χ.ω.E))
      let β : MarkedInner := ⟨normalize Z, α.W, χ.ω.v, χ.ω.case⟩
      let γ := β.translate (sw Z)
      γ.IsLegal ∧ γ.E = Z ∧ γ.period = χ.ω.period ∧ γ.width = χ.ω.width ∧
        γ.case = χ.ω.case ∧ γ.v = χ.ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  have hsrc := C.source_minimal.1
  have hM := two_le_span_of_two_le_card hsrc.1 hsrc.2.1
  have hq := C.period_ge_two
  have hw₀ : 1 ≤ χ.ω.width := by omega
  have hNat : χ.ω.width + 2 ≤ 2 * C.source.period.toNat := by omega
  have hInt : (χ.ω.width : ℤ) + 2 ≤ 2 * (C.source.period.toNat : ℤ) := by exact_mod_cast hNat
  rw [hsrc.period_toNat] at hInt
  have hw₁ : χ.ω.widthZ < 2 * C.source.ω.period := by
    change χ.ω.widthZ + 2 ≤ 2 * C.source.ω.period at hInt
    omega
  obtain ⟨b, c, _, _, hL, hL', hR, hR', _⟩ := C.two_period_end_bits hχ hband₀ hband₁
  have hE : ∃ u, χ.ω.E = SkewGluing.translate u (C.source.ω.compose C.source.D) :=
    C.source_minimal.2.1
  have hcon (Z : Diagram) (hZ : C.mate.IsChartOf Z) (hEq : cellSchur χ.ω.E = cellSchur Z) :=
    SkewRestorationBash.balanced_mark_transfer hχ.2.2.2 hsrc.2.2.2
      hsrc.1 C.mate_proper.1 hM C.outer_schur_eq hEq
      hE (by
        unfold Chart.IsChartOf Chart.parent at hZ
        rwa [C.same_mark] at hZ) hw₀ hw₁
      (hL.trans hL'.symm) (hR.trans hR'.symm) hbal
  rcases C.mate_chart with h | h
  · exact ⟨Y, Or.inl rfl, hcon Y h hSchur⟩
  · exact ⟨SkewGluing.rotate Y, Or.inr rfl, hcon _ h ((cellSchur_rotate Y) ▸ hSchur)⟩

/-- In the lower-remainder subband the physical singleton heights already
force both source bits to zero, so no further balance premise is needed. -/
theorem NondividingInnerRefinement.balanced_mark_transfer_of_remainder_lt
    {χ : Chart} {Y : Diagram} (C : NondividingInnerRefinement χ Y) (hχ : χ.IsProperLegal)
    (hSchur : cellSchur χ.ω.E = cellSchur Y)
    (hband₀ : C.source.period.toNat ≤ χ.ω.width)
    (hband₁ : χ.ω.width ≤ 2 * C.source.period.toNat - 2)
    (hd : χ.ω.widthZ - C.source.period < C.source.ω.widthZ) :
    ∃ Z : Diagram, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧
      let α := χ.ω.translate (-(sw χ.ω.E))
      let β : MarkedInner := ⟨normalize Z, α.W, χ.ω.v, χ.ω.case⟩
      let γ := β.translate (sw Z)
      γ.IsLegal ∧ γ.E = Z ∧ γ.period = χ.ω.period ∧ γ.width = χ.ω.width ∧
        γ.case = χ.ω.case ∧ γ.v = χ.ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  obtain ⟨b, c, _, _, hL, _, hR, _, hzero⟩ := C.two_period_end_bits hχ hband₀ hband₁
  obtain ⟨h₁, h₂⟩ := hzero hd
  apply C.balanced_mark_transfer hχ hSchur hband₀ hband₁
  rw [hL, hR, h₁, h₂]

end SkewRestorationBash

