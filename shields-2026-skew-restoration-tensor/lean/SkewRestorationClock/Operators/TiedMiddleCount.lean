/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedMiddleCount.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.TiedMiddleChart
import SkewRestorationClock.Operators.TiedCross
import SkewRestorationClock.Operators.TiedLists

/-!
# The middle private count on a ribbon chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "For each middle color of span `b` let `m` be its source middle count ...
Thus `Lem:threshold` excludes the excess."

`lem_tied_middle_counts`: for a proper legal chart with ribbon outer, an internal head `t` whose mate
heads span the leading window with the cuts after it, the first middle window `[d + 1, w - d)` of the
mate has, in each reading and for every prime, as many starts as the source (`mate_middle_counts_all`).
Its inputs, derived here, are the repetition of the middle window at the last head (equal head lists,
`middle_hrep`) and the single-block ends: no cut inside the leading and trailing windows of the source,
from the nonzero corners of the leading windows of the source (`source_cross_pos`), transferred to the
heads `0` and `M` by `cross_win_eq` (`start_ge_of_no_cut`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The middle private count.** -/
theorem lem_tied_middle_counts {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d w' : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hw' : χ.ω.width = 2 * d + 2 + w')
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hcutM : IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p + (d + 1)) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p + (d + 1)))
    (hwfull : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1)
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d (by omega) CH ∧
        Fin.last d ∈ winSel (t * p) d (by omega) IH ∧
        NoStart (winSel (t * p) d (by omega) CH) (winSel (t * p) d (by omega) IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d (by omega) CH' ∧
        Fin.last d ∈ winSel (t * p) d (by omega) IH' ∧
        NoStart (winSel (t * p) d (by omega) CH') (winSel (t * p) d (by omega) IH'))
    (eF : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ)) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (0 : Fin (Prof.span PF + 1)) ∉ CH ∧ Fin.last (Prof.span PF) ∉ IH ∧
      (IsCut (hm ▸ Prof.properPaddedInverse PH) (d + 1) ∧
        IsCut (hm ▸ Prof.properPaddedInverse PH) (d + 1 + (w' + 1)) ∧
        IsCut (hm ▸ Prof.properPaddedInverse PH) (d + 1 + span χ.D * p) ∧
        IsCut (hm ▸ Prof.properPaddedInverse PH) (d + 1 + span χ.D * p + (w' + 1))) ∧
      ∀ (eH : CH ≃ IH)
        (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
        (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤
          ((eH c : Fin (Prof.span PF + 1)) : ℕ)),
      ∀ s : Lambda, Prime s →
        ∃ n : ℕ, n = ((startsColor eF s).filter fun x => d + 1 ≤ x ∧ x < χ.ω.width - d).card ∧
          ((startsColor eH s).filter fun x => d + 1 ≤ x ∧ x < χ.ω.width - d).card = n ∧
          ((startsColor (turnPair eH) s).filter fun x => d + 1 ≤ x ∧ x < χ.ω.width - d).card = n := by
  have hdw : d + 1 ≤ χ.ω.width := by omega
  have hneutral := source_heads_eq_of_nospan hchart hF' hD PF PH v hFeq hS hm (by omega) hnosp
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, rfl⟩ := hF'
    exact isConnectedSkew_translate t (hchart.1.2.2.2.isConnectedSkew_compose hchart.1.1)
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts hFc hchart.1 hF' hchart.2 rfl hp hM hwp hspanF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hhF : ∀ k, k ≤ Prof.span PF → heightB PF.cells k = heightB F k := by
    intro k hk
    rw [hFeq, heightB_translate PF.isConnectedSkew_cells v (by
      unfold Prof.span at hk; rw [Prof.span_cells]; exact hk)]
  have h1 : ∀ j, j < span χ.D → heightB PF.cells (j * p + χ.ω.width) = 1 := by
    intro j hj
    obtain ⟨e1, -, -⟩ := hfacts j hj
    rw [hhF _ (by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ span χ.D by omega)
      nlinarith), ← e1]
    exact hD.2 j hj
  have h2 : ∀ j, j < span χ.D → heightB PF.cells ((j + 1) * p - 1) = 1 := by
    intro j hj
    obtain ⟨e1, e2, -⟩ := hfacts j hj
    rw [hhF _ (by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ span χ.D by omega)
      omega), ← e2, ← e1]
    exact hD.2 j hj
  have hB := PF.isConnectedSkew_cells
  have hcw := closedWord_wordX_wordY hB
  have hN' : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [Prof.span_cells]; exact hspanP
  have hbin : ∀ k, k ≤ span χ.D * p + χ.ω.width →
      (wordX PF.cells k = 0 ∨ wordX PF.cells k = 1) ∧ (wordY PF.cells k = 0 ∨ wordY PF.cells k = 1) :=
    fun k hk => hcw.binary_le (by rw [hN']; exact hk)
  have hpos : ∀ k, k < span χ.D * p + χ.ω.width →
      0 < wordHeight (wordX PF.cells) (wordY PF.cells) k :=
    fun k hk => hcw.height_pos k (by rw [hN']; exact hk)
  -- the heights at the head `t` from the cuts of the mate
  obtain ⟨htd1, htd2⟩ := source_heights_of_mate_cuts PF PH hS hm
    (q := t * p + (d + 1)) (by omega) (by
      have : t * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht.le
      omega) hcutM.1 hcutM.2
  rw [show t * p + (d + 1) - 1 = t * p + d by omega] at htd1
  rw [show Prof.span PF - (t * p + (d + 1)) =
    span χ.D * p + χ.ω.width - (t * p + d + 1) by rw [hspanP]; omega] at htd2
  obtain ⟨hlead, htrail⟩ := heights_head_one_of_internal (wordX PF.cells) (wordY PF.cells)
    (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) (t := t) (by omega) hdw ht1 ht hbin
    hneutral h2 htd1 htd2
  obtain ⟨cs, s, t', R₀, C₀, -, -, -, hmix, -, -, -, hh0, hhM, hhint⟩ :=
    chart_heads hchart hF' hD PF v hFeq
  obtain ⟨hI, hT, hI2, hT2, hL0, hLM⟩ := tied_ends_full (wordX PF.cells) (wordY PF.cells)
    (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) cs s t' R₀ C₀ hmix (by omega) hdw
    (by omega) hM hbin hpos h2 hh0 hhM (hhint 1 le_rfl (by omega)) hlead htrail
  -- the heights at both ends of the middle of every head
  have hall : ∀ i ≤ span χ.D, heightB PF.cells (i * p + d) = 1 ∧
      heightB PF.cells (i * p + (χ.ω.width - d - 1)) = 1 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨by rw [zero_mul, zero_add]; exact hI, by rw [zero_mul, zero_add]; exact hI2⟩
    · by_cases hiM : i = span χ.D
      · subst hiM
        refine ⟨hT2, ?_⟩
        have := hT
        rwa [show span χ.D * p + χ.ω.width - (d + 1) = span χ.D * p + (χ.ω.width - d - 1) by
          omega] at this
      · have hiM' : i < span χ.D := by omega
        obtain ⟨a1, -⟩ := tied_heights_internal (wordX PF.cells) (wordY PF.cells)
          (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) (t := i) (by omega) hdw hi0 hiM'
          hbin hneutral h2 hlead htrail
        obtain ⟨-, a2⟩ := tied_heights_internal (wordX PF.cells) (wordY PF.cells)
          (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) (t := span χ.D - i) (by omega) hdw
          (by omega) (by omega) hbin hneutral h2 hlead htrail
        refine ⟨a1, ?_⟩
        have e : span χ.D * p + χ.ω.width - ((span χ.D - i) * p + d + 1) =
            i * p + (χ.ω.width - d - 1) := by
          have : (span χ.D - i) * p + i * p = span χ.D * p := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        rwa [e] at a2
  obtain ⟨cp, cm⟩ := chainCuts_of_heights PF (M := span χ.D) (p := p) (w := χ.ω.width) (d := d)
    (by omega) hspanP (by omega) (by omega) hall (by simpa using h2 0 (by omega))
    (h1 (span χ.D - 1) (by omega))
  have e : χ.ω.width - 2 * d - 1 = w' + 1 := by omega
  rw [e] at cp cm
  -- the boards of the two profiles
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hposs : 0 < SkewGluing.span PF.cells := by
    have h := span_eq_of_isConnectedSkew hB
    have h2 := minContent_le (maxContent_mem hB.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hposs⟩ with hLdef
  obtain ⟨CF, IF, hF, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PF) rfl
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PF) hm
  have hχ : coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff (Prof.span PF) (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) := by
    rw [hχF, hχH, hS]
  -- the stationarity of the source middle blocks across the heads
  obtain ⟨hCFe, hIFe⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  have hlist : ∀ i ≤ span χ.D, ∀ r, d + 1 ≤ r → r ≤ χ.ω.width - d - 1 →
      ((r ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width i).1 ↔
          r ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 0).1) ∧
        (r ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width i).2 ↔
          r ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 0).2)) := by
    intro i hi r hr1 hr2
    obtain ⟨a0, a1⟩ := hL0 r hr1
    obtain ⟨b0, b1⟩ := hLM r hr2
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨Iff.rfl, Iff.rfl⟩
    · by_cases hiM : i = span χ.D
      · subst hiM; exact ⟨b0.trans a0.symm, b1.trans a1.symm⟩
      · rw [hneutral i hi0 (by omega)]; exact ⟨a0.symm, a1.symm⟩
  have hspanw : Prof.span PF = span χ.D * p + χ.ω.width := hspanP
  have hplusSel : ∀ i ≤ span χ.D, ∀ (hw1 : d + 1 + i * p + (w' + 1) ≤ Prof.span PF + 1)
      (hw0 : d + 1 + (w' + 1) ≤ Prof.span PF + 1),
      winSel (d + 1 + i * p) w' hw1 CF = winSel (d + 1) w' hw0 CF ∧
        winSel (d + 1 + i * p) w' hw1 IF = winSel (d + 1) w' hw0 IF := by
    intro i hi hw1 hw0
    have hip : i * p ≤ span χ.D * p := Nat.mul_le_mul_right p hi
    rw [hCFe, hIFe]
    constructor
    · ext x
      rw [mem_winSel_cols PF hw1 x, mem_winSel_cols PF hw0 x]
      have hr := (hlist i hi (d + 1 + x) (by omega) (by omega)).2
      simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add] at hr
      have e1 : d + 1 + i * p + (x : ℕ) = i * p + (d + 1 + x) := by ring
      rw [e1]
      constructor
      · rintro ⟨h1, -⟩; exact ⟨(hr.mp ⟨by omega, h1⟩).2, by omega⟩
      · rintro ⟨h1, -⟩; exact ⟨(hr.mpr ⟨by omega, h1⟩).2, by omega⟩
    · ext x
      rw [mem_winSel_rows PF hw1 x, mem_winSel_rows PF hw0 x]
      have hr := (hlist i hi (d + 1 + x) (by omega) (by omega)).1
      simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add] at hr
      have e1 : d + 1 + i * p + (x : ℕ) = i * p + (d + 1 + x) := by ring
      rw [e1]
      constructor
      · rintro ⟨h1, -⟩; exact ⟨(hr.mp ⟨by omega, h1⟩).2, by omega⟩
      · rintro ⟨h1, -⟩; exact ⟨(hr.mpr ⟨by omega, h1⟩).2, by omega⟩
  have hcutsAll := middle_isCuts_of_heights PF (M := span χ.D) (p := p) (w := χ.ω.width) (d := d)
    hspanP (by omega) hall
  have e : χ.ω.width - 2 * d - 1 = w' + 1 := by omega
  have hcutsAll' : ∀ i ≤ span χ.D, (IsCut (Prof.properPaddedInverse PF) (d + 1 + i * p) ∧
      IsCut (Prof.properPaddedInverse PF) (d + 1 + i * p + (w' + 1))) ∧
      (IsCut (antiT (Prof.properPaddedInverse PF)) (d + 1 + i * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (d + 1 + i * p + (w' + 1))) := by
    intro i hi; have := hcutsAll i hi; rwa [e] at this
  have hc0 := hcutsAll' 0 (Nat.zero_le _)
  simp only [zero_mul, add_zero] at hc0
  subst hCFe hIFe
  obtain ⟨hF2, h0F2, hlF2⟩ := board_antiT hF h0F hlF
  obtain ⟨hH2, h0H2, hlH2⟩ := board_antiT hH h0H hlH
  have heFT := turnPair_mono eF he
  have hwFT := turnPair_weak eF hweak
  have hM1 : 1 ≤ span χ.D := by omega
  have hmM : Prof.span PF = span χ.D * p + (d + 1 + w' + 1 + d) := by omega
  have hcM := hcutsAll' (span χ.D) le_rfl
  have hcMH := isCut_transfer hF hH h0F h0H hlF hlH hχ hcM.1.1 hcM.2.1
  have hcMH2 := isCut_transfer hF hH h0F h0H hlF hlH hχ hcM.1.2 hcM.2.2
  refine ⟨CH, IH, hH, h0H, hlH, ⟨(isCut_transfer hF hH h0F h0H hlF hlH hχ hc0.1.1 hc0.2.1).1,
    (isCut_transfer hF hH h0F h0H hlF hlH hχ hc0.1.2 hc0.2.2).1, hcMH.1, hcMH2.1⟩,
    fun eH heH hwH => ?_⟩
  -- cuts of the four boards at the ends of the middle window
  obtain ⟨cH1, cH1'⟩ := isCut_transfer hF hH h0F h0H hlF hlH hχ hc0.1.1 hc0.2.1
  obtain ⟨cHP, cHP'⟩ := isCut_transfer hF hH h0F h0H hlF hlH hχ hc0.1.2 hc0.2.2
  have hcM := hcutsAll' (span χ.D) le_rfl
  have hMp : p ≤ span χ.D * p := Nat.le_mul_of_pos_left p (by omega)
  have cFJ : IsCut (Prof.properPaddedInverse PF) (span χ.D * p + (d + 1)) := by
    have := hcM.1.1; rwa [add_comm (d + 1)] at this
  have cFJ2 : IsCut (Prof.properPaddedInverse PF) (span χ.D * p + (d + 1) + (w' + 1)) := by
    have := hcM.1.2
    rwa [show d + 1 + span χ.D * p + (w' + 1) = span χ.D * p + (d + 1) + (w' + 1) by ring] at this
  -- the repetition of the middle window at the last head
  have hwa : d + 1 + (w' + 1) ≤ Prof.span PF + 1 := by omega
  have hwb : span χ.D * p + (d + 1) + (w' + 1) ≤ Prof.span PF + 1 := by omega
  have hC : winSel (d + 1) w' hwa (Finset.univ.image (Prof.properCol PF)) =
      winSel (span χ.D * p + (d + 1)) w' hwb (Finset.univ.image (Prof.properCol PF)) := by
    have := (hplusSel (span χ.D) le_rfl (by omega) hwa).1
    rw [winSel_congr_pos (by ring : span χ.D * p + (d + 1) = d + 1 + span χ.D * p) hwb
      (by omega)]
    exact this.symm
  have hIrow : winSel (d + 1) w' hwa (Finset.univ.image (Prof.properRow PF)) =
      winSel (span χ.D * p + (d + 1)) w' hwb (Finset.univ.image (Prof.properRow PF)) := by
    have := (hplusSel (span χ.D) le_rfl (by omega) hwa).2
    rw [winSel_congr_pos (by ring : span χ.D * p + (d + 1) = d + 1 + span χ.D * p) hwb
      (by omega)]
    exact this.symm
  have hrep := middle_hrep hF eF he hweak hwa hwb hc0.1.1 hc0.1.2 cFJ cFJ2 hC hIrow
  -- the single-block ends of the source
  have htdA : heightB PF.cells (t * p + d) = 1 ∧
      heightB PF.cells (Prof.span PF - (t * p + d + 1)) = 1 := ⟨htd1, by rw [hspanP]; exact htd2⟩
  have hT0 : heightB PF.cells (Prof.span PF - (d + 1)) = 1 := by rw [hspanP]; exact hT
  obtain ⟨hcW, hcW0⟩ := tied_leading_cuts PF PH hS hm (M := span χ.D) (p := p) (w := χ.ω.width)
    (d := d) (t := t) (by omega) hspanP hdw ht h1 h2 htdA ⟨hI, hT0⟩
  obtain ⟨hcP, hcT⟩ := source_cross_pos p PF PH hS t hm hcW hcW0 hd0 (by omega) hspanp hspanm eF
    he hweak
  have cz : ∀ {q : ℕ}, IsCut (Prof.properPaddedInverse PF) q → cross eF q = 0 := fun h =>
    cross_zero_of (balanced_of_isCut he hweak hF h)
  have czT : ∀ {q : ℕ}, IsCut (antiT (Prof.properPaddedInverse PF)) q → cross (turnPair eF) q = 0 :=
    fun h => cross_zero_of (balanced_of_isCut heFT hwFT hF2 h)
  obtain ⟨-, ⟨-, c0F2, -, c0F4⟩, -⟩ := chart_head_cuts hchart hF' hD PF PH v hFeq hS (i := 0)
    (by omega)
  obtain ⟨-, ⟨ctF1, -, -, -⟩, -⟩ := chart_head_cuts hchart hF' hD PF PH v hFeq hS (i := t) ht
  have hw1 : cross eF (χ.ω.width + 1) = 0 := cz (by simpa using c0F2)
  have hw1T : cross (turnPair eF) (χ.ω.width + 1) = 0 := czT (by simpa using c0F4)
  have hmt : ∀ j, j ≤ span χ.D → (span χ.D - j) * p + j * p = span χ.D * p := fun j hj => by
    rw [← Nat.add_mul]; congr 1; omega
  have hJ0 : cross eF (span χ.D * p) = 0 := by
    have := cross_turn eF (χ.ω.width + 1)
    rw [hw1T, show Prof.span PF + 1 - (χ.ω.width + 1) = span χ.D * p by omega] at this
    exact this.symm
  have hZt : cross eF (t * p) = 0 := cz ctF1
  have hwM : span χ.D * p + 0 + (d + 1) ≤ Prof.span PF + 1 := by omega
  have hwt : t * p + 0 + (d + 1) ≤ Prof.span PF + 1 := by
    have := Nat.mul_le_mul_right p ht.le; omega
  -- no cut inside the leading window of the last head
  have hT1 : ∀ j, 0 < j → j ≤ d → 0 < cross eF (span χ.D * p + j) := by
    intro j hj0 hj
    have hltM : span χ.D * p + 0 + d < Prof.span PF := by omega
    have hltt : t * p + 0 + d < Prof.span PF := by
      have := Nat.mul_le_mul_right p ht.le; omega
    have hwl := winSel_eq_of_headLists PF (p := p) (w := χ.ω.width) (j := span χ.D) (j' := t)
      (r₀ := 0) (len := d) hwM hwt (by omega) (by have := Nat.mul_pos (by omega : 0 < t) (by omega : 0 < p); omega)
      hltM hltt (by omega) (fun q _ hq => by
        rw [hneutral t ht1 ht]; exact hLM q (by omega))
    have := cross_win_eq eF hweak (a := span χ.D * p + 0) (a' := t * p + 0) (w := d) hwM hwt
      (by simpa using hJ0) (by simpa using hZt) hwl.1 hwl.2 (k := j) (by omega)
    simp only [add_zero] at this
    rw [this]
    exact (hcP (t * p + j) (by omega) (by omega))
  -- no cut inside the trailing window of the first head
  have hT2 : ∀ k, 0 < k → k ≤ d → 0 < cross eF (χ.ω.width - d + k) := by
    intro k hk0 hk
    have hMt : span χ.D - t < span χ.D := by omega
    have hMt1 : 1 ≤ span χ.D - t := by omega
    have hmt' := hmt t ht.le
    have htp : 0 < t * p := Nat.mul_pos (by omega) (by omega)
    have hltT : (span χ.D - t) * p + (χ.ω.width - d) + d < Prof.span PF := by omega
    have hlt0 : 0 * p + (χ.ω.width - d) + d < Prof.span PF := by omega
    have hw0' : 0 * p + (χ.ω.width - d) + (d + 1) ≤ Prof.span PF + 1 := by omega
    have hwT' : (span χ.D - t) * p + (χ.ω.width - d) + (d + 1) ≤ Prof.span PF + 1 := by omega
    have hwl := winSel_eq_of_headLists PF (p := p) (w := χ.ω.width) (j := 0) (j' := span χ.D - t)
      (r₀ := χ.ω.width - d) (len := d) hw0' hwT' (by omega) (by omega) hlt0 hltT (by omega)
      (fun q hq1 _ => by rw [hneutral (span χ.D - t) hMt1 hMt]; exact hL0 q (by omega))
    have ca : cross eF (0 * p + (χ.ω.width - d)) = 0 := cz (by
      have := hc0.1.2
      rwa [show d + 1 + (w' + 1) = 0 * p + (χ.ω.width - d) by omega] at this)
    have cb : cross eF ((span χ.D - t) * p + (χ.ω.width - d)) = 0 := cz (by
      have := (hcutsAll' (span χ.D - t) hMt.le).1.2
      rwa [show d + 1 + (span χ.D - t) * p + (w' + 1) =
        (span χ.D - t) * p + (χ.ω.width - d) by omega] at this)
    have e1 := cross_win_eq eF hweak (a := 0 * p + (χ.ω.width - d))
      (a' := (span χ.D - t) * p + (χ.ω.width - d)) (w := d) hw0' hwT' ca cb hwl.1 hwl.2 (k := k)
      (by omega)
    have e2 : 0 * p + (χ.ω.width - d) + k = χ.ω.width - d + k := by omega
    rw [e2] at e1
    rw [e1]
    set X := (span χ.D - t) * p + (χ.ω.width - d) + k with hX
    have e3 := cross_turn eF (Prof.span PF + 1 - X)
    rw [show Prof.span PF + 1 - (Prof.span PF + 1 - X) = X by omega] at e3
    rw [← e3]
    exact hcT (Prof.span PF + 1 - X) (by omega) (by omega)
  have e4 : d + 1 + (w' + 1) = d + 1 + w' + 1 := by omega
  have e5 : χ.ω.width = d + 1 + w' + 1 + d := by omega
  have hBX : ∀ (s : Lambda) (σ : ℕ), Prime s → ColorSpan s σ → ∀ u ∈ startsColor eF s,
      d + 1 + w' + 1 ≤ u → d + 1 + w' + 1 + d - σ ≤ u := by
    intro s σ hs hCS
    refine start_ge_of_no_cut he hweak hs hCS (B := d + 1 + w' + 1) (w := d + 1 + w' + 1 + d) ?_ ?_
    · have := hw1; rwa [show χ.ω.width + 1 = d + 1 + w' + 1 + d + 1 by omega] at this
    · intro q hq1 hq2
      have := hT2 (q - (χ.ω.width - d)) (by omega) (by omega)
      rwa [show χ.ω.width - d + (q - (χ.ω.width - d)) = q by omega] at this
  have hBY : ∀ (s : Lambda) (σ : ℕ), Prime s → ColorSpan s σ → ∀ u ∈ startsColor (turnPair eF) s,
      d + 1 + w' + 1 ≤ u → d + 1 + w' + 1 + d - σ ≤ u := by
    intro s σ hs hCS
    refine start_ge_of_no_cut heFT hwFT hs hCS (B := d + 1 + w' + 1) (w := d + 1 + w' + 1 + d) ?_ ?_
    · have := hw1T; rwa [show χ.ω.width + 1 = d + 1 + w' + 1 + d + 1 by omega] at this
    · intro q hq1 hq2
      rw [cross_turn]
      have := hT1 (Prof.span PF + 1 - q - span χ.D * p) (by omega) (by omega)
      rwa [show span χ.D * p + (Prof.span PF + 1 - q - span χ.D * p) = Prof.span PF + 1 - q by
        omega] at this
  have hrep' : ∀ s : Lambda, ∀ y, y < w' + 1 →
      (d + 1 + y ∈ startsColor eF s ↔ span χ.D * p + (d + 1) + y ∈ startsColor eF s) :=
    fun s y hy => hrep s y hy
  have e6 : χ.ω.width - d = d + 1 + w' + 1 := by omega
  rw [e6]
  intro s hs0
  exact mate_middle_counts_all hF hH h0F h0H hlF hlH hχ eF eH he hweak heH hwH (d := d) (L := w')
    (J := span χ.D * p) hmM hc0.1.1 (by have := hc0.1.2; rwa [e4] at this) hc0.2.1
    (by have := hc0.2.2; rwa [e4] at this) cH1 (by rwa [e4] at cHP) cH1'
    (by rwa [e4] at cHP') cFJ hrep' hBX hBY s hs0

end SkewRestorationClock.Operators
