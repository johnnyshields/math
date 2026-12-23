/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairResidue.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairFreeOne
import SkewRestorationClock.Compensation.Comp2NativePairResidue
import SkewRestorationClock.Grid.CapIdentChart
import SkewRestorationClock.Grid.NativeBoards
import SkewRestorationClock.Domino.CutHeight
import SkewRestorationClock.Windows.BordersWinClosing
import SkewRestorationClock.Operators.Tied2RotData
import SkewRestorationClock.Operators.HeadsCornerStat
import SkewRestorationClock.Operators.HeadsPairChart

/-!
# `lem:native-pair` on a chart source from the windows of the mark

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`) and the preceding clause of «Compensated inputs and the last column».

* `capInit_feasible`: the initial cap `headLists … 0` of a connected diagram whose height is one
  at `w` has one more column than rows, and every prefix has at least one more column (the two
  inputs of `exists_neutral_padded_images`).
* `native_pair_chart_free`: `Cell.headDev = 0` at a doubly free head with a spanning plain member
  of the proper board of a Schur mate of a chart source.  The inputs beyond the paper's hypotheses
  are the windows of the mark of the chart against the mate (`lem:windows`, the hypothesis
  `WindowsAgree p χ.ω.E PH.cells` as in `lem_free_action_a1_rot`) and the product condition `hprod`
  for two spanning readings.  The cap table, its base, the two neutral padded inverses and the
  windows of source against mate are constructed.
* `native_pair_chart_free_one`: the same with `hprod` replaced by the zero corner of the turned
  head.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows SkewRestorationClock.Grid

section Cap

/-- The prefix count of the row list of an initial cap. -/
theorem prefixCount_headLists_fst (X Y : ℕ → ℤ) (p w x : ℕ) :
    prefixCount (headLists X Y p w 0).1 x =
      ((Finset.range (min x w + 1)).filter fun r => X r = 1).card := by
  unfold prefixCount headLists
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, zero_mul, zero_add]
  omega

/-- The prefix count of the column list of an initial cap. -/
theorem prefixCount_headLists_snd (X Y : ℕ → ℤ) (p w x : ℕ) :
    prefixCount (headLists X Y p w 0).2 x =
      ((Finset.range (min x w + 1)).filter fun r => Y r = 1).card := by
  unfold prefixCount headLists
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, zero_mul, zero_add]
  omega

/-- The height of a closed word is the number of columns minus the number of rows. -/
theorem wordHeight_eq_card {N : ℕ} {X Y : ℕ → ℤ} (h : ClosedWord N X Y) {k : ℕ} (hk : k ≤ N) :
    wordHeight X Y k = (((Finset.range (k + 1)).filter fun r => Y r = 1).card : ℤ) -
      (((Finset.range (k + 1)).filter fun r => X r = 1).card : ℤ) := by
  unfold wordHeight
  rw [Finset.sum_sub_distrib]
  have hY : ∀ r ∈ Finset.range (k + 1), Y r = if Y r = 1 then 1 else 0 := by
    intro r hr
    have := (h.binary_le (by simp at hr; omega) (k := r)).2
    rcases this with h0 | h0 <;> simp [h0]
  have hX : ∀ r ∈ Finset.range (k + 1), X r = if X r = 1 then 1 else 0 := by
    intro r hr
    have := (h.binary_le (by simp at hr; omega) (k := r)).1
    rcases this with h0 | h0 <;> simp [h0]
  rw [Finset.sum_congr rfl hY, Finset.sum_congr rfl hX, Finset.sum_boole, Finset.sum_boole]

/-- **The initial cap of a diagram with height one at `w` is feasible**: one more column than rows,
and every prefix has at least one more column. -/
theorem capInit_feasible {B : Diagram} (hB : IsConnectedSkew B) (p : ℕ) {w : ℕ}
    (hw : w < span B) (hh : heightB B w = 1) :
    (headLists (wordX B) (wordY B) p w 0).2.card =
        (headLists (wordX B) (wordY B) p w 0).1.card + 1 ∧
      ∀ x, prefixCount (headLists (wordX B) (wordY B) p w 0).1 x + 1 ≤
        prefixCount (headLists (wordX B) (wordY B) p w 0).2 x := by
  have hcl := closedWord_wordX_wordY hB
  have hcount : ∀ k ≤ w, (((Finset.range (k + 1)).filter fun r => wordY B r = 1).card : ℤ) -
      (((Finset.range (k + 1)).filter fun r => wordX B r = 1).card : ℤ) = heightB B k := by
    intro k hk
    exact (wordHeight_eq_card hcl (by omega)).symm
  have c1 : (headLists (wordX B) (wordY B) p w 0).1.card =
      ((Finset.range (w + 1)).filter fun r => wordX B r = 1).card := by
    unfold headLists; simp only [zero_mul, zero_add]
  have c2 : (headLists (wordX B) (wordY B) p w 0).2.card =
      ((Finset.range (w + 1)).filter fun r => wordY B r = 1).card := by
    unfold headLists; simp only [zero_mul, zero_add]
  have hw1 := hcount w le_rfl
  refine ⟨?_, fun x => ?_⟩
  · rw [c1, c2]
    have : (((Finset.range (w + 1)).filter fun r => wordY B r = 1).card : ℤ) =
        ((Finset.range (w + 1)).filter fun r => wordX B r = 1).card + 1 := by
      rw [hh] at hw1; linarith
    exact_mod_cast this
  · rw [prefixCount_headLists_fst, prefixCount_headLists_snd]
    have hm : min x w ≤ w := min_le_right _ _
    have hpos : 1 ≤ heightB B (min x w) := by
      rcases Nat.lt_or_ge x w with hxw | hxw
      · rw [min_eq_left hxw.le]
        have := hcl.height_pos x (by omega)
        unfold heightB; omega
      · rw [min_eq_right hxw, hh]
    have := hcount (min x w) hm
    omega

end Cap

section Chart

/-- **The cap table data of a Schur mate of a chart source from the windows of the mark.**  The
base of the cap table, the identification of the end heads of the mate with its two ends, the two
neutral padded inverses, and the windows of the source against the mate. -/
theorem chart_neutral_data {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1)) (hS : PF.schur = PH.schur)
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) (hwinE : WindowsAgree p χ.ω.E PH.cells)
    {t w : ℕ} (hwid : χ.ω.width = w) (ht1 : 1 ≤ t) (htM : t < span χ.D) :
    WindowsAgree p PF.cells PH.cells ∧
    ∃ (cs : SkewGluing.AttachCase) (s t' : ℕ) (R Cb : Finset ℕ), IsBase cs s t' R Cb ∧
      headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t' R Cb 0 1 ∧
      headLists (wordX PH.cells) (wordY PH.cells) p w (span χ.D) = slotHead cs s t' R Cb 1 0 ∧
      (∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
        (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
          (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb 0 0) ∧
      (∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
        (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
          (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb 1 1) := by
  classical
  obtain ⟨hspanF, hspE, hM, hp, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hω : χ.ω.IsLegal := hχ.1.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := hχ.2
  have hN : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [← SkewGluing.span_translate v, ← hFeq, hspanF]
  have hsp : Prof.span PF = span χ.D * p + χ.ω.width :=
    (Prof.span_cells (P := PF)).symm.trans hN
  have hm : Prof.span PH = Prof.span PF := by
    have := span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
    exact this.symm
  have hsH : SkewGluing.span PH.cells = span χ.D * p + w := by
    have e : Prof.span PH = span χ.D * p + w := by rw [hm, hsp, hwid]
    exact (Prof.span_cells (P := PH)).trans e
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF v hFeq
  -- the windows of the source against the mate
  obtain ⟨t0, ht0⟩ := id hF
  have hPF : PF.cells = translate (-v + t0) (χ.ω.compose χ.D) := by
    rw [eq_translate_symm hFeq, ht0, translate_translate_eq]
    rfl
  have hwinF : WindowsAgree p PF.cells χ.ω.E :=
    windowsAgree_composite_inner hω hχ.1.1 hωp hPF
  refine ⟨hwinF.trans hwinE, ?_⟩
  -- the cap table of the mate
  have hspE' : span χ.ω.E = p + w := by rw [hspE, hwid]
  obtain ⟨cs, s, t', R, Cb, hbase, hI, hT, hs, ht', hR, hC⟩ :=
    capIdentification_of_mark_bdd hω hωp hspE' hp PH.isConnectedSkew_cells hsH
      (by omega) hwinE
  -- the end cut and the feasibility of the initial cap
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  have hN' : SkewGluing.span PF.cells = (M' + 1) * p + χ.ω.width := by rw [hN, hM']
  obtain ⟨⟨c0H, -⟩, -⟩ := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PH) hS hχ.1 hch
    hχ.2 rfl hp (by omega) hwp hN'
  have hspH : w + 1 ≤ Prof.span PH := by
    have : t * p + p ≤ span χ.D * p := by
      have := Nat.mul_le_mul_right p (show t + 1 ≤ span χ.D by omega)
      rw [Nat.succ_mul] at this
      exact this
    have h1 : Prof.span PH = span χ.D * p + w := by rw [hm, hsp, hwid]
    have : 1 * p ≤ t * p := Nat.mul_le_mul_right p ht1
    omega
  have hh : heightB PH.cells w = 1 := by
    have := (Domino.isCut_iff_heightB PH (by omega) hspH).mp (by rw [hwid] at c0H; exact c0H)
    simpa using this
  obtain ⟨hcI, hfI⟩ := capInit_feasible PH.isConnectedSkew_cells p
    (by rw [hsH]; nlinarith) hh
  rw [hI] at hcI hfI
  obtain ⟨hZ0, hZ1⟩ := exists_neutral_padded_images (w := w) hbase hR hC hs ht' hcI hfI
  exact ⟨cs, s, t', R, Cb, hbase, hI, hT, hZ0, hZ1⟩

/-- **`lem:native-pair` at a doubly free head with a spanning plain member of a Schur mate of a chart
source, from the windows of the mark.**  `F` is a chart source (profile `PF`, pitch `p`, width `w`,
outer `D`), `PH` the profile of a Schur mate.  Inputs: the windows of the mark of the chart against
the mate (`hwinE`, `lem:windows`), the free square and its mirror in the mate (`cH`, `cH'`, `cHa`,
`cHa'`), the nonzero plain corner, and the product condition `hprod` for two spanning readings.
The cap table of the mate, its base, the two neutral padded inverses and the windows of source
against mate are constructed. -/
theorem native_pair_chart_free {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1)) (hS : PF.schur = PH.schur)
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) (hwinE : WindowsAgree p χ.ω.E PH.cells)
    {t w a : ℕ} (hwid : χ.ω.width = w) (hat : a = t * p) (ht1 : 1 ≤ t) (htM : t < span χ.D)
    (hw : 0 < w)
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1)))
    (hcorner : blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0)
    (hprod : ProdCondition PH a w) :
    Cell.headDev (Prof.properPaddedInverse PH) p w t = 0 := by
  obtain ⟨hwin, cs, s, t', R, Cb, hbase, hI, hT, hZ0, hZ1⟩ :=
    chart_neutral_data hχ hF PF PH hS v hFeq hwinE hwid ht1 htM
  exact freeHead_dev_of_chart hχ hF PF PH hS v hFeq hwin hwid hat ht1 htM hw hbase hI hT cH cH'
    cHa cHa' hcorner hprod hZ0 hZ1

/-- **`native_pair_chart_free` with `hprod` replaced by the zero corner of the turned head.** -/
theorem native_pair_chart_free_one {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1)) (hS : PF.schur = PH.schur)
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) (hwinE : WindowsAgree p χ.ω.E PH.cells)
    {t w a : ℕ} (hwid : χ.ω.width = w) (hat : a = t * p) (ht1 : 1 ≤ t) (htM : t < span χ.D)
    (hw : 0 < w)
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1)))
    (hcorner : blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0)
    (hcorner2 : blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) = 0) :
    Cell.headDev (Prof.properPaddedInverse PH) p w t = 0 := by
  obtain ⟨hwin, cs, s, t', R, Cb, hbase, hI, hT, hZ0, hZ1⟩ :=
    chart_neutral_data hχ hF PF PH hS v hFeq hwinE hwid ht1 htM
  exact freeHead_dev_of_chart_one hχ hF PF PH hS v hFeq hwin hwid hat ht1 htM hw hbase hI hT cH cH'
    cHa cHa' hcorner hcorner2 hZ0 hZ1

end Chart

section Assembly

/-- **For `w = 0` the row-deleted deviation is zero** (a `1 × 1` block with its first row deleted). -/
theorem headDev_width_zero {M : ℕ} (L : Matrix (Fin (M + 1)) (Fin (M + 1)) LambdaField)
    (p j : ℕ) : Cell.headDev L p 0 j = 0 := by
  ext i k
  fin_cases i
  fin_cases k
  simp [Cell.headDev, Matrix.vecMulVec_apply, coeffVec]

/-- **The fixed mark** (`lem:fixed-mark`, `lem:windows`): the first and last `p`-diagonal windows of a
Schur mate of a chart source are those of the inner `ω.E` or those of the half-turned inner. -/
def MateMarkChoice : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
      WindowsAgree p χ.ω.E H ∨ WindowsAgree p χ.ω.rotate.E H

/-- **The plain deviation at a free head with a nonzero corner**: at a head `j` of a Schur mate of a
chart source whose windows are those of the mark, with the two cuts of the free square and a nonzero plain corner, the row-deleted
deviation of the plain board vanishes. -/
def NativePairPlain : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- **A free head opposite a covered one is native** (the clause preceding `lem:native-pair`): the
case of `NativePairPlain` in which the mirror window `M - j` of the plain board is not a free square
(not cut at both ends), so the head `j` of the other reading is covered.  This form carries the
nonzero plain corner of `NativePairPlain` as a hypothesis, which the paper's clause does not; the
corner-free clause is `CoveredOppositeDevAll`, which implies this one. -/
def CoveredOppositeDev : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- **The product condition for two spanning readings** at a doubly free head of a mate of a chart
source (`lem:native-pair`, `k = 2`). -/
def TwoSpanningProd : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 →
      blk (antiT (Prof.properPaddedInverse PH)) (j * p) (j * p) (w + 1) 0
        (Fin.last w) ≠ 0 →
      ProdCondition PH (j * p) w

/-- **`NativePairPlain` from `lem:native-pair` and the covered-opposite clause.**  A mate head that
is free and has a nonzero plain corner is native: if the mirror window is a free square, `lem:native-pair`
(`native_pair_chart_free`, with `hprod` from `TwoSpanningProd` when both readings span and vacuous
otherwise); if not, the covered-opposite clause.  Inputs: `TwoSpanningProd`, `CoveredOppositeDev`;
the windows of the mark are a hypothesis of `NativePairPlain`. -/
theorem nativePairPlain_of_inputs (hP : TwoSpanningProd) (hC : CoveredOppositeDev) :
    NativePairPlain := by
  classical
  intro F χ p hχ hF hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hcorner
  subst hwid
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hwinH : WindowsAgree p χ.ω.E PH.cells := by
    have h1 := hwin
    have h2 := Domino.windowsAgree_translate_right hH.2.1 (-v) h1
    rwa [hHv, translate_translate_eq, neg_add_cancel, translate_zero] at h2
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    have hN : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
      rw [← SkewGluing.span_translate u, ← hu, hspF]
    have hsF : Prof.span PF = span χ.D * p + χ.ω.width := (Prof.span_cells (P := PF)).symm.trans hN
    have hmm : Prof.span PH = Prof.span PF := by
      have := span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
        (by rw [cellSchur_cells, cellSchur_cells]; exact hS')
      rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
      exact this.symm
    rw [hmm, hsF, hM']
  by_cases hw0' : χ.ω.width = 0
  · rw [hw0']; exact headDev_width_zero _ p j
  by_cases hmir : IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (χ.ω.width + 1))
  · obtain ⟨m1, m2⟩ := hmir
    have hjp : (M' + 1 - j) * p + j * p = (M' + 1) * p := by
      rw [← Nat.add_mul]; congr 1; omega
    have cHa : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p) := by
      refine Ribbon.isCut_antiT_of _ (by omega) ?_
      have : Prof.span PH + 1 - j * p = (M' + 1 - j) * p + (χ.ω.width + 1) := by omega
      rw [this]; exact m2
    have cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p + (χ.ω.width + 1)) := by
      refine Ribbon.isCut_antiT_of _ (by omega) ?_
      have : Prof.span PH + 1 - (j * p + (χ.ω.width + 1)) = (M' + 1 - j) * p := by omega
      rw [this]; exact m1
    have hch : χ.IsChartOf F := hF
    have hFeq : F = translate u PF.cells := hu
    have hw0 : 0 < χ.ω.width := Nat.pos_of_ne_zero hw0'
    by_cases hc2 : blk (antiT (Prof.properPaddedInverse PH)) (j * p) (j * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0
    · exact native_pair_chart_free_one hχ hF PF PH hS' u hFeq hwinH rfl rfl hj1 (by omega) hw0 c1 c2
        cHa cHa' hcorner hc2
    · exact native_pair_chart_free hχ hF PF PH hS' u hFeq hwinH rfl rfl hj1 (by omega) hw0 c1 c2
        cHa cHa' hcorner
        (hP F χ p hχ hF hD H hH hS hwin PH v hHv rfl hM' j hj1 hjM c1 c2 m1 m2 hcorner hc2)
  · exact hC F χ p hχ hF hD H hH hS hwin PH v hHv rfl hM' j hj1 hjM c1 c2 hmir hcorner

end Assembly

section Turn

theorem isCut_cast {m m' : ℕ} (h : m = m') (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (d : ℕ) : IsCut (h ▸ L) d ↔ IsCut L d := by
  subst h; exact Iff.rfl

theorem blk_cast {m m' : ℕ} (h : m = m') (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (a w : ℕ) : blk (h ▸ L) a a (w + 1) = blk L a a (w + 1) := by
  subst h; rfl

theorem headDev_cast {m m' : ℕ} (h : m = m') (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (p w j : ℕ) : Cell.headDev (h ▸ L) p w j = Cell.headDev L p w j := by
  subst h; rfl

/-- The span of the proper board of a Schur mate of a chart source. -/
theorem span_mate_of_chart {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : ¬ IsRibbon χ.D) {H : Diagram} (hS : cellSchur H = cellSchur F)
    {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ) (hHv : H = translate v PH.cells) :
    Prof.span PH = span χ.D * p + χ.ω.width := by
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  obtain ⟨hspF, -⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hN : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [← SkewGluing.span_translate u, ← hu, hspF]
  have hsF : Prof.span PF = span χ.D * p + χ.ω.width := (Prof.span_cells (P := PF)).symm.trans hN
  have := span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
    (by rw [cellSchur_cells, cellSchur_cells]; exact hS')
  rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
  exact this.symm.trans hsF


/-- The window agreement is symmetric under the half-turn of both diagrams. -/
theorem windowsAgree_rotate {p : ℕ} {Y H : Diagram} (hY : IsConnectedSkew Y)
    (hH : IsConnectedSkew H) (h : WindowsAgree p Y H) :
    WindowsAgree p (SkewGluing.rotate Y) (SkewGluing.rotate H) := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  have hYr := (isConnectedSkew_rotate hY).2.1
  have hHr := (isConnectedSkew_rotate hH).2.1
  have lastR : ∀ {D : Diagram}, IsConnectedSkew D →
      lastWindowP p (SkewGluing.rotate D) = SkewGluing.rotate (firstWindow p D) := by
    intro D hD
    have := firstWindow_rotate (isConnectedSkew_rotate hD).2.1 p
    rw [SkewGluing.rotate_rotate] at this
    rw [this, SkewGluing.rotate_rotate]
  refine ⟨⟨-v, ?_⟩, ⟨-u, ?_⟩⟩
  · rw [firstWindow_rotate hY.2.1, firstWindow_rotate hH.2.1, hv, rotate_translate_eq]
  · rw [lastR hY, lastR hH, hu, rotate_translate_eq]

/-- The board of the half-turned mate is the turned board of the mate. -/
theorem isCut_rotate_iff {r : ℕ} (PH : Profile (r + 1)) (d : ℕ) :
    IsCut (Prof.properPaddedInverse PH.rotate) d ↔ IsCut (antiT (Prof.properPaddedInverse PH)) d := by
  rw [← properPaddedInverse_rotate PH, isCut_cast]

theorem blk_rotate {r : ℕ} (PH : Profile (r + 1)) (a w : ℕ) :
    blk (Prof.properPaddedInverse PH.rotate) a a (w + 1) =
      blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) := by
  rw [← properPaddedInverse_rotate PH, blk_cast]

theorem headDev_rotate {r : ℕ} (PH : Profile (r + 1)) (p w j : ℕ) :
    Cell.headDev (Prof.properPaddedInverse PH.rotate) p w j =
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j := by
  rw [← properPaddedInverse_rotate PH, headDev_cast]

/-- The half-turn of a mate is a mate with the half-turned cells. -/
theorem rotate_mate_cells {r : ℕ} (PH : Profile (r + 1)) {H : Diagram} {v : ℤ × ℤ}
    (hHv : H = translate v PH.cells) :
    ∃ v', SkewGluing.rotate H = translate v' PH.rotate.cells :=
  ⟨-v + -(((r + 1 : ℕ) : ℤ), PH.xi 0 + (r + 1 : ℕ) - 1), by
    rw [hHv, rotate_translate_eq, Windows.rotate_cells_eq, SkewGluing.translate_translate]⟩

/-- **The nonzero corner of `NativePairResidue` as the corner of the board** (`corner_blk_antiT`,
`corner_projOp_blk`). -/
theorem corner_of_npr_hyp {r p w M' j : ℕ} (PH : Profile (r + 1))
    (hsp : Prof.span PH = (M' + 1) * p + w) (hjM : j < M' + 1) (hp : w < p)
    (c1 : IsCut (Prof.properPaddedInverse PH) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)))
    (t1 : IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p))
    (t2 : IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p + (w + 1)))
    (hcor : blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (j * p) (j * p)
          (w + 1) 0 (Fin.last w) ≠ 0 ∨
        blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (w + 1) 0 (Fin.last w) ≠ 0) :
    blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 := by
  have hjp : (M' + 1 - j) * p + j * p = (M' + 1) * p := by
    rw [← Nat.add_mul]; congr 1; omega
  have hjp1 : (j + 1) * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
  have hjp2 : (j + 1) * p = j * p + p := by ring
  have hwinB : j * p + (w + 1) ≤ Prof.span PH + 1 := by omega
  have hwinT : (M' + 1 - j) * p + (w + 1) ≤ Prof.span PH + 1 := by omega
  rcases hcor with h | h
  · rwa [corner_projOp_blk (properBoardPair PH).hL (properBoardPair PH).h0 hwinB c1 c2] at h
  · rw [corner_projOp_blk (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0 hwinT t1 t2,
      corner_blk_antiT (a := j * p) (by omega)] at h
    exact h

/-- **The turned deviation at a free head with a nonzero corner** (windows of the mark). -/
def NativePairTurned : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w (M' + 1 - j) = 0

/-- **The turned deviation from the plain one**, by the half-turned chart, mate and mark. -/
theorem nativePairTurned_of_plain (hP : NativePairPlain) : NativePairTurned := by
  classical
  intro F χ p hχ hF hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hLc
  subst hwid
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hjp : (M' + 1 - j) * p + j * p = (M' + 1) * p := by
    rw [← Nat.add_mul]; congr 1; omega
  have t1 : IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p) := by
    refine Ribbon.isCut_antiT_of _ (by omega) ?_
    have : Prof.span PH + 1 - (M' + 1 - j) * p = j * p + (χ.ω.width + 1) := by omega
    rw [this]; exact c2
  have t2 : IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p + (χ.ω.width + 1)) := by
    refine Ribbon.isCut_antiT_of _ (by omega) ?_
    have : Prof.span PH + 1 - ((M' + 1 - j) * p + (χ.ω.width + 1)) = j * p := by omega
    rw [this]; exact c1
  have hχ' : IsProperLegalOfPitch χ.rotate p := ⟨hχ.1.rotate, hχ.2⟩
  have hF' : χ.rotate.IsChartOf (SkewGluing.rotate F) := TwoRoots.chart_rotate hχ.1 hF
  have hD' : ¬ Ribbon.IsRibbon χ.rotate.D := by
    intro h
    apply hD
    have := Operators.isRibbon_rotate h
    rwa [show (SkewGluing.rotate χ.rotate.D) = χ.D from SkewGluing.rotate_rotate] at this
  have hS' : cellSchur (SkewGluing.rotate H) = cellSchur (SkewGluing.rotate F) := by
    rw [cellSchur_rotate, cellSchur_rotate]; exact hS
  obtain ⟨v', hHv'⟩ := rotate_mate_cells PH hHv
  have hM'' : span χ.rotate.D = M' + 1 := by
    change span (SkewGluing.rotate χ.D) = M' + 1
    rw [span_rotate]; exact hM'
  have hcorT : blk (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p) ((M' + 1 - j) * p)
      (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 := by
    rw [corner_blk_antiT (a := j * p) (by omega)]; exact hLc
  have key := hP (SkewGluing.rotate F) χ.rotate p hχ' hF' hD' (SkewGluing.rotate H)
    (isConnectedSkew_rotate hH) hS'
    (windowsAgree_rotate (hχ.1.2.2.2).1.1 hH hwin)
    PH.rotate v' hHv' (w := χ.ω.width) (MarkedInner.width_rotate _) hM'' (M' + 1 - j) (by omega)
    (by omega) ((isCut_rotate_iff PH _).mpr t1) ((isCut_rotate_iff PH _).mpr t2)
    (by rw [blk_rotate]; exact hcorT)
  rw [headDev_rotate] at key
  exact key

/-- **`NativePairResidue` from the fixed-mark choice, `lem:native-pair` and the covered-opposite
clause.**  A Schur mate has the windows of the mark or of the half-turned mark.  In the first case the
plain conjunct is `NativePairPlain` and the turned conjunct `NativePairTurned`.  In the second the
half-turned mate has the windows of the mark, and the two conjuncts exchange. -/
theorem nativePairResidue_of_inputs (hMC : MateMarkChoice) (hP : TwoSpanningProd)
    (hC : CoveredOppositeDev) : Cell.NativePairResidue := by
  classical
  have hPl := nativePairPlain_of_inputs hP hC
  have hTu := nativePairTurned_of_plain hPl
  intro F χ p hχ hF hD H hH hS r PH v hHv M' hM' j hj1 hjM hcuts hcor
  obtain ⟨c1, c2, t1, t2⟩ := hcuts
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hLc := corner_of_npr_hyp PH hsp hjM hwp c1 c2 t1 t2 hcor
  rcases hMC F χ p hχ hF hD H hH hS with hwin | hwin
  · exact ⟨hPl F χ p hχ hF hD H hH hS hwin PH v hHv rfl hM' j hj1 hjM c1 c2 hLc,
      hTu F χ p hχ hF hD H hH hS hwin PH v hHv rfl hM' j hj1 hjM c1 c2 hLc⟩
  · -- the half-turned mate has the windows of the mark
    have hH' : IsConnectedSkew (SkewGluing.rotate H) := isConnectedSkew_rotate hH
    have hS' : cellSchur (SkewGluing.rotate H) = cellSchur F := by rw [cellSchur_rotate]; exact hS
    obtain ⟨v', hHv'⟩ := rotate_mate_cells PH hHv
    have hwin' : WindowsAgree p χ.ω.E (SkewGluing.rotate H) := by
      have hEc : IsConnectedSkew χ.ω.E := (hχ.1.2.2.2).1.1
      have := windowsAgree_rotate (Y := χ.ω.rotate.E) (isConnectedSkew_rotate hEc) hH hwin
      change WindowsAgree p (SkewGluing.rotate (SkewGluing.rotate χ.ω.E)) _ at this
      rwa [SkewGluing.rotate_rotate] at this
    have hjp : (M' + 1 - j) * p + j * p = (M' + 1) * p := by
      rw [← Nat.add_mul]; congr 1; omega
    have hcut1 := (isCut_rotate_iff PH ((M' + 1 - j) * p)).mpr t1
    have hcut2 := (isCut_rotate_iff PH ((M' + 1 - j) * p + (χ.ω.width + 1))).mpr t2
    have hcorR : blk (Prof.properPaddedInverse PH.rotate) ((M' + 1 - j) * p) ((M' + 1 - j) * p)
        (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 := by
      rw [blk_rotate, corner_blk_antiT (a := j * p) (by omega)]; exact hLc
    have k1 := hPl F χ p hχ hF hD (SkewGluing.rotate H) hH' hS' hwin' PH.rotate v' hHv' rfl hM'
      (M' + 1 - j) (by omega) (by omega) hcut1 hcut2 hcorR
    have k2 := hTu F χ p hχ hF hD (SkewGluing.rotate H) hH' hS' hwin' PH.rotate v' hHv' rfl hM'
      (M' + 1 - j) (by omega) (by omega) hcut1 hcut2 hcorR
    rw [headDev_rotate] at k1
    have e : M' + 1 - (M' + 1 - j) = j := by omega
    have e2 := headDev_rotate PH.rotate p χ.ω.width j
    rw [Profile.rotate_rotate] at e2
    rw [e, ← e2] at k2
    exact ⟨k2, k1⟩

end Turn

end SkewRestorationClock.Compensation
