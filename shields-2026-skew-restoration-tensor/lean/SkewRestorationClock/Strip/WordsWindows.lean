/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsWindows.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.WordsPorts
import SkewRestorationClock.Strip.NeutralHead
import SkewRestorationClock.Compensation.Comp2NeutralBoard
import SkewRestorationClock.Compensation.Comp2Between
import SkewRestorationClock.Windows.BordersWinGauge
import SkewRestorationClock.Windows.BordersWinWeak
import SkewRestorationClock.Ribbon.WindowLists
import SkewRestorationClock.Operators.ConjBoards

/-!
# The neutral heads of a strip, and their agreement with the initial head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:two-frames`): "each neutral agrees with its initial off the first row", and «The end
inclusions for ribbon outers» (`lem:include`, `eq:cap-table`).

Board level (any padded inverses of `M_H`, `H = jtSeries`, with window selections and cuts):

* `neutral_eq_of_windows`: two windows of one board with the same selections have the same head
  of the projection (the gauge is that of the board, and a padded inverse is determined by its
  selection).
* `initialCap_of_windows`: if the window `[a, a + w]` of a board `L₁` has selections between the
  initial window `[0, w]` of a board `L₂` in the sense of `lem:include` (`IA ⊆ IB`,
  `CB ⊆ insert 0 CA`), and the selections of `L₁` and `L₂` agree in the positions `≤ w`, then the
  head of `L₁` at `a` agrees with the head of `L₂` at `0` off the first row.  The orders of the
  paired selections come from `exists_sorted_weak_pairing`, the gauges from `unitU_gauge_prefix`.

Strip level (`ω` legal of period `p ≥ 2` with phases `(s, t)`, `R` a connected row outer of span
`N`, `1 ≤ a, a' < N`, `A` any connected outer):

* `strip_window_lists`: the window selections of the proper board of `R ∘_ω E` are the head lists of
  the words (`winSel_rows_map`, `winSel_cols_map`): the initial window of every composite is
  `slotHead … 0 1` without its column `0`, and the window at an internal block of the strip is
  `slotHead … 0 0`, the neutral head of `eq:cap-table`.
* `neutralTranslate_strip`: the neutral heads `neutralHead ω R p a` and `neutralHead ω R p a'`
  coincide (`NeutralTranslate`).
* `initialCap_strip`: the neutral head of the strip agrees off the first row with the head of the
  composite of any outer `A` at the block `0` (`InitialCap`), and `neutralOffFirstRow_strip` is
  the case `A = R`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows PowerSeries

/-! ## Board level -/

theorem mem_posSet_winSel_zero {m w : ℕ} (hw : 0 + (w + 1) ≤ m + 1) (C : Finset (Fin (m + 1)))
    {c : ℕ} (hc : c < w + 1) : c ∈ posSet (winSel 0 w hw C) ↔ c ∈ posSet C := by
  unfold posSet winSel winEmb
  simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, zero_add]
  constructor
  · rintro ⟨h, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h, h2⟩; exact ⟨hc, h2⟩

theorem zero_notMem_winSel_zero {m w : ℕ} (hw : 0 + (w + 1) ≤ m + 1) {C : Finset (Fin (m + 1))}
    (h0 : (0 : Fin (m + 1)) ∉ C) : (0 : Fin (w + 1)) ∉ winSel 0 w hw C := by
  rw [Ribbon.mem_winSel_iff]
  have : winEmb 0 w hw (0 : Fin (w + 1)) = (0 : Fin (m + 1)) := Fin.ext (by simp [winEmb])
  rwa [this]

theorem isCut_zero' {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : IsCut L 0 :=
  fun _ _ hk _ => absurd hk (Nat.not_lt_zero _)

/-- **Two windows with the same selections have the same head.** -/
theorem neutral_eq_of_windows {m w a a' : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hw : a + (w + 1) ≤ m + 1) (hw' : a' + (w + 1) ≤ m + 1)
    (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1))) (c1' : IsCut L a') (c2' : IsCut L (a' + (w + 1)))
    (hC : winSel a w hw C = winSel a' w hw' C) (hI : winSel a w hw I = winSel a' w hw' I) :
    Operators.blk (projOp m L jtSeries) a a (w + 1) =
      Operators.blk (projOp m L jtSeries) a' a' (w + 1) := by
  obtain ⟨e, he, hweak⟩ := exists_sorted_weak_pairing hL
  obtain ⟨hL1, hN1⟩ := neutralIsCapBoard_of_window he hweak hL h0 hw c1 c2
  obtain ⟨hL2, hN2⟩ := neutralIsCapBoard_of_window he hweak hL h0 hw' c1' c2'
  have hL2' : IsPaddedInverse (mulMat w jtSeries) (Operators.blk L a' a' (w + 1))
      (winSel a w hw C) (winSel a w hw I) := by
    rw [hC, hI]; exact hL2
  have hLL : Operators.blk L a a (w + 1) = Operators.blk L a' a' (w + 1) :=
    padded_unique hL1 hL2'
  rw [hN1, hN2]
  change mulMat w (unitU m L jtSeries)⁻¹ * Operators.blk L a a (w + 1) *
      mulMat w (jtSeries * unitU m L jtSeries) =
    mulMat w (unitU m L jtSeries)⁻¹ * Operators.blk L a' a' (w + 1) *
      mulMat w (jtSeries * unitU m L jtSeries)
  rw [hLL]

/-- **The neutral head agrees with the initial head off the first row** (board level).  The head of
`L₁` at the window `[a, a + w]` agrees off the first row with the head of `L₂` at `[0, w]` if the
selections of the first window lie between the initial selections of the second as in
`lem:include` and the selections of `L₁` and `L₂` agree in the positions `≤ w`. -/
theorem initialCap_of_windows {m₁ m₂ w a : ℕ}
    {L₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) LambdaField} {C₁ I₁ : Finset (Fin (m₁ + 1))}
    {L₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) LambdaField} {C₂ I₂ : Finset (Fin (m₂ + 1))}
    (hL₁ : IsPaddedInverse (mulMat m₁ jtSeries) L₁ C₁ I₁) (h0₁ : (0 : Fin (m₁ + 1)) ∉ C₁)
    (hL₂ : IsPaddedInverse (mulMat m₂ jtSeries) L₂ C₂ I₂) (h0₂ : (0 : Fin (m₂ + 1)) ∉ C₂)
    (hw₁ : a + (w + 1) ≤ m₁ + 1) (hw₂ : 0 + (w + 1) ≤ m₂ + 1)
    (c₁ : IsCut L₁ a) (c₁' : IsCut L₁ (a + (w + 1))) (c₂' : IsCut L₂ (0 + (w + 1)))
    (hlowC : ∀ c < w + 1, c ∈ posSet C₁ ↔ c ∈ posSet C₂)
    (hlowI : ∀ ρ < w + 1, ρ ∈ posSet I₁ ↔ ρ ∈ posSet I₂)
    (hI : winSel 0 w hw₂ I₂ ⊆ winSel a w hw₁ I₁)
    (hC : winSel a w hw₁ C₁ ⊆ insert 0 (winSel 0 w hw₂ C₂)) :
    InitialCap (Operators.blk (projOp m₂ L₂ jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp m₁ L₁ jtSeries) a a (w + 1)) := by
  obtain ⟨e₁, he₁, hweak₁⟩ := exists_sorted_weak_pairing hL₁
  obtain ⟨e₂, he₂, hweak₂⟩ := exists_sorted_weak_pairing hL₂
  have hN := neutralIsCapBoard_of_window he₁ hweak₁ hL₁ h0₁ hw₁ c₁ c₁'
  obtain ⟨hAL, hAN⟩ := neutralIsCapBoard_of_window he₂ hweak₂ hL₂ h0₂ hw₂ (isCut_zero' L₂) c₂'
  have h0A : (0 : Fin (w + 1)) ∉ winSel 0 w hw₂ C₂ := zero_notMem_winSel_zero hw₂ h0₂
  have hwm₁ : w ≤ m₁ := by omega
  have hwm₂ : w ≤ m₂ := by omega
  have hg1 : ∀ n ≤ w, coeff n (unitU m₁ L₁ jtSeries) =
      coeff n (unitU w (Operators.blk L₂ 0 0 (w + 1)) jtSeries) :=
    unitU_gauge_prefix hL₁ hAL h0₁ h0A hwm₁
      (fun c hc => (hlowC c hc).trans (mem_posSet_winSel_zero hw₂ C₂ hc).symm)
      (fun c hc => (hlowI c hc).trans (mem_posSet_winSel_zero hw₂ I₂ hc).symm)
  have hg2 : ∀ n ≤ w, coeff n (unitU m₂ L₂ jtSeries) =
      coeff n (unitU w (Operators.blk L₂ 0 0 (w + 1)) jtSeries) :=
    unitU_gauge_prefix hL₂ hAL h0₂ h0A hwm₂
      (fun c hc => (mem_posSet_winSel_zero hw₂ C₂ hc).symm)
      (fun c hc => (mem_posSet_winSel_zero hw₂ I₂ hc).symm)
  have hcap := initialCap_of_neutralIsCapBoard hN hAL hI hC h0A hg1
  have e2 : Operators.blk (projOp m₂ L₂ jtSeries) 0 0 (w + 1) =
      projOpOf (Operators.blk L₂ 0 0 (w + 1)) jtSeries
        (unitU w (Operators.blk L₂ 0 0 (w + 1)) jtSeries) := by
    rw [hAN]
    exact gauged_eq_projOpOf _ _ _ _ hg2 (by rw [unitU_const hL₂ h0₂]; exact one_ne_zero)
  rw [e2]
  exact hcap

/-! ## The window selections of a strip -/

theorem winSel_rows_map_zero {n p w : ℕ} (P : Profile n) (hw : 0 + (w + 1) ≤ Prof.span P + 1)
    (hlt : w < Prof.span P) :
    (winSel 0 w hw (Finset.univ.image (Prof.properRow P))).map Fin.valEmbedding =
      (headLists (wordX P.cells) (wordY P.cells) p w 0).1 := by
  ext r
  simp only [Finset.mem_map, Fin.valEmbedding_apply, headLists, Finset.mem_filter,
    Finset.mem_range, zero_mul, zero_add]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, -⟩ := mem_winSel_rows P hw x |>.mp hx
    exact ⟨x.2, by simpa using h1⟩
  · rintro ⟨hr, h1⟩
    exact ⟨⟨r, hr⟩, (mem_winSel_rows P hw _).mpr ⟨by simpa using h1, by simp only; omega⟩, rfl⟩

/-- The selected rows of the last window are the row list of the head without the last
position. -/
theorem winSel_rows_map_last {n p w j : ℕ} (P : Profile n) (hw : j * p + (w + 1) ≤ Prof.span P + 1)
    (hlast : j * p + w = Prof.span P) :
    (winSel (j * p) w hw (Finset.univ.image (Prof.properRow P))).map Fin.valEmbedding =
      ((headLists (wordX P.cells) (wordY P.cells) p w j).1).erase w := by
  ext r
  simp only [Finset.mem_map, Fin.valEmbedding_apply, headLists, Finset.mem_filter,
    Finset.mem_range, Finset.mem_erase]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := mem_winSel_rows P hw x |>.mp hx
    exact ⟨by intro h; apply h2; omega, x.2, h1⟩
  · rintro ⟨hr, hr2, h1⟩
    exact ⟨⟨r, hr2⟩, (mem_winSel_rows P hw _).mpr ⟨h1, by simp only; omega⟩, rfl⟩

theorem winSel_congr_idx {m w a a' : ℕ} (h : a = a') (hw : a + (w + 1) ≤ m + 1)
    (hw' : a' + (w + 1) ≤ m + 1) (C : Finset (Fin (m + 1))) :
    winSel a w hw C = winSel a' w hw' C := by
  subst h; rfl

theorem headLists_cellProfile {B : Diagram} (hB : IsConnectedSkew B) (p w j : ℕ) :
    headLists (wordX (cellProfile B).2.cells) (wordY (cellProfile B).2.cells) p w j =
      headLists (wordX B) (wordY B) p w j := by
  have hx : wordX (cellProfile B).2.cells = wordX B := funext fun k => (wordX_cellProfile hB k).symm
  have hy : wordY (cellProfile B).2.cells = wordY B := funext fun k => (wordY_cellProfile hB k).symm
  rw [hx, hy]

variable {ω : MarkedInner} {s t p : ℕ}

theorem strip_span (hω : ω.IsLegal) (hp : ω.period = p) {A : Diagram} (hA : IsConnectedSkew A) :
    Prof.span (cellProfile (ω.compose A)).2 = span A * p + ω.width := by
  rw [span_bd (hω.isConnectedSkew_compose hA), span_compose_nat hω hp hA]

/-- **The window selections of the boards of the composites** (`eq:cap-table`).  There are base
lists `(Rb, Cb)` such that the initial window `[0, w]` of the proper board of `ω ∘ B`, for every
connected outer `B`, has the selected rows `slotHead … 0 1` and the selected columns
`slotHead … 0 1` without the column `0`, and the window `[a p, a p + w]` of the strip at an
internal block `1 ≤ a < N` has the rows and columns `slotHead … 0 0`; the last window
`[span B * p, span B * p + w]` of every composite has the columns `slotHead … 1 0` and the rows
`slotHead … 1 0` without the last position `w` (the terminal cap, row `w` restored). -/
theorem strip_window_lists (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) :
    ∃ Rb Cb : Finset ℕ, IsBase ω.case s t Rb Cb ∧ 0 ∈ (slotHead ω.case s t Rb Cb 0 1).2 ∧
      (∀ B : Diagram, IsConnectedSkew B →
        ∀ hw0 : 0 + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose B)).2 + 1,
          (winSel 0 ω.width hw0
            (Finset.univ.image (Prof.properRow (cellProfile (ω.compose B)).2))).map
              Fin.valEmbedding = (slotHead ω.case s t Rb Cb 0 1).1 ∧
          (winSel 0 ω.width hw0
            (Finset.univ.image (Prof.properCol (cellProfile (ω.compose B)).2))).map
              Fin.valEmbedding = ((slotHead ω.case s t Rb Cb 0 1).2).erase 0) ∧
      (∀ a, 1 ≤ a → a < N →
        ∀ hw : a * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1,
          (winSel (a * p) ω.width hw
            (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2))).map
              Fin.valEmbedding = (slotHead ω.case s t Rb Cb 0 0).1 ∧
          (winSel (a * p) ω.width hw
            (Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2))).map
              Fin.valEmbedding = (slotHead ω.case s t Rb Cb 0 0).2) ∧
      (∀ B : Diagram, IsConnectedSkew B →
        ∀ hw : span B * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose B)).2 + 1,
          (winSel (span B * p) ω.width hw
            (Finset.univ.image (Prof.properRow (cellProfile (ω.compose B)).2))).map
              Fin.valEmbedding = ((slotHead ω.case s t Rb Cb 1 0).1).erase ω.width ∧
          (winSel (span B * p) ω.width hw
            (Finset.univ.image (Prof.properCol (cellProfile (ω.compose B)).2))).map
              Fin.valEmbedding = (slotHead ω.case s t Rb Cb 1 0).2) := by
  obtain ⟨Rb, Cb, hbase, h0, hneut⟩ := strip_heads hω hp hf hph hR hspR hRrow
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  refine ⟨Rb, Cb, hbase, ?_, ?_, ?_, ?_⟩
  · rw [← h0]
    simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add]
    exact ⟨by omega, wordY_zero _⟩
  · intro B hB hw0
    have hpos := Words.span_pos hB
    have hsp := strip_span hω hp hB
    have hC := hω.isConnectedSkew_compose hB
    have hlt : ω.width < Prof.span (cellProfile (ω.compose B)).2 := by
      rw [hsp]; nlinarith
    have e0 := headLists_zero_compose_eq hω hp hf hph hB hR
    refine ⟨?_, ?_⟩
    · rw [winSel_rows_map_zero (p := p) _ hw0 hlt, headLists_cellProfile hC, e0, h0]
    · rw [winSel_cols_map_zero (p := p) _ hw0, headLists_cellProfile hC, e0, h0]
  · intro a ha1 haN hwa
    have hsp := strip_span hω hp hR
    have hC := hω.isConnectedSkew_compose hR
    rw [hspR] at hsp
    have hap : a * p + ω.width < Prof.span (cellProfile (ω.compose R)).2 := by
      rw [hsp]; nlinarith
    have hpos : 0 < a * p := Nat.mul_pos (by omega) hp0
    refine ⟨?_, ?_⟩
    · rw [winSel_rows_map _ hwa hap, headLists_cellProfile hC, hneut a ha1 haN]
    · rw [winSel_cols_map _ hwa hpos, headLists_cellProfile hC, hneut a ha1 haN]
  · intro B hB hwB
    have hpos := Words.span_pos hB
    have hsp := strip_span hω hp hB
    have hC := hω.isConnectedSkew_compose hB
    have hlast : span B * p + ω.width = Prof.span (cellProfile (ω.compose B)).2 := hsp.symm
    have hBp : 0 < span B * p := Nat.mul_pos hpos hp0
    have e0 := headLists_zero_compose_eq hω hp hf hph hB hR
    have eM : headLists (wordX (ω.compose B)) (wordY (ω.compose B)) p ω.width (span B) =
        slotHead ω.case s t Rb Cb 1 0 := by
      rw [compose_head_eq hω hp hf hph hB (le_refl _), wordX_span hB, wordY_span hB, e0, h0,
        slotHead_slotHead]
    refine ⟨?_, ?_⟩
    · rw [winSel_rows_map_last _ hwB hlast, headLists_cellProfile hC, eM]
    · rw [winSel_cols_map _ hwB hBp, headLists_cellProfile hC, eM]

/-! ## The neutral heads of the strip -/

theorem winSel_eq_of_map_eq {m w : ℕ} {a a' : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hw' : a' + (w + 1) ≤ m + 1) {C : Finset (Fin (m + 1))}
    (h : (winSel a w hw C).map Fin.valEmbedding = (winSel a' w hw' C).map Fin.valEmbedding) :
    winSel a w hw C = winSel a' w hw' C :=
  Finset.map_injective Fin.valEmbedding h

variable {R : Diagram}

theorem strip_cuts (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hR : IsConnectedSkew R)
    {N : ℕ} (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {a : ℕ}
    (ha1 : 1 ≤ a) (haN : a < N) :
    IsCut (bdL (ω.compose R)) (a * p) ∧ IsCut (bdL (ω.compose R)) (a * p + (ω.width + 1)) := by
  refine ⟨?_, ?_⟩
  · have := isCut_row_priv hω hp hf hR hspR hRrow (j := a - 1) (by omega)
    rwa [Nat.sub_add_cancel ha1] at this
  · have := isCut_row_head hω hp hf hR hspR hRrow (j := a) haN
    rwa [Nat.add_assoc] at this

/-- **`NeutralTranslate` for the strip.**  The neutral heads of the strip at the internal windows
`a p` and `a' p` coincide: the selections of the windows are the lists of the neutral head of
`eq:cap-table`, the cuts are those of `Strip.isCut_row_priv`, `Strip.isCut_row_head`, and the port
bits are `x_a = y_a = 0` (`strip_portEquations_neutral`). -/
theorem neutralHead_translate (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {a a' : ℕ} (ha1 : 1 ≤ a) (haN : a < N)
    (ha1' : 1 ≤ a') (haN' : a' < N) : neutralHead ω R p a = neutralHead ω R p a' := by
  obtain ⟨Rb, Cb, -, -, -, hneut, -⟩ := strip_window_lists hω hp hf hph hR hspR hRrow
  have hsp := strip_span hω hp hR
  rw [hspR] at hsp
  have hp0 : 0 < p := by have := width_lt_of_legal hω hp; omega
  have hw : a * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1 := by
    rw [hsp]; nlinarith
  have hw' : a' * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1 := by
    rw [hsp]; nlinarith
  obtain ⟨hr1, hc1⟩ := hneut a ha1 haN hw
  obtain ⟨hr2, hc2⟩ := hneut a' ha1' haN' hw'
  obtain ⟨hL, h0, -⟩ := bdL_facts (ω.compose R)
  obtain ⟨k1, k2⟩ := strip_cuts hω hp hf hR hspR hRrow ha1 haN
  obtain ⟨k1', k2'⟩ := strip_cuts hω hp hf hR hspR hRrow ha1' haN'
  exact neutral_eq_of_windows hL h0 hw hw' k1 k2 k1' k2'
    (winSel_eq_of_map_eq hw hw' (hc1.trans hc2.symm))
    (winSel_eq_of_map_eq hw hw' (hr1.trans hr2.symm))

/-- **`NeutralTranslate`** (`Compensation.NeutralTranslate`): the entries of the neutral heads of
the strip at two internal windows agree. -/
theorem neutralTranslate_strip (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {a a' : ℕ} (ha1 : 1 ≤ a) (haN : a < N)
    (ha1' : 1 ≤ a') (haN' : a' < N) :
    NeutralTranslate (neutralHead ω R p a) (neutralHead ω R p a') := by
  intro i j
  rw [neutralHead_translate hω hp hf hph hR hspR hRrow ha1 haN ha1' haN']

/-- The cut of the board of a composite at the end of its first head. -/
theorem isCut_head_zero (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram}
    (hA : IsConnectedSkew A) : IsCut (bdL (ω.compose A)) (0 + (ω.width + 1)) := by
  have hC := hω.isConnectedSkew_compose hA
  have hsp := strip_span hω hp hA
  have hpos := Words.span_pos hA
  have hw := width_lt_of_legal hω hp
  have hh : heightB (cellProfile (ω.compose A)).2.cells (0 + (ω.width + 1) - 1) = 1 := by
    have e : 0 + (ω.width + 1) - 1 = 0 * p + ω.width := by omega
    rw [e, heightB_cellProfile hC (by rw [span_compose_nat hω hp hA]; nlinarith),
      heightB_compose_head hω hp hf hA hpos]
    unfold heightB
    rw [wordHeight_zero, wordX_zero, wordY_zero]; norm_num
  exact isCut_properPadded_generic _ (by omega) (by rw [hsp]; nlinarith) hh

/-- **`InitialCap` for the strip.**  The neutral head of the strip at an internal window `a p`
agrees off the first row with the head at the block `0` of the composite of any connected outer
`A`: the inclusions of `lem:include` hold for the lists of `eq:cap-table`, the selections in the
positions `≤ w` agree (so the gauges agree through degree `w`, `unitU_gauge_prefix`), and the
orders of the pairings are those of `exists_sorted_weak_pairing`. -/
theorem initialCap_strip (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    {N : ℕ} (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {a : ℕ}
    (ha1 : 1 ≤ a) (haN : a < N) :
    InitialCap (neutralHead ω A p 0) (neutralHead ω R p a) := by
  obtain ⟨Rb, Cb, hbase, hz0, hz, hneut, -⟩ := strip_window_lists hω hp hf hph hR hspR hRrow
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have hspA := strip_span hω hp hA
  have hspS := strip_span hω hp hR
  rw [hspR] at hspS
  have hposA := Words.span_pos hA
  have hposR : 0 < N := by rw [← hspR]; exact Words.span_pos hR
  have hw₁ : a * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1 := by
    rw [hspS]; nlinarith
  have hw₂ : 0 + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1 := by
    rw [hspA]; omega
  have hw₀ : 0 + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1 := by
    rw [hspS]; omega
  obtain ⟨hL₁, h0₁, -⟩ := bdL_facts (ω.compose R)
  obtain ⟨hL₂, h0₂, -⟩ := bdL_facts (ω.compose A)
  obtain ⟨k1, k2⟩ := strip_cuts hω hp hf hR hspR hRrow ha1 haN
  obtain ⟨zr₂, zc₂⟩ := hz A hA hw₂
  obtain ⟨zr₀, zc₀⟩ := hz R hR hw₀
  obtain ⟨nr, nc⟩ := hneut a ha1 haN hw₁
  -- equal initial windows of the two boards
  have eC : winSel 0 ω.width hw₀
      (Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2)) =
      winSel 0 ω.width hw₂ (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)) :=
    Finset.map_injective Fin.valEmbedding (zc₀.trans zc₂.symm)
  have eI : winSel 0 ω.width hw₀
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)) =
      winSel 0 ω.width hw₂ (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)) :=
    Finset.map_injective Fin.valEmbedding (zr₀.trans zr₂.symm)
  -- the inclusions of `lem:include` from the cap table
  have mapimg : ∀ {n : ℕ} (S : Finset (Fin n)), S.map Fin.valEmbedding = S.image Fin.val :=
    fun S => Finset.map_eq_image _ _
  have e1 := (mapimg _).symm.trans zr₂
  have e3 := (mapimg _).symm.trans nr
  have e4 := (mapimg _).symm.trans nc
  have e2 : insert 0 ((winSel 0 ω.width hw₂
      (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2))).image Fin.val) =
      (slotHead ω.case s t Rb Cb 0 1).2 := by
    rw [← mapimg, zc₂]; exact Finset.insert_erase hz0
  have hcaps : BetweenCaps
      ((winSel 0 ω.width hw₂
          (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2))).image Fin.val,
        insert 0 ((winSel 0 ω.width hw₂
          (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2))).image Fin.val))
      (slotHead ω.case s t Rb Cb 1 0)
      ((winSel (a * p) ω.width hw₁
          (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2))).image Fin.val,
        (winSel (a * p) ω.width hw₁
          (Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2))).image Fin.val) := by
    rw [e1, e2, e3, e4]
    exact (neutral_between hbase).1
  obtain ⟨hI, hC⟩ := incl_of_betweenCaps hcaps
  have hlowC : ∀ c < ω.width + 1,
      c ∈ posSet (Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2)) ↔
        c ∈ posSet (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)) := by
    intro c hc
    refine (mem_posSet_winSel_zero hw₀ _ hc).symm.trans ?_
    rw [eC]
    exact mem_posSet_winSel_zero hw₂ _ hc
  have hlowI : ∀ c < ω.width + 1,
      c ∈ posSet (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)) ↔
        c ∈ posSet (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)) := by
    intro c hc
    refine (mem_posSet_winSel_zero hw₀ _ hc).symm.trans ?_
    rw [eI]
    exact mem_posSet_winSel_zero hw₂ _ hc
  have hcap := initialCap_of_windows hL₁ h0₁ hL₂ h0₂ hw₁ hw₂ k1 k2
    (isCut_head_zero hω hp hf hA) hlowC hlowI hI hC
  have e0 : neutralHead ω A p 0 =
      Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A))
        jtSeries) 0 0 (ω.width + 1) := by
    unfold neutralHead; simp only [Nat.zero_mul]
  rw [e0]
  exact hcap

/-- **The neutral head of the strip agrees with its initial head off the first row** (the
hypothesis `Strip.NeutralOffFirstRow`, `eq:two-frames`). -/
theorem neutralOffFirstRow_strip (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {a : ℕ} (ha1 : 1 ≤ a) (haN : a < N) :
    NeutralOffFirstRow ω R p a := by
  intro i j hi
  have h := initialCap_strip hω hp hf hph hR hR hspR hRrow ha1 haN i j hi
  exact h

end SkewRestorationClock.Strip
