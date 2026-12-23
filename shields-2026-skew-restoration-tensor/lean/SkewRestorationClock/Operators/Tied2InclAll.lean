/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2InclAll.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2LemTiedB
import SkewRestorationClock.Operators.Tied2RowsInitC
import SkewRestorationClock.Operators.Tied2MiddleChart
import SkewRestorationClock.Operators.Tied2InclZones
import SkewRestorationClock.Operators.Tied2ColsEqC

/-!
# `lem:tied` on a ribbon chart: the four inclusions of `lem:include`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "the internal support pairs are contained in the initial ones", columns and
rows, in both readings.

`lem_tied_chart_incl`: at an internal head `t` with a tied signature, a padded inverse `(CH, IH)` of the
proper board of the mate satisfies `Incl w (t p) CH IH` (columns of the head `t` among those of the
head `0` with `0`, rows of the head `0` among those of the head `t`) and the same for the turned
selections `(IH.map rev, CH.map rev)`.  `RibbonSelIncl` asks the first at every internal head `j` and
the second at the window `(M - j) p`, which is this statement at the internal head `M - j`.

The columns come from `lem_tied_chart_final'`.  The rows of a zone of the window compare, by the
selected values of the turned board, the same two heads: the leading zone `[0, d]` is
`tied_rows_init_corner` (rows of the initial window among those of the window `t p`, both readings),
the middle zone is the equality of `lem_tied_middle_chart_any` (all four selections), and the trailing
zone `[w - d, w]` is `tied_cols_eq_corner` at the head `s = M - t` (equal leading windows of the heads
`s` and `M`, which are the trailing windows of the heads `t` and `0` in the turned coordinates).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Ribbon.Homog

/-- **`lem:tied` on a ribbon chart: both halves of `Incl` in both readings.** -/
theorem lem_tied_chart_incl {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hdle : d ≤ χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hcutM : IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p + (d + 1)) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p + (d + 1)))
    (hspanp : ∀ (hw : t * p + (d + 1) ≤ Prof.span PF + 1) (CH IH : Finset (Fin (Prof.span PF + 1))),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH ∧ Fin.last d ∈ winSel (t * p) d hw IH ∧
        NoStart (winSel (t * p) d hw CH) (winSel (t * p) d hw IH))
    (hspanm : ∀ (hw : t * p + (d + 1) ≤ Prof.span PF + 1) (CH' IH' : Finset (Fin (Prof.span PF + 1))),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH' ∧ Fin.last d ∈ winSel (t * p) d hw IH' ∧
        NoStart (winSel (t * p) d hw CH') (winSel (t * p) d hw IH'))
    (hassoc : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      ∀ (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PF + 1)
        (hws : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1),
        Incl χ.ω.width (t * p) hw0 hws CH IH ∧
          Incl χ.ω.width (t * p) hw0 hws (IH.map Fin.revPerm.toEmbedding)
            (CH.map Fin.revPerm.toEmbedding) := by
  have hw' : 2 * d + 1 ≤ χ.ω.width :=
    tied_hsep hchart hF' hD PF PH v hFeq hS hm ht1 ht hd0 hdle hnosp hcutM hspanp hspanm
  obtain ⟨CH, IH, hH, hAll⟩ := lem_tied_chart_final' hchart hF' hD PF PH v hFeq hS hm ht1 ht hd0
    hdle hnosp hcutM hspanp hspanm hassoc
  have hdw : d + 1 ≤ χ.ω.width := by omega
  obtain ⟨hspanP, h1, h2, hall, hneutral, hLM, hL0⟩ := tied_chart_facts hchart hF' hD PF PH v hFeq hS
    hm ht1 ht hd0 hw' hnosp hcutM
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
  have hp1 : 1 ≤ p := by omega
  have hB := PF.isConnectedSkew_cells
  have hN' : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [Prof.span_cells]; exact hspanP
  set s := span χ.D - t with hsdef
  have hs1 : 1 ≤ s := by omega
  have hsM : s < span χ.D := by omega
  have hst : s + t = span χ.D := by omega
  have hMp : ∀ i, i ≤ span χ.D → i * p ≤ span χ.D * p := fun i hi => Nat.mul_le_mul_right p hi
  have hws : s * p + (d + 1) ≤ Prof.span PF + 1 := by have := hMp s hsM.le; omega
  have hwM : span χ.D * p + (d + 1) ≤ Prof.span PF + 1 := by omega
  have hwt : t * p + (d + 1) ≤ Prof.span PF + 1 := by have := hMp t ht.le; omega
  -- source windows
  have hSel : ∀ j j', 1 ≤ j → j ≤ span χ.D → 1 ≤ j' → j' ≤ span χ.D →
      ∀ (hwj : j * p + (d + 1) ≤ Prof.span PF + 1) (hwj' : j' * p + (d + 1) ≤ Prof.span PF + 1)
        (CF IF : Finset (Fin (Prof.span PF + 1))),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      winSel (j * p) d hwj CF = winSel (j' * p) d hwj' CF ∧
        winSel (j * p) d hwj IF = winSel (j' * p) d hwj' IF ∧
        winSel (j * p) d hwj (CF.map Fin.revPerm.toEmbedding) =
          winSel (j' * p) d hwj' (CF.map Fin.revPerm.toEmbedding) ∧
        winSel (j * p) d hwj (IF.map Fin.revPerm.toEmbedding) =
          winSel (j' * p) d hwj' (IF.map Fin.revPerm.toEmbedding) := by
    intro j j' hj hjM hj' hjM' hwj hwj' CF IF hF
    obtain ⟨hC, hI⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
    exact lead_sel_eq PF hspanP (by omega) hj hjM hj' hjM' hneutral hLM hL0 hp1 hwj hwj' CF IF hC hI
  -- the nonzero corners of the mate at the head `t`
  have wct := winCuts_lead PF PH hS hm hp1 hspanP hdw ht1 ht.le h1 h2 hall
  have wcs := winCuts_lead PF PH hS hm hp1 hspanP hdw hs1 hsM.le h1 h2 hall
  have wc0 := winCuts_init PF PH hS hm hspanP hdw hall
  have wc0' : WinCuts PF PH hm (0 * p) (d + 1) := by simpa using wc0
  obtain ⟨hct, hctm⟩ := corner_ne_zero_of_span PF PH hS hm hd0 hwt wct (hspanp hwt) (hspanm hwt)
  -- the conjugate diagrams are not degenerate: the source has no cut inside the leading window
  obtain ⟨eF, heF⟩ := exists_sorted_pairing
    (padded_card_eq (Prof.isPaddedInverse_properPaddedInverse PF))
  have hweakF := padded_col_le_row (Prof.isPaddedInverse_properPaddedInverse PF) eF heF
  obtain ⟨hcP, -⟩ := source_cross_pos p PF PH hS t hm wct wc0' hd0 hwt (hspanp hwt) (hspanm hwt) eF heF hweakF
  obtain ⟨hconjF, hconjH⟩ := conjN_pos_of_cross PF PH hS hm (q := t * p + 1) (by omega)
    (by omega) eF heF hweakF (hcP _ (by omega) (by omega))
  obtain ⟨hcs, hcsm⟩ := corner_ne_zero_terminal PF PH hS hm (p := p) (M := s) (s := t) hd0 hwt hws
    wct wcs wc0' hct hctm
    (fun CF IF hF => hSel t s ht1 ht.le hs1 hsM.le hwt hws CF IF hF)
  -- the first-row inclusions at the head `s`
  obtain ⟨R, C, hSW⟩ := slotWords_of_varies hB hp hM (by omega) hN'
    (varies_le_two_of_chartOf hchart hF' hB v hFeq)
  have hIncl := hsrcIncl_short PF hSW (by omega) hspanP (by omega : d ≤ χ.ω.width) hs1 hsM hws
  have wcM := winCuts_lead PF PH hS hm hp1 hspanP hdw (show 1 ≤ span χ.D by omega) le_rfl h1 h2 hall
  have hcct := mate_corner_eq_of_assoc PF PH hS hm hd0 hwt wct hct hctm hassoc
  have hcor := mate_corner_eq_transfer PF PH hS hm hd0 hwt hws wct wcs wc0
    (fun CF IF hF => hSel t s ht1 ht.le hs1 hsM.le hwt hws CF IF hF) hcct
  have hwfull : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
    have := hMp t ht.le; omega
  have hspanp0 : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d (by omega) CH ∧
        Fin.last d ∈ winSel (t * p) d (by omega) IH ∧
        NoStart (winSel (t * p) d (by omega) CH) (winSel (t * p) d (by omega) IH) :=
    fun CH IH h => hspanp hwt CH IH h
  have hspanm0 : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d (by omega) CH' ∧
        Fin.last d ∈ winSel (t * p) d (by omega) IH' ∧
        NoStart (winSel (t * p) d (by omega) CH') (winSel (t * p) d (by omega) IH') :=
    fun CH IH h => hspanm hwt CH IH h
  have hIncl_t := hsrcIncl_short PF hSW (by omega) hspanP (by omega : d ≤ χ.ω.width) ht1 ht hwt
  -- the leading zone
  obtain ⟨hlP, hlM⟩ := tied_rows_init_corner PF PH hS hp1 hd0 ht1 hm hwt (by omega) hconjF hconjH wct
    wc0' hct hctm hcct hIncl_t CH IH hH
  -- the trailing zone
  obtain ⟨hcE, hrE⟩ := tied_cols_eq_corner PF PH hS (M := span χ.D) (p := p) (w := χ.ω.width)
    (d := d) (s := s) hp1 hspanP hd0 hdw hs1 hsM hm wcs wcM wc0 hws hwM hcs hcsm hcor
    (fun CF IF hF => hSel s (span χ.D) hs1 hsM.le (by omega) le_rfl hws hwM CF IF hF) hIncl CH IH hH
  -- the middle zone
  have hmid : (∀ x, d + 1 ≤ x → x + d + 1 ≤ χ.ω.width → x ∈ natSet IH → t * p + x ∈ natSet IH) ∧
      (∀ x, d + 1 ≤ x → x + d + 1 ≤ χ.ω.width →
        x ∈ natSet (CH.map Fin.revPerm.toEmbedding) →
        t * p + x ∈ natSet (CH.map Fin.revPerm.toEmbedding)) := by
    rcases Nat.lt_or_ge (2 * d + 1) χ.ω.width with h | h
    · obtain ⟨w', hw''⟩ : ∃ w', χ.ω.width = 2 * d + 2 + w' :=
        ⟨χ.ω.width - (2 * d + 2), by omega⟩
      have hwi : d + 1 + t * p + (w' + 1) ≤ Prof.span PF + 1 := by omega
      have hw0 : d + 1 + (w' + 1) ≤ Prof.span PF + 1 := by
        have : 0 ≤ t * p := Nat.zero_le _
        omega
      have hΔ := lem_tied_hDelta hchart hF' hD PF PH v hFeq hS hm ht1 ht hd0 hw'' hnosp hcutM hwfull
        hspanp0 hspanm0 eF heF hweakF
        (tied_middle_rank hchart hF' hD PF PH v hFeq hS hm ht1 ht hd0 hw'' hnosp hcutM hwfull
          hspanp0 hspanm0 eF heF hweakF)
      obtain ⟨CH2, IH2, hH2, ⟨-, m2⟩, ⟨-, m4⟩⟩ := lem_tied_middle_chart_any hchart hF' hD PF PH v
        hFeq hS hm ht1 ht hw'' hnosp hcutM hΔ hwi hw0
      obtain ⟨rfl, rfl⟩ := padded_sel_unique hH2 hH
      exact ⟨zone_mid IH2 hw'' hwi hw0 m2, zone_mid _ hw'' hwi hw0 m4⟩
    · exact ⟨fun x h1 h2 => by omega, fun x h1 h2 => by omega⟩
  have hZP := tied_zone_combine (t := t) (p := p) hdle (natSet IH) (zone_lead IH (by omega) hwt hlP)
    hmid.1 (zone_trail_plain IH hspanP hst hws hwM hrE)
  have hZM := tied_zone_combine (t := t) (p := p) hdle (natSet (CH.map Fin.revPerm.toEmbedding))
    (zone_lead _ (by omega) hwt hlM) hmid.2 (zone_trail_turned CH hspanP hst hws hwM hcE)
  refine ⟨CH, IH, hH, fun hw0 hws' => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · intro x hx
    rw [mem_winSel_iff] at hx ⊢
    exact hZP x (by have := x.2; omega) (by simpa using hx)
  · intro x hx
    by_cases hx0 : x = 0
    · exact Finset.mem_insert.mpr (Or.inl hx0)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hAll hws').1 x hx0 hx⟩)
  · intro x hx
    rw [mem_winSel_iff] at hx ⊢
    exact hZM x (by have := x.2; omega) (by simpa using hx)
  · intro x hx
    by_cases hx0 : x = 0
    · exact Finset.mem_insert.mpr (Or.inl hx0)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hAll hws').2 x hx0 hx⟩)

end SkewRestorationClock.Operators
