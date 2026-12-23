/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2InclSig.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2InclAll
import SkewRestorationClock.Operators.Tied2SigDerive
import SkewRestorationClock.Operators.Tied2ColsInitC
import SkewRestorationClock.Operators.Tied2TrailEq

/-!
# `lem:tied` on a ribbon chart over the signature of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, nonspanning heads and `lem:tied`): the case "coincident positive signatures".

`lem_tied_chart_incl_sig`: the signature of the source at the internal head `t` is a component `[0, d]`
at local position zero in each reading: cuts of the source board at `t p + d + 1` in both readings (the
two heights of the source word) and nonzero corners of the window blocks `[t p, t p + d]` of both
source boards, of the same color: the two corners are equal (the paired corner is `2/χ`).  Together with
`0 < d`, `d ≤ w` and `hnosp` (no internal head spans), the conclusion is both halves of `Incl` in both
readings on a padded inverse of the mate board, as in `lem_tied_chart_incl`.

Derived, not assumed: the cuts of the two mate readings after the leading component (`hcutM`), the
spanning statements of the mate (`hspanp`, `hspanm`), the equal mate corners (the same color on the
mate), `2 d + 1 ≤ w`, the heights of the source word and the equal source windows at the internal heads.
The associate Schur functions of the two leading components are not used: the leading chain consumes
only the equality of their terminal Schur complements, which is the equality of the corners.

`lem_tied_chart_incl_core` is the same statement over the mate data `hcutM`, `hspanp`, `hspanm` and the
equal mate corners `hcct`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Ribbon.Homog

/-- The reverse inclusion on the three zones of a window. -/
theorem tied_zone_combine_rev {w d t p : ℕ} (hdw : d ≤ w) (S : Finset ℕ)
    (hl : ∀ x, x ≤ d → x ≠ 0 → t * p + x ∈ S → x ∈ S)
    (hmid : ∀ x, d + 1 ≤ x → x + d + 1 ≤ w → t * p + x ∈ S → x ∈ S)
    (htr : ∀ x, w - d ≤ x → x ≤ w → t * p + x ∈ S → x ∈ S) :
    ∀ x, x ≤ w → x ≠ 0 → t * p + x ∈ S → x ∈ S := by
  intro x hx hx0 hxS
  by_cases h1 : x ≤ d
  · exact hl x h1 hx0 hxS
  · by_cases h2 : x + d + 1 ≤ w
    · exact hmid x (by omega) h2 hxS
    · exact htr x (by omega) hx hxS

/-- The leading zone, reverse direction, from an inclusion of selected columns. -/
theorem zone_lead_rev {m d t p : ℕ} (T : Finset (Fin (m + 1))) {hw : t * p + (d + 1) ≤ m + 1}
    (h : ∀ x : Fin (d + 1), x ≠ 0 → x ∈ winSel (t * p) d hw T →
      winEmb 0 d (by omega) x ∈ T) :
    ∀ x, x ≤ d → x ≠ 0 → t * p + x ∈ natSet T → x ∈ natSet T := by
  intro x hx hx0 hxT
  have hmem : (⟨x, by omega⟩ : Fin (d + 1)) ∈ winSel (t * p) d hw T := by
    rw [mem_winSel_iff]; simpa using hxT
  have h2 := h ⟨x, by omega⟩ (fun h' => hx0 (by simpa using congrArg Fin.val h')) hmem
  have h3 := (mem_natSet_iff T (winEmb 0 d (by omega) ⟨x, by omega⟩)).mpr h2
  simpa [winEmb] using h3

/-- The middle zone, reverse direction, from an equality of window selections. -/
theorem zone_mid_rev {m d w' t p w : ℕ} (T : Finset (Fin (m + 1))) (hww : w = 2 * d + 2 + w')
    (hwi : d + 1 + t * p + (w' + 1) ≤ m + 1) (hw0 : d + 1 + (w' + 1) ≤ m + 1)
    (h : winSel (d + 1 + t * p) w' hwi T = winSel (d + 1) w' hw0 T) :
    ∀ x, d + 1 ≤ x → x + d + 1 ≤ w → t * p + x ∈ natSet T → x ∈ natSet T := by
  intro x hx1 hx2 hxT
  have hx' : x - (d + 1) < w' + 1 := by omega
  have hmem : (⟨x - (d + 1), hx'⟩ : Fin (w' + 1)) ∈ winSel (d + 1 + t * p) w' hwi T := by
    rw [mem_winSel_iff]
    have : d + 1 + t * p + (x - (d + 1)) = t * p + x := by omega
    simpa [this] using hxT
  rw [h, mem_winSel_iff] at hmem
  have : d + 1 + (x - (d + 1)) = x := by omega
  simpa [this] using hmem

/-- **`lem:tied` on a ribbon chart: both halves of `Incl` in both readings, from the equal mate
corners.** -/
theorem lem_tied_chart_incl_core {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hw' : 2 * d + 1 ≤ χ.ω.width)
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
    (hcct : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (d + 1) 0 (Fin.last d)) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      ∀ (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PF + 1)
        (hws : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1),
        Incl χ.ω.width (t * p) hw0 hws CH IH ∧
          Incl χ.ω.width (t * p) hw0 hws (IH.map Fin.revPerm.toEmbedding)
            (CH.map Fin.revPerm.toEmbedding) := by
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
  have hdle : d ≤ χ.ω.width := by omega
  obtain ⟨CF0, IF0, CH, IH, hF0, hH, h0F0, h0H0, hlF0, hlH0, hK0⟩ := span_head_boards PF PH hS hm
  have hcM := corner_ne_zero_terminal PF PH hS hm hd0 hws hwM wcs wcM wc0' hcs hcsm
    (fun CF IF hF => hSel s (span χ.D) hs1 hsM.le (by omega) le_rfl hws hwM CF IF hF)
  -- the leading zone: rows and columns
  obtain ⟨hlP, hlM⟩ := tied_rows_init_corner PF PH hS hp1 hd0 ht1 hm hwt (by omega) hconjF hconjH wct
    wc0' hct hctm hcct hIncl_t CH IH hH
  obtain ⟨hclP, hclM⟩ := tied_cols_init_corner PF PH hS hd0 hm hwt wct wc0' hct hctm hcct hIncl_t
    CH IH hH
  -- the trailing zone
  obtain ⟨hcE, hrE⟩ := tied_cols_eq_corner PF PH hS (M := span χ.D) (p := p) (w := χ.ω.width)
    (d := d) (s := s) hp1 hspanP hd0 hdw hs1 hsM hm wcs wcM wc0 hws hwM hcs hcsm hcor
    (fun CF IF hF => hSel s (span χ.D) hs1 hsM.le (by omega) le_rfl hws hwM CF IF hF) hIncl CH IH hH
  obtain ⟨hrP, hrM⟩ := tied_rows_eq_corner PF PH hS (M := span χ.D) (p := p) (w := χ.ω.width)
    (d := d) (s := s) hp1 hspanP hd0 hdw hs1 hsM hm wcs wcM wc0 hconjF hconjH hws hwM hcs hcsm
    hcM.1 hcM.2 hcor
    (fun CF IF hF => hSel s (span χ.D) hs1 hsM.le (by omega) le_rfl hws hwM CF IF hF) hIncl CH IH hH
  -- the middle zone: the four selections
  have hmid : (∀ x, d + 1 ≤ x → x + d + 1 ≤ χ.ω.width → x ∈ natSet IH → t * p + x ∈ natSet IH) ∧
      (∀ x, d + 1 ≤ x → x + d + 1 ≤ χ.ω.width →
        x ∈ natSet (CH.map Fin.revPerm.toEmbedding) →
        t * p + x ∈ natSet (CH.map Fin.revPerm.toEmbedding)) ∧
      (∀ x, d + 1 ≤ x → x + d + 1 ≤ χ.ω.width → t * p + x ∈ natSet CH → x ∈ natSet CH) ∧
      (∀ x, d + 1 ≤ x → x + d + 1 ≤ χ.ω.width →
        t * p + x ∈ natSet (IH.map Fin.revPerm.toEmbedding) →
        x ∈ natSet (IH.map Fin.revPerm.toEmbedding)) := by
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
      obtain ⟨CH2, IH2, hH2, ⟨m1, m2⟩, ⟨m3, m4⟩⟩ := lem_tied_middle_chart_any hchart hF' hD PF PH v
        hFeq hS hm ht1 ht hw'' hnosp hcutM hΔ hwi hw0
      obtain ⟨rfl, rfl⟩ := padded_sel_unique hH2 hH
      exact ⟨zone_mid IH2 hw'' hwi hw0 m2, zone_mid _ hw'' hwi hw0 m4,
        zone_mid_rev CH2 hw'' hwi hw0 m1, zone_mid_rev _ hw'' hwi hw0 m3⟩
    · exact ⟨fun x h1 h2 => by omega, fun x h1 h2 => by omega, fun x h1 h2 => by omega,
        fun x h1 h2 => by omega⟩
  have hZP := tied_zone_combine (t := t) (p := p) hdle (natSet IH) (zone_lead IH (by omega) hwt hlP)
    hmid.1 (zone_trail_plain IH hspanP hst hws hwM hrE)
  have hZM := tied_zone_combine (t := t) (p := p) hdle (natSet (CH.map Fin.revPerm.toEmbedding))
    (zone_lead _ (by omega) hwt hlM) hmid.2.1 (zone_trail_turned CH hspanP hst hws hwM hcE)
  have hYP := tied_zone_combine_rev (t := t) (p := p) hdle (natSet CH) (zone_lead_rev CH hclP)
    hmid.2.2.1 (fun x h1 h2 => (trail_iff_plain CH hspanP hst hws hwM hrM x h1 h2).mpr)
  have hYM := tied_zone_combine_rev (t := t) (p := p) hdle (natSet (IH.map Fin.revPerm.toEmbedding))
    (zone_lead_rev _ hclM) hmid.2.2.2
    (fun x h1 h2 => (trail_iff_turned IH hspanP hst hws hwM hrP x h1 h2).mpr)
  refine ⟨CH, IH, hH, fun hw0 hws' => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · intro x hx
    rw [mem_winSel_iff] at hx ⊢
    exact hZP x (by have := x.2; omega) (by simpa using hx)
  · intro x hx
    by_cases hx0 : x = 0
    · exact Finset.mem_insert.mpr (Or.inl hx0)
    · refine Finset.mem_insert_of_mem ?_
      rw [mem_winSel_iff] at hx ⊢
      have hxv : (x : ℕ) ≠ 0 := fun h => hx0 (Fin.ext (by simpa using h))
      exact by simpa using hYP x (by have := x.2; omega) hxv hx
  · intro x hx
    rw [mem_winSel_iff] at hx ⊢
    exact hZM x (by have := x.2; omega) (by simpa using hx)
  · intro x hx
    by_cases hx0 : x = 0
    · exact Finset.mem_insert.mpr (Or.inl hx0)
    · refine Finset.mem_insert_of_mem ?_
      rw [mem_winSel_iff] at hx ⊢
      have hxv : (x : ℕ) ≠ 0 := fun h => hx0 (Fin.ext (by simpa using h))
      exact by simpa using hYM x (by have := x.2; omega) hxv hx


/-- **`lem:tied` on a ribbon chart over the signature of the source.**  Hypotheses: `hd0`, `hdle`,
`hnosp` (no internal head of the mate spans); `hsigH`: the leading components `[0, d]` of the source at
the head `t` close at `t p + d + 1` in both readings; `hsa`, `hsb`: both source windows span (nonzero
corners); `hcolor`: the same color (equal corners). -/
theorem lem_tied_chart_incl_sig {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hdle : d ≤ χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hsigH : heightB PF.cells (t * p + d) = 1 ∧
      heightB PF.cells (Prof.span PF - (t * p + (d + 1))) = 1)
    (hsa : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hsb : blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hcolor : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) 0 (Fin.last d)) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      ∀ (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PF + 1)
        (hws : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1),
        Incl χ.ω.width (t * p) hw0 hws CH IH ∧
          Incl χ.ω.width (t * p) hw0 hws (IH.map Fin.revPerm.toEmbedding)
            (CH.map Fin.revPerm.toEmbedding) := by
  have hw0' : 0 < χ.ω.width := by omega
  have hneutral := source_heads_eq_of_nospan hchart hF' hD PF PH v hFeq hS hm hw0' hnosp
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
  have htp : t * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht.le
  have hMt : (t + 1) * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht
  have hMt1 : (t + 1) * p = t * p + p := by ring
  have hbound : t * p + (d + 1) ≤ Prof.span PF + 1 := by omega
  have hq : t * p + (d + 1) ≤ Prof.span PF := by omega
  have hpos1 : 1 ≤ t * p := Nat.mul_pos ht1 (by omega)
  have hcutM := mate_cuts_of_source_heights PF PH hS hm hq hsigH.1 hsigH.2
  have wct : WinCuts PF PH hm (t * p) (t * p + (d + 1)) := by
    refine winCuts_of_heights PF PH hS hm (Or.inr ⟨hpos1, by omega, ?_, ?_⟩)
      ⟨by omega, by omega, ?_, ?_⟩
    · have := h2 (t - 1) (by omega)
      have e : (t - 1 + 1) * p = t * p := by congr 1; omega
      rwa [e] at this
    · have hMi : span χ.D * p = t * p + (span χ.D - t) * p := by
        rw [← add_mul]; congr 1; omega
      have e : Prof.span PF - t * p = (span χ.D - t) * p + χ.ω.width := by omega
      rw [e]; exact h1 (span χ.D - t) (by omega)
    · simpa [Nat.add_assoc] using hsigH.1
    · exact hsigH.2
  obtain ⟨hct, hctm, hcct⟩ := tied_mate_corners PF PH hS hm hd0 hbound wct hsa hsb hcolor
  have hspanp : ∀ (hw : t * p + (d + 1) ≤ Prof.span PF + 1) (CH IH : Finset (Fin (Prof.span PF + 1))),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH ∧ Fin.last d ∈ winSel (t * p) d hw IH ∧
        NoStart (winSel (t * p) d hw CH) (winSel (t * p) d hw IH) :=
    fun hw => tied_hspan_of_corner PF PH hm hd0 hw wct.2.1 wct.2.2.1 hct
  have hspanm : ∀ (hw : t * p + (d + 1) ≤ Prof.span PF + 1) (CH' IH' : Finset (Fin (Prof.span PF + 1))),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH' ∧ Fin.last d ∈ winSel (t * p) d hw IH' ∧
        NoStart (winSel (t * p) d hw CH') (winSel (t * p) d hw IH') :=
    fun hw => tied_hspan_of_corner_minus PF PH hm hd0 hw wct.2.2.2.1 wct.2.2.2.2 hctm
  have hw' : 2 * d + 1 ≤ χ.ω.width :=
    tied_hsep hchart hF' hD PF PH v hFeq hS hm ht1 ht hd0 hdle hnosp hcutM hspanp hspanm
  exact lem_tied_chart_incl_core hchart hF' hD PF PH v hFeq hS hm ht1 ht hd0 hw' hnosp hcutM hspanp
    hspanm hcct

end SkewRestorationClock.Operators
