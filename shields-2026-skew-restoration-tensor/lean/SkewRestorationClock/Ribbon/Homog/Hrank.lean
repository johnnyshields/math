/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/Hrank.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.ChartWords
import SkewRestorationClock.Ribbon.MateProfile
import SkewRestorationClock.Ribbon.Homog.UnitMate
import SkewRestorationClock.Ribbon.Homog.RankWindows

/-!
# The ranks of the first and last private windows of the mate agree

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:private-count`: "The last private square is the turn of the opposite first one, so
both end determinants and ranks agree").

The rank of a window of a board is the total degree of its local determinant plus the number of its
units (`card_eq_totalDegree_add_units`).  For the plus reading of the mate the first and the last
private window have the same number of starts of every prime color (`chart_private_count` and the
reflection `card_turn_window_any`), hence associated local determinants of the same degree
(`window_det_associated`), and the same number of units (`chart_private_count_unit` and
`card_turn_window_unit`).  Hence the numbers of selected columns agree: this is the input `hrank` of
`chart_private_words` and `atMostTwoVary_of_inclusions`, stated for the word of the mate
(`chart_private_rank`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  PowerSeries

/-- **The ranks of the first and last private windows of the mate agree** (`hrank`).  For a proper
legal chart with ribbon outer, `p = w + 1 + L + 1`, `span D = M' + 1`, and a Schur-equal connected
mate `H`, the number of positions with `Y = 1` in the last private window of the closed word of `H`
equals the number in the first. -/
theorem chart_private_rank {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hw2 : χ.ω.width + 2 ≤ p) {L M' : ℕ}
    (hL : p = χ.ω.width + 1 + L + 1) (hM' : span χ.D = M' + 1)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ)) :
    ((Finset.range (L + 1)).filter fun x =>
        wordY PH.cells (χ.ω.width + 1 + M' * p + x) = 1).card =
      ((Finset.range (L + 1)).filter fun x => wordY PH.cells (χ.ω.width + 1 + x) = 1).card := by
  classical
  obtain ⟨hm, CH, IH, hH, h0H, hlH, hχ', hcnt⟩ :=
    chart_private_count hχ hF hD PF PH v hFeq hS hw2 e he hweak
  obtain ⟨hm', CH', IH', hH', -, -, -, hcntU⟩ :=
    chart_private_count_unit hχ hF hD PF PH v hFeq hS hw2 e he hweak
  obtain ⟨hC, hI⟩ := paddedInverse_lists_unique hH hH'
  subst hC
  subst hI
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  obtain ⟨hm0, hcutJ, hcutI⟩ := chart_cuts_all hχ hF hD PF PH v hFeq hS
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hMp : Prof.span PF = M' * p + p + χ.ω.width := by
    rw [hspanP, hM', Nat.add_mul, one_mul]
  have hw0 : χ.ω.width + 1 + (L + 1) ≤ Prof.span PF + 1 := by omega
  have hwM : χ.ω.width + 1 + M' * p + (L + 1) ≤ Prof.span PF + 1 := by omega
  have hbal : ∀ {d : ℕ}, IsCut (hm ▸ Prof.properPaddedInverse PH) d →
      ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < d →
        ((eH c : Fin (Prof.span PF + 1)) : ℕ) < d :=
    fun {d} hc c hcd => balanced_of_isCut heH hwH hH hc c hcd
  have hc0 : IsCut (hm ▸ Prof.properPaddedInverse PH) (χ.ω.width + 1) := by
    have := (hcutI 0 (by omega)).2.1
    simpa using this
  have hc0' : IsCut (hm ▸ Prof.properPaddedInverse PH) (χ.ω.width + 1 + (L + 1)) := by
    have := (hcutJ 1 (by omega)).2.1
    rwa [show 1 * p = χ.ω.width + 1 + (L + 1) by omega] at this
  have hcM : IsCut (hm ▸ Prof.properPaddedInverse PH) (χ.ω.width + 1 + M' * p) := by
    have := (hcutI M' (by omega)).2.1
    rwa [show M' * p + χ.ω.width + 1 = χ.ω.width + 1 + M' * p by ring] at this
  have hcM' : IsCut (hm ▸ Prof.properPaddedInverse PH) (χ.ω.width + 1 + M' * p + (L + 1)) := by
    have := (hcutJ (M' + 1) (by omega)).2.1
    rwa [show (M' + 1) * p = χ.ω.width + 1 + M' * p + (L + 1) by
      rw [hL, Nat.add_mul, one_mul]; omega] at this
  have hb1 := hbal hc0
  have hb2 := hbal hc0'
  have hb1' := hbal hcM
  have hb2' := hbal hcM'
  -- the counts of the first and the last window of the plus reading
  have hturn : ∀ q : Lambda, Prime q →
      ((startsColor (turnPair eH) q).filter fun t => χ.ω.width + 1 ≤ t ∧
          t < χ.ω.width + 1 + (L + 1)).card =
        ((startsColor eH q).filter fun t => χ.ω.width + 1 + M' * p ≤ t ∧
          t < χ.ω.width + 1 + M' * p + (L + 1)).card := by
    intro q hq
    have := card_turn_window_any heH hwH hq (x₀ := χ.ω.width + 1 + M' * p)
      (x₁ := χ.ω.width + 1 + M' * p + (L + 1)) (by omega) (by omega) hb1' hb2'
    rw [← this]
    congr 1
    · ext t
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, by omega⟩
  have hcountP : ∀ q : Lambda, Prime q →
      ((startsColor eH q).filter fun t => χ.ω.width + 1 ≤ t ∧
          t < χ.ω.width + 1 + (L + 1)).card =
        ((startsColor eH q).filter fun t => χ.ω.width + 1 + M' * p ≤ t ∧
          t < χ.ω.width + 1 + M' * p + (L + 1)).card := by
    intro q hq
    obtain ⟨n, -, hn2, hn3⟩ := hcnt eH heH hwH q hq
    have hfirst : ((startsColor eH q).filter fun t =>
        χ.ω.width + 1 ≤ t ∧ t < χ.ω.width + 1 + (L + 1)).card = n := by
      rw [← hn2]
      congr 1
      ext t
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by omega⟩
    rw [hfirst, ← hturn q hq, ← hn3]
    congr 1
    ext t
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by omega⟩
  have hcountU :
      ((startsColor eH 1).filter fun t => χ.ω.width + 1 ≤ t ∧
          t < χ.ω.width + 1 + (L + 1)).card =
        ((startsColor eH 1).filter fun t => χ.ω.width + 1 + M' * p ≤ t ∧
          t < χ.ω.width + 1 + M' * p + (L + 1)).card := by
    obtain ⟨n, -, hn2, hn3⟩ := hcntU eH heH hwH
    have hfirst : ((startsColor eH 1).filter fun t =>
        χ.ω.width + 1 ≤ t ∧ t < χ.ω.width + 1 + (L + 1)).card = n := by
      rw [← hn2]
      congr 1
      ext t
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by omega⟩
    have hturnU := card_turn_window_unit heH hwH (x₀ := χ.ω.width + 1 + M' * p)
      (x₁ := χ.ω.width + 1 + M' * p + (L + 1)) (by omega) (by omega) hb1' hb2'
    have hturnU' : ((startsColor (turnPair eH) 1).filter fun t => χ.ω.width + 1 ≤ t ∧
          t < χ.ω.width + 1 + (L + 1)).card =
        ((startsColor eH 1).filter fun t => χ.ω.width + 1 + M' * p ≤ t ∧
          t < χ.ω.width + 1 + M' * p + (L + 1)).card := by
      rw [← hturnU]
      congr 1
      ext t
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
    rw [hfirst, ← hturnU', ← hn3]
    congr 1
    ext t
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by omega⟩
  have hrankW : (winSel (χ.ω.width + 1 + M' * p) L hwM CH).card =
      (winSel (χ.ω.width + 1) L hw0 CH).card :=
    (winSel_card_eq_of_counts eH heH hwH hw0 hwM hb1 hb2 hb1' hb2' hcountP hcountU).symm
  -- the words
  have hcols : ∀ (a : ℕ) (hw : a + (L + 1) ≤ Prof.span PF + 1), 1 ≤ a → ∀ x : Fin (L + 1),
      x ∈ winSel a L hw CH ↔ wordY PH.cells (a + x) = 1 := by
    intro a hw ha x
    rw [mem_winSel_iff]
    have hk : a + (x : ℕ) < Prof.span PH + 1 := by rw [hm]; have := x.2; omega
    have := (isPaddedInverse_cast_lists hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
      (a + x) hk (by have := x.2; omega)).1
    have e1 : winEmb a L hw x = ⟨a + x, by have := x.2; omega⟩ := rfl
    rw [e1, ← this, Domino.mem_properCol_iff]
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by omega⟩
  have hcard : ∀ (a : ℕ) (hw : a + (L + 1) ≤ Prof.span PF + 1), 1 ≤ a →
      (winSel a L hw CH).card =
        ((Finset.range (L + 1)).filter fun x => wordY PH.cells (a + x) = 1).card := by
    intro a hw ha
    rw [← Finset.card_map Fin.valEmbedding]
    congr 1
    ext y
    simp only [Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, (hcols a hw ha x).mp hx⟩
    · rintro ⟨hy, h⟩
      exact ⟨⟨y, hy⟩, (hcols a hw ha ⟨y, hy⟩).mpr h, rfl⟩
  rw [← hcard _ hwM (by omega), ← hcard _ hw0 (by omega)]
  exact hrankW

/-- **The private words of the mate are stationary** (`lem:private-count`, second assertion), with the
rank input discharged by `chart_private_rank`. -/
theorem chart_private_words_of_rank {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hw2 : χ.ω.width + 2 ≤ p) {L M' : ℕ}
    (hL : p = χ.ω.width + 1 + L + 1) (hM' : span χ.D = M' + 1)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ)) :
    ∀ i < M', ∀ x ≤ L,
      wordX PH.cells (χ.ω.width + 1 + (i + 1) * p + x) =
          wordX PH.cells (χ.ω.width + 1 + i * p + x) ∧
        wordY PH.cells (χ.ω.width + 1 + (i + 1) * p + x) =
          wordY PH.cells (χ.ω.width + 1 + i * p + x) :=
  chart_private_words hχ hF hD PF PH v hFeq hS hw2 hL hM' e he hweak
    (chart_private_rank hχ hF hD PF PH v hFeq hS hw2 hL hM' e he hweak)

/-- **No private labeled residue of the mate varies**, with the rank input discharged. -/
theorem mate_private_not_varies_of_rank {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hw2 : χ.ω.width + 2 ≤ p) {L M' : ℕ}
    (hL : p = χ.ω.width + 1 + L + 1) (hM' : span χ.D = M' + 1)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ))
    (ℓ : Label) {r0 : ℕ} (hr1 : χ.ω.width + 1 ≤ r0) (hr2 : r0 < p) :
    ¬ DiagramVaries PH.cells p ℓ r0 :=
  mate_private_not_varies hχ hF hD PF PH v hFeq hS hw2 hL hM' e he hweak
    (chart_private_rank hχ hF hD PF PH v hFeq hS hw2 hL hM' e he hweak) ℓ hr1 hr2

/-- **At most two labeled residues of every connected mate vary, from the head inclusions alone.**
`atMostTwoVary_mate` with the rank input discharged by `chart_private_rank`. -/
theorem atMostTwoVary_mate_of_incl {F H : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ}
    (PF : Profile (r + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) (hw2 : χ.ω.width + 2 ≤ p)
    {L M' : ℕ} (hL : p = χ.ω.width + 1 + L + 1) (hM' : span χ.D = M' + 1)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ)) :
    ∃ (PH : Profile (r + 1)) (v' : ℤ × ℤ), H = translate v' PH.cells ∧
      ((∀ j, 1 ≤ j → j < M' + 1 →
        headSupp PH.cells p χ.ω.width j ⊆ headSupp PH.cells p χ.ω.width 0 ∧
          headSupp PH.cells p χ.ω.width (M' + 1) ⊆ headSupp PH.cells p χ.ω.width j) →
      (diagramVariesSet H p).card ≤ 2) := by
  obtain ⟨PH, v', hHeq, hPS⟩ := exists_mate_profile PF v hFeq hH hS
  refine ⟨PH, v', hHeq, fun hincl => ?_⟩
  rw [hHeq, diagramVariesSet_translate PH.isConnectedSkew_cells]
  exact atMostTwoVary_of_incl hχ hF hD PF PH v hFeq hPS hw2 hL hM' e he hweak
    (chart_private_rank hχ hF hD PF PH v hFeq hPS hw2 hL hM' e he hweak) hincl

end SkewRestorationClock.Ribbon.Homog
