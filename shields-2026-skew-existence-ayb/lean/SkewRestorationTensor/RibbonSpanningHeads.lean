/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RibbonSpanningHeads.lean (cited tensor)
import SkewRestorationTensor.RibbonSpanDichotomy
import SkewRestorationClock.Domino.SpanningIncl
import SkewRestorationClock.Domino.SplitRestWeak
import SkewRestorationClock.Domino.PaperNeighbors

/-!
# Head inclusions of a ribbon mate with a spanning internal head

Formalizes `lem:ribbon`, the spanning case: some internal pair of the source has a spanning member,
a nonzero corner `(0, w)` of the actual head in the plus or the turned reading.  The inclusions are
the copied `SkewRestorationClock.Domino.ribbonSelInclSpanning_of_zeroCorner` applied to
`ribbonZeroCornerIncl_of_splitIdsW ribbonSplitIdsW_final` (`Incl` of each internal head in the
initial head and of the terminal head in each internal head, in the plus and the turned reading),
transported to the directed support inequalities of `ribbon_mate_two_slots_of_head_inclusions`.

The hypothesis `hsp` is the existence of an internal head of the source whose actual head has a
nonzero spanning corner in one of the two readings; the corners of the source and of the mate form
the same unordered pair at each internal head (`ribbon_mate_internal_corner_unordered`), so the mate
does not satisfy `NoSpanMate`.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino

/-- **The spanning case of `lem:ribbon` for the selections of the mate**, unconditional. -/
theorem ribbonSelInclSpanning_proved : RibbonSelInclSpanning :=
  ribbonSelInclSpanning_of_zeroCorner (ribbonZeroCornerIncl_of_splitIdsW ribbonSplitIdsW_final)

/-- **Both head inequalities of a ribbon mate when some internal source pair has a spanning
member**, at every positive overlap width: the plus reading and the turned reading, the form
consumed by `ribbon_mate_two_slots_of_head_inclusions`.  A spanning member is a nonzero corner
`(0, w)` of `ribbonActualHead` of the source or of its half-turn at an internal head. -/
theorem ribbon_mate_head_inclusions_of_spanning {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) (hw : 0 < χ.ω.width)
    (hsp : ∃ t, 1 ≤ t ∧ t < span χ.D ∧
        (ribbonActualHead (cellProfile F).2 p χ.ω.width t 0 (Fin.last χ.ω.width) ≠ 0 ∨
          ribbonActualHead (cellProfile (rotate F)).2 p χ.ω.width t 0 (Fin.last χ.ω.width) ≠ 0)) :
    (∀ l k, k ≤ span H → k % p ≤ χ.ω.width →
      support (wordX H) (wordY H) l k ≤ support (wordX H) (wordY H) l (k % p)) ∧
    (∀ l k, k ≤ span (rotate H) → k % p ≤ χ.ω.width →
      support (wordX (rotate H)) (wordY (rotate H)) l k ≤
        support (wordX (rotate H)) (wordY (rotate H)) l (k % p)) := by
  classical
  have hn := chart_numerics hp.symm hχ
  have hwp : χ.ω.width < p := hn.2.2.2.1
  have hM : 2 ≤ span χ.D := hn.2.2.1
  have hspanH : span H = span χ.D * p + χ.ω.width :=
    (span_eq_of_cellSchur_eq hF hH hS).symm.trans
      (chart_numerics_of_isChartOf hp.symm hχ hch).1
  by_cases hrows : (cellProfile F).1 = 0
  · have hH0 : (cellProfile H).1 = 0 :=
      (cellProfile_fst_eq_of_cellSchur_eq hH hF hS.symm).trans hrows
    have hle : p ≤ span H := by
      have := Nat.mul_le_mul_right p (show 1 ≤ span χ.D by omega)
      omega
    refine ⟨head_support_of_single_row hH hH0 hwp hle, ?_⟩
    have hR0 : (cellProfile (rotate H)).1 = 0 := by rw [cellProfile_rotate hH]; exact hH0
    exact head_support_of_single_row (isConnectedSkew_rotate hH) hR0 hwp
      (by rw [span_rotate]; exact hle)
  have hχ' : IsProperLegalOfPitch χ p := ⟨hχ, hp⟩
  have hD : IsRibbon χ.D := ⟨hχ.1, fun k hk => ribbon k hk⟩
  obtain ⟨v, hv⟩ := hF.exists_translate_cells
  revert hv hrows
  generalize cellProfile F = c
  obtain ⟨n, P⟩ := c
  intro hrows hv
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by change n ≠ 0 at hrows; omega⟩
  have hv' : F = translate v P.cells := hv
  obtain ⟨PH, v', hHeq, hPS⟩ := exists_mate_profile P v hv' hH hS.symm
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  have hspanP : Prof.span P = span χ.D * p + χ.ω.width := by
    have h1 : Prof.span P = span P.cells := by
      unfold Prof.span; exact (Prof.span_cells (P := P)).symm
    rw [h1, ← SkewGluing.span_translate (D := P.cells) v, ← hv']
    exact (chart_numerics_of_isChartOf hp.symm hχ hch).1
  have hsp' : span P.cells = span PH.cells :=
    span_eq_of_cellSchur_eq P.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hPS)
  have hNP : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    have h1 := Prof.span_cells (P := P)
    have h2 := Prof.span_cells (P := PH)
    unfold Prof.span at hspanP ⊢
    rw [hM'] at hspanP
    omega
  have hm : Prof.span PH = Prof.span P := by rw [hNP, ← hM', ← hspanP]
  have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by
    have : 0 ≤ (M' + 1) * p := Nat.zero_le _
    omega
  have hS' : P.schur = PH.schur := hPS
  have hcH : cellProfile H = ⟨r + 1, PH⟩ := cellProfile_of_eq_translate hHeq
  have hcR : cellProfile (rotate H) = ⟨r + 1, PH.rotate⟩ := by
    rw [cellProfile_rotate hH, hcH]
  have hnot : ¬ NoSpanMate P PH hm p χ.ω.width (span χ.D) := by
    intro hns
    have hall := (noSpanMate_iff_corners hχ' hch hD P PH v hv' hS' hm).1 hns
    obtain ⟨t, h1, h2, hne⟩ := hsp
    obtain ⟨hz1, hz2⟩ := hall t h1 h2
    have hu := ribbon_mate_internal_corner_unordered hF hH hS hχ hch hp ribbon hw t (by omega) h2
    dsimp only at hu
    rw [hcH, hcR] at hu
    rcases hu with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rcases hne with hne | hne
      · exact hne (e1.trans hz1)
      · exact hne (e2.trans hz2)
    · rcases hne with hne | hne
      · exact hne (e1.trans hz2)
      · exact hne (e2.trans hz1)
  have sel := ribbonSelInclSpanning_proved F χ p hχ' hch hD P v hv' PH hPS hM' hw0 hw hm hnot
  have hincl := Ribbon.headSupp_incl_of_sel PH (by omega) PH.isConnectedSkew_cells hNP hw0
    sel.1 sel.2
  have tx : ∀ k, wordX H k = wordX PH.cells k := fun k => by
    rw [hHeq]; exact SkewRestorationClock.Operators.wordX_translate v' PH.isConnectedSkew_cells k
  have ty : ∀ k, wordY H k = wordY PH.cells k := fun k => by
    rw [hHeq]; exact SkewRestorationClock.Operators.wordY_translate v' PH.isConnectedSkew_cells k
  have hhead : ∀ j, headSupp H p χ.ω.width j = headSupp PH.cells p χ.ω.width j := fun j => by
    have hX : wordX H = wordX PH.cells := funext tx
    have hY : wordY H = wordY PH.cells := funext ty
    unfold headSupp
    rw [hX, hY]
  have hspanH' : span H = (M' + 1) * p + χ.ω.width := by rw [← hM']; exact hspanH
  apply head_support_of_headSupp hH hwp (by omega) hspanH'
  intro j h1 h2
  rw [hhead, hhead, hhead]
  exact hincl j h1 h2

/-- **The statement of the spanning half of `lem:ribbon`** in the form consumed by
`ribbon_mate_head_inclusions`: the hypothesis `hsp` there is this implication. -/
theorem ribbon_spanning_head_inclusions {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) (hw : 0 < χ.ω.width) :
    (∃ t, 1 ≤ t ∧ t < span χ.D ∧
        (ribbonActualHead (cellProfile F).2 p χ.ω.width t 0 (Fin.last χ.ω.width) ≠ 0 ∨
          ribbonActualHead (cellProfile (rotate F)).2 p χ.ω.width t 0 (Fin.last χ.ω.width) ≠ 0)) →
      (∀ l k, k ≤ span H → k % p ≤ χ.ω.width →
        support (wordX H) (wordY H) l k ≤ support (wordX H) (wordY H) l (k % p)) ∧
      (∀ l k, k ≤ span (rotate H) → k % p ≤ χ.ω.width →
        support (wordX (rotate H)) (wordY (rotate H)) l k ≤
          support (wordX (rotate H)) (wordY (rotate H)) l (k % p)) :=
  fun hsp => ribbon_mate_head_inclusions_of_spanning hF hH hS hχ hch hp ribbon hw hsp

/-- **The two head inequalities of a ribbon mate at positive overlap width**, in both cases of the
dichotomy: nonspanning by the copied `ribbonSelInclNonspanning`, spanning by
`ribbonSelInclSpanning_proved`. -/
theorem ribbon_mate_head_inclusions_all {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) (hw : 0 < χ.ω.width) :
    (∀ l k, k ≤ span H → k % p ≤ χ.ω.width →
      support (wordX H) (wordY H) l k ≤ support (wordX H) (wordY H) l (k % p)) ∧
    (∀ l k, k ≤ span (rotate H) → k % p ≤ χ.ω.width →
      support (wordX (rotate H)) (wordY (rotate H)) l k ≤
        support (wordX (rotate H)) (wordY (rotate H)) l (k % p)) :=
  ribbon_mate_head_inclusions hF hH hS hχ hch hp ribbon hw
    (ribbon_spanning_head_inclusions hF hH hS hχ hch hp ribbon hw)

end SkewRestorationTensor
