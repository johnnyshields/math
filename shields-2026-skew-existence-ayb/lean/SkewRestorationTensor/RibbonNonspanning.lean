/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RibbonNonspanning.lean (cited tensor)
import SkewRestorationTensor.RibbonHeadSupport
import SkewRestorationTensor.RibbonPrivateLength
import SkewRestorationClock.Operators.Tied2AltFinal

/-!
# Head inclusions of a ribbon mate with no spanning internal head

Formalizes `lem:ribbon`, the case "no head spans" (largest span through the paired first row,
entering identities above it, unique largest factor, reflected last-column order, tied positive
ends with a stationary middle), for every positive overlap width.  The inclusions are the copied
`SkewRestorationClock.Operators.ribbonSelInclNonspanning` (`Incl` of each internal head in the
initial head and of the terminal head in each internal head, in the plus and the turned reading),
transported to the directed support inequalities of `ribbon_mate_two_slots_of_head_inclusions`.

The hypothesis `hns` is the vanishing of the spanning corner of the mate's principal block at every
internal head, in both readings (`NoSpanMate`); it is the complement of the spanning case.  A
single-row parent has no nonzero word inside its span and needs no hypothesis.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino

/-- A single-row diagram satisfies the head inequality at every position of the span. -/
theorem head_support_of_single_row {B : Diagram} (hB : IsConnectedSkew B)
    (h0 : (cellProfile B).1 = 0) {p w : ℕ} (hw : w < p) (hp : p ≤ span B) :
    ∀ l k, k ≤ span B → k % p ≤ w →
      support (wordX B) (wordY B) l k ≤ support (wordX B) (wordY B) l (k % p) := by
  intro l k hk hr
  have hrp := Nat.mod_lt k (by omega : 0 < p)
  have hbin := support_binary hB (by omega : k % p ≤ span B) l
  have hbink := support_binary hB hk l
  by_cases hk0 : k = 0
  · subst hk0; simp
  by_cases hks : k = span B
  · subst hks
    cases l <;> simp only [support, wordX_span hB, wordY_span hB] <;> rcases hbin with h | h <;>
      simp only [support] at h <;> omega
  have hz := words_zero_of_single_row hB h0 (by omega : 0 < k) (by omega : k < span B)
  by_cases hr0 : k % p = 0
  · cases l <;> simp only [support, hz.1, hz.2, hr0, wordX_zero, wordY_zero] <;> omega
  · have hz' := words_zero_of_single_row hB h0 (by omega : 0 < k % p) (by omega : k % p < span B)
    cases l <;> simp only [support, hz.1, hz.2, hz'.1, hz'.2] <;> omega

/-- **Both head inequalities of a ribbon mate with no spanning internal head**, at every positive
overlap width: the plus reading and the turned reading, the form consumed by
`ribbon_mate_two_slots_of_head_inclusions`.  The input `hns` says that, for the profiles of the
parent and of the mate, the spanning corner of the mate's principal block vanishes at every
internal head in both readings. -/
theorem ribbon_mate_head_inclusions_of_nonspanning {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) (hw : 0 < χ.ω.width)
    (hns : ∀ {r : ℕ} (PF PH : Profile (r + 1)) (v v' : ℤ × ℤ), F = translate v PF.cells →
      H = translate v' PH.cells → ∀ hm : Prof.span PH = Prof.span PF,
        NoSpanMate PF PH hm p χ.ω.width (span χ.D)) :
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
  have hsp : span P.cells = span PH.cells :=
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
  have sel := ribbonSelInclNonspanning F χ p hχ' hch hD P v hv' PH hPS hM' hw0 hw hm
    (hns P PH v v' hv' hHeq hm)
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

/-- **Two slots for a ribbon mate with no spanning internal head**, at every positive overlap width
and every private length. -/
theorem ribbon_mate_two_slots_of_nonspanning {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) (hw : 0 < χ.ω.width)
    (hns : ∀ {r : ℕ} (PF PH : Profile (r + 1)) (v v' : ℤ × ℤ), F = translate v PF.cells →
      H = translate v' PH.cells → ∀ hm : Prof.span PH = Prof.span PF,
        NoSpanMate PF PH hm p χ.ω.width (span χ.D)) :
    (diagramVariesSet H p).card ≤ 2 := by
  obtain ⟨head, headR⟩ := ribbon_mate_head_inclusions_of_nonspanning hF hH hS hχ hch hp ribbon hw
    hns
  exact ribbon_mate_two_slots_of_head_inclusions hF hH hS hχ hch hp ribbon head headR

/-- **Head inequalities from the two cases.**  At positive overlap width, if the spanning case
(some internal head of the mate has a nonzero spanning corner in some reading) supplies the two head
inequalities, they hold for every mate.  The nonspanning case is
`ribbon_mate_head_inclusions_of_nonspanning`; the spanning case is the hypothesis `hsp`. -/
theorem ribbon_mate_head_inclusions_of_cases {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) (hw : 0 < χ.ω.width)
    (hsp : (¬ ∀ {r : ℕ} (PF PH : Profile (r + 1)) (v v' : ℤ × ℤ), F = translate v PF.cells →
        H = translate v' PH.cells → ∀ hm : Prof.span PH = Prof.span PF,
          NoSpanMate PF PH hm p χ.ω.width (span χ.D)) →
      (∀ l k, k ≤ span H → k % p ≤ χ.ω.width →
        support (wordX H) (wordY H) l k ≤ support (wordX H) (wordY H) l (k % p)) ∧
      (∀ l k, k ≤ span (rotate H) → k % p ≤ χ.ω.width →
        support (wordX (rotate H)) (wordY (rotate H)) l k ≤
          support (wordX (rotate H)) (wordY (rotate H)) l (k % p))) :
    (∀ l k, k ≤ span H → k % p ≤ χ.ω.width →
      support (wordX H) (wordY H) l k ≤ support (wordX H) (wordY H) l (k % p)) ∧
    (∀ l k, k ≤ span (rotate H) → k % p ≤ χ.ω.width →
      support (wordX (rotate H)) (wordY (rotate H)) l k ≤
        support (wordX (rotate H)) (wordY (rotate H)) l (k % p)) := by
  by_cases hns : ∀ {r : ℕ} (PF PH : Profile (r + 1)) (v v' : ℤ × ℤ), F = translate v PF.cells →
      H = translate v' PH.cells → ∀ hm : Prof.span PH = Prof.span PF,
        NoSpanMate PF PH hm p χ.ω.width (span χ.D)
  · exact ribbon_mate_head_inclusions_of_nonspanning hF hH hS hχ hch hp ribbon hw hns
  · exact hsp hns

end SkewRestorationTensor
