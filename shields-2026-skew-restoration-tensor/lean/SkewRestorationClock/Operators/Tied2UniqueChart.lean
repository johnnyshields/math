/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2UniqueChart.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2UniqueCaps
import SkewRestorationClock.Operators.Tied2UniqueIncl
import SkewRestorationClock.Operators.Tied2CapDerive
import SkewRestorationClock.Operators.Tied2SelInclWire

/-!
# The unique-end branch: the inclusions at every internal window of the chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`): "For distinct top signatures \(D e_w\) indeed starts at \(c\) by the reflected first
signatures at the opposite index.  Thus `lem:unique-end`, `lem:lower-entry`, `lem:include` give the
result."

`incl_all_of_largestOnce` puts together, for a largest signature occurring once at one internal head
of a proper legal chart with ribbon outer: `unique_end_loss_of_caps` (equal start indicators of the
color `s` of the signature along the heads, except the terminal copy), and at each internal window
`incl_of_unique_end_window` (`lem:enter`, `lem:unique-end`, `lem:lower-entry`, `lem:include`).

`UniqueCaps` is derived (`uniqueCaps_of_data`) from the orientation `t p ∉ startsColor eF s` of the source
(the plain neutral head does not start the color at its local position `0`).  Inputs of the conclusion,
none derived here: that orientation and the orientation of the loss path of the mate;
`hoth`, the equality of the start indicators of the head and of the initial head at the colors of
span `d` other than `s` (the paper's "apply this to each singly occurring signature"; the colors of
span `d` that do not occur are not treated); `UniqueLastColumn`, the order of the last column of
`D = B^+ - B^-` ("`D e_w` starts at `c` by the reflected first signatures at the opposite index").

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix Finset

/-- The start indicator of a window head is the indicator of the board's start set. -/
theorem head_start_eq_startInd {m w a i p : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hw : a + (w + 1) ≤ m + 1)
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) {s : Lambda} (hs : Irreducible s)
    (ha : a = i * p) {l : ℕ} (hl : l ≤ w) :
    (HeadBoard.ofWindow he hweak hL hw hc1 hc2).start s l = startInd (startsColor e s) p i l := by
  rw [HeadBoard.start_eq_ite _ s (SC := startsColor e s) (a := a)
    (ofWindow_start he hweak hL hw hc1 hc2 hs) hl]
  unfold startInd
  rw [ha]

/-- Associate colors have the same start set. -/
theorem startsColor_congr_assoc {m : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I) {s s' : Lambda}
    (h : Associated s' s) : startsColor e s' = startsColor e s := by
  unfold startsColor
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun _ => ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-- Equal start indicators along the edges `i → i + 1`, `i < t ≤ M - 1`, at a position other than the
terminal one. -/
theorem startInd_chain {SC : Finset ℕ} {p M w c : ℕ}
    (hloss : ∀ i < M, ∀ l ∈ Finset.range (w + 1), ¬ (i = M - 1 ∧ l = c) →
      startInd SC p (i + 1) l = startInd SC p i l)
    {t : ℕ} (ht : t < M) {l : ℕ} (hl : l ≤ w) : startInd SC p t l = startInd SC p 0 l := by
  induction t with
  | zero => rfl
  | succ n ih =>
    have h := hloss n (by omega) l (Finset.mem_range.mpr (by omega)) (by omega)
    rw [h]; exact ih (by omega)

/-- **The order of the last column of `D = B^+ - B^-` at the window `s`** for a largest signature of span
`d`: the first-row entry at `d` is nonzero and `D e_w` has order exactly `w - d` (the reflected first
signatures at the opposite index). -/
def UniqueLastColumn {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (w s d : ℕ) : Prop :=
  ∀ hd : d ≤ w,
    (blk (projOp m L jtSeries) s s (w + 1) 0 -
      blk (projOp m (antiT L) jtSeries) s s (w + 1) 0) ⟨d, by omega⟩ ≠ 0 ∧
    (∀ i : Fin (w + 1), (i : ℕ) < w - d →
      (blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m (antiT L) jtSeries) s s (w + 1))
        i (Fin.last w) = 0) ∧
    (blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m (antiT L) jtSeries) s s (w + 1))
      ⟨w - d, by omega⟩ (Fin.last w) ≠ 0

/-- **The inclusions at every internal window for a largest signature occurring once.** -/
theorem incl_all_of_largestOnce {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hLO : LargestOnce (Prof.properPaddedInverse PF) (antiT (Prof.properPaddedInverse PF)) (t * p)
      χ.ω.width) :
    ∃ (s : Lambda) (d : ℕ), Prime s ∧ 0 < d ∧ d ≤ χ.ω.width ∧ ColorSpan s d ∧
      (t * p ∉ startsColor eF s →
        χ.ω.width - d ∈ startsColor eH s →
        (∀ t', 1 ≤ t' → t' < span χ.D → ∀ E : PoleExp, (E.b : ℕ) = d → ¬ Associated E.s s →
          ∀ l, l ≤ χ.ω.width →
            startInd (startsColor eH E.s) p t' l = startInd (startsColor eH E.s) p 0 l) →
        (∀ t', 1 ≤ t' → t' < span χ.D →
          UniqueLastColumn (hm ▸ Prof.properPaddedInverse PH) χ.ω.width (t' * p) d) →
        ∀ t', 1 ≤ t' → t' < span χ.D →
          ∀ hws : t' * p + (χ.ω.width + 1) ≤ Prof.span PF + 1,
            Incl χ.ω.width (t' * p) (by omega) hws CH IH ∧
              Incl χ.ω.width (t' * p) (by omega) hws (IH.map Fin.revPerm.toEmbedding)
                (CH.map Fin.revPerm.toEmbedding)) := by
  classical
  obtain ⟨s, d, hprime, hd0, hdw, hCS, hrowS, hmaxD, hsrc0D, himp⟩ := unique_end_loss_of_caps hχ hF' hD PF PH v
    hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH hwH ht1 ht hLO
  refine ⟨s, d, hprime, hd0, hdw, hCS, fun hor hown hoth hlast t' ht1' ht' hws => ?_⟩
  have hcaps := uniqueCaps_of_data hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF eF heF hwF ht1 ht hprime
    hd0 hCS hrowS hmaxD hsrc0D hor
  have hloss := himp hcaps hown
  obtain ⟨hmM, hp1, hM, h0Fset, hχc⟩ := chart_loss_data hχ hF' PF PH v hFeq hS hm
  obtain ⟨hm', cutsF, cutsG, cutsH, cutsK⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨e1, e2⟩ := padded_sel_unique hF hF0
  subst e1 e2
  obtain ⟨e3, e4⟩ := padded_sel_unique hH hH0
  subst e3 e4
  have hincl := chart_source_incl hχ hF' PF v hFeq _ _ hF
  have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span PF →
      ∃ D : DerL, IsVariation D (Prof.span PF) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    exists_variation (Prof.span PF)
  have hz : ∀ (L : Matrix (Fin (Prof.span PF + 1)) (Fin (Prof.span PF + 1)) LambdaField),
      (∀ t, (∃ j, j ≤ span χ.D ∧ t = j * p) → IsCut L t ∧ IsCut L (t + (χ.ω.width + 1))) →
      IsCut L (χ.ω.width + 1) := fun L h => by simpa using (h 0 ⟨0, by omega, by simp⟩).2
  have hj : ∃ j', j' ≤ span χ.D ∧ t' * p = j' * p := ⟨t', ht'.le, rfl⟩
  have hpos : 1 ≤ t' * p := Nat.mul_pos (by omega) (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := hincl (t' * p) ⟨t', ht1', ht', rfl⟩ hws
  have hH0' := hz _ cutsH
  have mr := mate_row0_vanish (d := d) heH hwH hH h0H0 hlH0 heF hwF hF h0F0 hlF0 hχc hws hpos
    (cutsH _ hj).1 (cutsH _ hj).2 (cutsK _ hj).1 (cutsK _ hj).2 (cutsF _ hj).1 (cutsF _ hj).2
    (cutsG _ hj).1 (cutsG _ hj).2 (hz _ cutsH) (hz _ cutsK) (hz _ cutsF) (hz _ cutsG) hvar
    (fun y hy => (hrowS _ ⟨t', ht1', ht', rfl⟩ y hy).1)
    (fun y hy => (hrowS _ ⟨t', ht1', ht', rfl⟩ y hy).2)
  have hl := hlast t' ht1' ht'
  obtain ⟨hrd, hD0, hD1⟩ := hl hdw
  refine incl_of_unique_end_window heH hwH hH h0H0 hlH0 hF h0F0 hlF0 hχc hws
    (cutsF _ hj).1 (cutsF _ hj).2 (hz _ cutsF) (cutsG _ hj).1 (cutsG _ hj).2 (hz _ cutsG)
    (cutsH _ hj).1 (cutsH _ hj).2 (hz _ cutsH) (cutsK _ hj).1 (cutsK _ hj).2 (hz _ cutsK)
    a1 a2 a3 a4 hpos hvar hd0 hdw mr.1 mr.2 ?_ hrd hD0 hD1
  intro E hE l
  by_cases hlw : l ≤ χ.ω.width
  · have hirr := E.hirr
    rw [head_start_eq_startInd heH hwH hH _ (cutsH _ hj).1 (cutsH _ hj).2 hirr rfl hlw,
      head_start_eq_startInd (i := 0) (p := p) heH hwH hH _ (isCut_zero _)
        (by simpa using hH0') hirr (by simp) hlw]
    by_cases hass : Associated E.s s
    · rw [startsColor_congr_assoc eH hass]
      exact startInd_chain hloss ht' hlw
    · exact hoth t' ht1' ht' E hE hass l hlw
  · replace hlw := Nat.lt_of_not_le hlw
    rw [HeadBoard.start_eq_zero _ _ hlw, HeadBoard.start_eq_zero _ _ hlw]

/-- **The unique-end branch of `RibbonSelIncl`** at one internal head: a largest signature of positive
span occurs just once in the pair, and no internal head of the mate spans.  The conclusion is the
inclusion of the initial selection in the selection of every internal head, in the plain reading and
in the reflected reading, conditional on `UniqueCaps`, the orientation of the loss path, `hoth` and
`UniqueLastColumn` (`incl_all_of_largestOnce`). -/
theorem ribbonSelIncl_largestOnce_branch {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    {M' : ℕ} (hM' : span χ.D = M' + 1) (hwz : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hLO : LargestOnce (Prof.properPaddedInverse PF) (antiT (Prof.properPaddedInverse PF)) (t * p)
      χ.ω.width) :
    ∃ (s : Lambda) (d : ℕ), Prime s ∧ 0 < d ∧ d ≤ χ.ω.width ∧ ColorSpan s d ∧
      (t * p ∉ startsColor eF s →
        χ.ω.width - d ∈ startsColor eH s →
        (∀ t', 1 ≤ t' → t' < span χ.D → ∀ E : PoleExp, (E.b : ℕ) = d → ¬ Associated E.s s →
          ∀ l, l ≤ χ.ω.width →
            startInd (startsColor eH E.s) p t' l = startInd (startsColor eH E.s) p 0 l) →
        (∀ t', 1 ≤ t' → t' < span χ.D →
          UniqueLastColumn (hm ▸ Prof.properPaddedInverse PH) χ.ω.width (t' * p) d) →
        (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
            Incl χ.ω.width (j * p) hwz hws (Finset.univ.image (Prof.properCol PH))
              (Finset.univ.image (Prof.properRow PH))) ∧
          (∀ j, 1 ≤ j → j < M' + 1 →
            ∀ hws : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
            Incl χ.ω.width ((M' + 1 - j) * p) hwz hws
              ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
              ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding))) := by
  obtain ⟨s, d, hprime, hd0, hdw, hCS, himp⟩ := incl_all_of_largestOnce hχ hF' hD PF PH v hFeq hS hm
    hw0 hnosp hF hH eF eH heF hwF heH hwH ht1 ht hLO
  refine ⟨s, d, hprime, hd0, hdw, hCS, fun hc ho hot hl => ?_⟩
  have hall := himp hc ho hot hl
  obtain ⟨hc', hi'⟩ := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
  refine ⟨fun j hj1 hjM hws => ?_, fun j hj1 hjM hws => ?_⟩
  · exact incl_of_natSet_eq (by omega) (by omega) hwz hws hc' hi'
      (hall j hj1 (by omega) (by omega)).1
  · exact incl_of_natSet_eq (by omega) (by omega) hwz hws
      (natSet_map_rev_congr hm.symm _ _ hi') (natSet_map_rev_congr hm.symm _ _ hc')
      (hall (M' + 1 - j) (by omega) (by omega) (by omega)).2

end SkewRestorationClock.Operators
