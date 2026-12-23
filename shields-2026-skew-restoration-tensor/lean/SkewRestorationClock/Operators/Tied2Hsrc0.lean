/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2Hsrc0.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2HeadSel
import SkewRestorationClock.Operators.ChartLoss

/-!
# `hsrc0` of `lem:unique-end` from a largest signature occurring once

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "If a largest signature occurs just once in the pair" and the hypothesis
`hsrc0` of `unique_end_loss_chart_span`: at every internal source head the two readings have one start of
the color at local position `0` in total.

`startsColor_zero_shift`: two cut windows of one board with equal local selections have a start of a color at
the window start together or not (`startsColor_window_shift`).  `hsrc0_of_largestOnce`: if a largest signature
occurs just once at one internal head of a chart with no spanning internal head (`LargestOnce` of the plain
and turned proper boards of the source), there is a prime color `s` of span `d` (`ColorSpan s d`) with
exactly one start at local position `0` of every internal head, in the two readings together: the one-head
statement (`exactly_one_start`) transfers along the whole windows of the neutral internal heads
(`head_sel_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- A start of a color at the start of a cut window depends only on the selections of the window. -/
theorem startsColor_zero_shift {m w a a' : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hw : a + (w + 1) ≤ m + 1)
    (hw' : a' + (w + 1) ≤ m + 1) (hca : IsCut L a) (hcaw : IsCut L (a + (w + 1)))
    (hca' : IsCut L a') (hcaw' : IsCut L (a' + (w + 1)))
    (hC : winSel a w hw C = winSel a' w hw' C) (hI : winSel a w hw I = winSel a' w hw' I)
    (s : Lambda) : a ∈ startsColor e s ↔ a' ∈ startsColor e s := by
  have hb1 := balanced_of_isCut he hweak hL hca
  have hb2 := balanced_of_isCut he hweak hL hcaw
  have hb1' := balanced_of_isCut he hweak hL hca'
  have hb2' := balanced_of_isCut he hweak hL hcaw'
  have hwin := hwin_of_balanced hweak hb1 hb2
  have hwin' := hwin_of_balanced hweak hb1' hb2'
  have := startsColor_window_shift hw hw' he he hwin hb1 hb2 hwin' hb1' hb2' hC hI s 0 (by omega)
  simpa using this

/-- **A largest signature occurring once at one internal head gives `hsrc0` at every internal head.** -/
theorem hsrc0_at {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (eF : CF ≃ IF)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    {d : ℕ} (hd0 : 0 < d)
    (hcar : ReadSig (Prof.properPaddedInverse PF) (t * p) d ∨
      ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d)
    (hnot : ¬ (ReadSig (Prof.properPaddedInverse PF) (t * p) d ∧
      ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d ∧
      blk (Prof.properPaddedInverse PF) (t * p) (t * p) (d + 1) 0 (Fin.last d) =
        blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (d + 1) 0 (Fin.last d))) :
    ∃ s : Lambda, Prime s ∧ ColorSpan s d ∧
      ∀ j, 1 ≤ j → j < span χ.D →
        startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1 := by
  classical
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hneutral := source_heads_eq_of_nospan hχ hF' hD PF PH v hFeq hS hm hw0 hnosp
  obtain ⟨hm', cutsF, cutsG, -, -⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨e1, e2⟩ := padded_sel_unique hF hF0
  subst e1 e2
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  obtain ⟨hF', -, -⟩ := board_antiT hF h0F0 hlF0
  have heT := turnPair_mono eF heF
  have hwT := turnPair_weak eF hwF
  have hjp : ∀ j, j ≤ span χ.D → ∃ j', j' ≤ span χ.D ∧ j * p = j' * p := fun j hj => ⟨j, hj, rfl⟩
  obtain ⟨s, hprime, hCS, hone⟩ := exactly_one_start_at heF hwF heT hwT hF hF' hd0
    (cutsF _ (hjp t ht.le)).1 (cutsG _ (hjp t ht.le)).1 hcar hnot
  refine ⟨s, hprime, hCS, fun j hj1 hjM => ?_⟩
  have hbd : ∀ i, i ≤ span χ.D → i * p ≤ span χ.D * p := fun i hi => Nat.mul_le_mul_right p hi
  have hwj : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd j hjM.le; omega
  have hwt : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd t ht.le; omega
  obtain ⟨s1, s2, s3, s4⟩ := head_sel_eq PF hspanP (by omega) hj1 hjM ht1 ht hneutral hwj hwt
  have hplain : j * p ∈ startsColor eF s ↔ t * p ∈ startsColor eF s :=
    startsColor_zero_shift heF hwF hF hwj hwt (cutsF _ (hjp j hjM.le)).1 (cutsF _ (hjp j hjM.le)).2
      (cutsF _ (hjp t ht.le)).1 (cutsF _ (hjp t ht.le)).2 (by rw [c1]; exact s1) (by rw [c2]; exact s2) s
  have hturn : j * p ∈ startsColor (turnPair eF) s ↔ t * p ∈ startsColor (turnPair eF) s :=
    startsColor_zero_shift heT hwT hF' hwj hwt (cutsG _ (hjp j hjM.le)).1 (cutsG _ (hjp j hjM.le)).2
      (cutsG _ (hjp t ht.le)).1 (cutsG _ (hjp t ht.le)).2 (by rw [c2]; exact s4) (by rw [c1]; exact s3) s
  unfold startInd
  simp only [add_zero]
  rcases hone with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos (hplain.mpr h1), if_neg (fun h => h2 (hturn.mp h))]; norm_num
  · rw [if_neg (fun h => h1 (hplain.mp h)), if_pos (hturn.mpr h2)]; norm_num


/-- **A largest signature occurring once at one internal head gives `hsrc0` at every internal head.** -/
theorem hsrc0_of_largestOnce {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (eF : CF ≃ IF)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hLO : LargestOnce (Prof.properPaddedInverse PF) (antiT (Prof.properPaddedInverse PF)) (t * p)
      χ.ω.width) :
    ∃ (s : Lambda) (d : ℕ), Prime s ∧ 0 < d ∧ ColorSpan s d ∧
      ∀ j, 1 ≤ j → j < span χ.D →
        startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1 := by
  obtain ⟨d, hd0, hdw, hcar, -, hnot⟩ := hLO
  obtain ⟨s, h1, h2, h3⟩ := hsrc0_at hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF eF heF hwF ht1 ht hd0
    hcar hnot
  exact ⟨s, d, h1, hd0, h2, h3⟩

end SkewRestorationClock.Operators
