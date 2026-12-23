/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2TwoSelIncl
import SkewRestorationClock.Operators.Tied2CapChart
import SkewRestorationClock.Operators.Tied2CapDerive
import SkewRestorationClock.Operators.Tied2HeadSel

/-!
# `OtherColorStartsPos` for a mate equal to the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `prop:admission`).  `capStarts_of_chart` is uniform in the color: every
prime color `s'` of span `d`, with no signature above `d` in either source read at the head `t`, has the
starts of the initial head equal to those of the neutral head at `t` except at the local position `0`, in
both readings.  With the equal neutral heads (`head_sel_eq`, `startsColor_shift_y`, valid for every color) the
start indicators of the head `t'` and of the initial head agree at `l != 0`, in both readings of the source
board: `otherPos_selfMate`, the input `OtherColorStartsPos` for the mate equal to the source.

For a mate different from the source the cap structure is not that of a chart; the missing ingredient is
the paired start sums of the mate at the positions `l >= 1` (see `lanes/Tied2/census_startsum.py`: they
equal those of the source for every color of span `>= 1` and every nonspanning mate in the census, and
differ at spanning heads), and then the choice of the reading.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem otherPos_selfMate {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ}
    (PF : Profile (r + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (Prof.properPaddedInverse PF) (t * p) (t * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CH IH)
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D) {d : ℕ}
    (hmax : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d' ∧
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d') (s : Lambda) :
    OtherColorStartsPos eF eH s p χ.ω.width (span χ.D) d := by
  classical
  intro t' ht1' ht' E hE hass hsrc l hl0 hl
  have hs := E.hirr.prime
  have hCS : ColorSpan E.s d := by
    rcases hsrc with h | h
    · have := colorSpan_of_pole heF hwF E h
      rwa [hE] at this
    · have := colorSpan_of_pole (turnPair_mono eF heF) (turnPair_weak eF hwF) E h
      rwa [hE] at this
  have hcap := capStarts_of_chart hχ hF' hD PF PF v hFeq rfl hF eF heF hwF ht1 ht hs hCS
    (fun d' h1 h2 => (hmax d' h1 h2).1) (fun d' h1 h2 => (hmax d' h1 h2).2)
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨hm', cutsF, cutsG, -, -⟩ := chart_cut_families hχ hF' hD PF PF v hFeq rfl
  have hneutral := source_heads_eq_of_nospan hχ hF' hD PF PF v hFeq rfl rfl hw0 hnosp
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  have h0F : (0 : Fin (Prof.span PF + 1)) ∉ CF := by rw [c1]; exact Prof.properPadded_zero_notMem PF
  have hlF : Fin.last (Prof.span PF) ∉ IF := by rw [c2]; exact Prof.properPadded_last_notMem PF
  obtain ⟨hF2, -, -⟩ := board_antiT hF h0F hlF
  have heT := turnPair_mono eF heF
  have hwT := turnPair_weak eF hwF
  have hjp : ∀ j, j ≤ span χ.D → ∃ j', j' ≤ span χ.D ∧ j * p = j' * p := fun j hj => ⟨j, hj, rfl⟩
  have hbd : ∀ i, i ≤ span χ.D → i * p ≤ span χ.D * p := fun i hi => Nat.mul_le_mul_right p hi
  have hwj : t' * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd t' ht'.le; omega
  have hwt : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by have := hbd t ht.le; omega
  obtain ⟨s1, s2, s3, s4⟩ := head_sel_eq PF hspanP (by omega) ht1' ht' ht1 ht hneutral hwj hwt
  have hNp : t' * p + l ∈ startsColor eF E.s ↔ t * p + l ∈ startsColor eF E.s :=
    startsColor_shift_y heF hwF hF hwj hwt (cutsF _ (hjp t' ht'.le)).1 (cutsF _ (hjp t' ht'.le)).2
      (cutsF _ (hjp t ht.le)).1 (cutsF _ (hjp t ht.le)).2 (by rw [c1]; exact s1)
      (by rw [c2]; exact s2) E.s hl
  have hNt : t' * p + l ∈ startsColor (turnPair eF) E.s ↔ t * p + l ∈ startsColor (turnPair eF) E.s :=
    startsColor_shift_y heT hwT hF2 hwj hwt (cutsG _ (hjp t' ht'.le)).1 (cutsG _ (hjp t' ht'.le)).2
      (cutsG _ (hjp t ht.le)).1 (cutsG _ (hjp t ht.le)).2 (by rw [c2]; exact s4)
      (by rw [c1]; exact s3) E.s hl
  have hCp : l ∈ startsColor eF E.s ↔ t * p + l ∈ startsColor eF E.s := by
    rw [hcap.1 l hl]; exact ⟨fun h => h.2, fun h => ⟨hl0, h⟩⟩
  have hCt : l ∈ startsColor (turnPair eF) E.s ↔ t * p + l ∈ startsColor (turnPair eF) E.s := by
    rw [hcap.2 l hl]; exact ⟨fun h => h.2, fun h => ⟨hl0, h⟩⟩
  -- the readings of `eH` have the flags of those of `eF`
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hF hH
  have hP : startsColor eF E.s = startsColor eH E.s :=
    startsColor_flags_eq rfl heF hwF heH hwH hs rfl
  have hT : startsColor (turnPair eF) E.s = startsColor (turnPair eH) E.s :=
    startsColor_flags_eq rfl heT hwT (turnPair_mono eH heH) (turnPair_weak eH hwH) hs
      (by rw [boardFlags_turn, boardFlags_turn]; rfl)
  rw [← hP, ← hT]
  constructor
  · simp only [startInd, zero_mul, zero_add]
    exact if_congr (hNp.trans hCp.symm) rfl rfl
  · simp only [startInd, zero_mul, zero_add]
    exact if_congr (hNt.trans hCt.symm) rfl rfl

end SkewRestorationClock.Operators
