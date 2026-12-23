/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SpanningIncl.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.SelInclWidthZero
import SkewRestorationClock.Operators.SpanHeadInclMinus
import SkewRestorationClock.Operators.ConjFromCorner
import SkewRestorationClock.Operators.HeadsPairChart
import SkewRestorationClock.Operators.Tied2SelInclWire

/-!
# `RibbonSelIncl` at a spanning head of a ribbon chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`, `prop:ribbon-outer`).

A nonzero corner of a head of the mate in one reading gives both inclusions at that index, by
`lem_span_head_incl` and `lem_span_head_incl_minus`.  At an internal head where both corners vanish
the inclusions are the content of `prop:spanning` (`RibbonZeroCornerIncl`); a source with a spanning
head can have such heads (the corner pairs along the heads need not repeat).  The chart data (pitch,
span, the heights `h1`, `h2` of a ribbon outer, the window bounds and the source inclusions) are
derived from the chart.

* `RibbonZeroCornerIncl`: the inclusions at an internal head with both mate corners zero, when
  another internal head spans.
* `ribbonSelInclSpanning_of_zeroCorner`: `RibbonSelInclSpanning` from `RibbonZeroCornerIncl`.
* `ribbonSelIncl_of_alternatives_zeroCorner`: `RibbonSelIncl` from `RibbonZeroCornerIncl` and
  `RibbonNonspanningInputs`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries Matrix

/-- **The inclusions at an internal head with both mate corners zero, when another internal head
spans**: for a proper legal ribbon chart of positive width and a mate profile, at an internal index
where the corners of the plain and the turned reading both vanish, both inclusions hold.  The two
readings at the window `i p` are those of `RibbonSelIncl`.  This is the content of `prop:spanning`
for a doubly nonspanning head of a source with a spanning head. -/
def RibbonZeroCornerIncl : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → IsRibbon χ.D →
    ∀ {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells →
    ∀ (PH : Profile (r + 1)), PF.schur = PH.schur → 0 < χ.ω.width →
    ∀ hm : Prof.span PH = Prof.span PF, ¬ NoSpanMate PF PH hm p χ.ω.width (span χ.D) →
      ∀ i, 1 ≤ i → i < span χ.D →
        blk (hm ▸ Prof.properPaddedInverse PH) (i * p) (i * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) = 0 →
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p) (i * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) = 0 →
        ∀ (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
          (hws : i * p + (χ.ω.width + 1) ≤ Prof.span PH + 1),
          Incl χ.ω.width (i * p) hw0 hws (Finset.univ.image (Prof.properCol PH))
            (Finset.univ.image (Prof.properRow PH)) ∧
          Incl χ.ω.width (i * p) hw0 hws
            ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
            ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding)

/-- **The chart data of the spanning alternative**: the pitch, the span of the source, the heights
at the head windows (all `1` for a ribbon outer), the window bounds and the source inclusions at
every internal window and its reflection. -/
theorem chart_span_data {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) :
    ∃ hwin : (∀ i, i < span χ.D → i * p + (χ.ω.width + 1) ≤ Prof.span PF + 1),
      1 ≤ p ∧ Prof.span PF = span χ.D * p + χ.ω.width ∧
      (∀ j, j < span χ.D → heightB PF.cells (j * p + χ.ω.width) = 1) ∧
      (∀ j, j < span χ.D → heightB PF.cells ((j + 1) * p - 1) = 1) ∧
      (∀ i, 1 ≤ i → ∀ hi : i < span χ.D, ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
        IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
        Incl χ.ω.width (i * p) (by have := hwin i hi; omega) (hwin i hi) CF IF ∧
        Incl χ.ω.width (Prof.span PF + 1 - (i * p + (χ.ω.width + 1)))
          (by have := hwin i hi; omega) (by have := hwin i hi; omega) CF IF ∧
        Incl χ.ω.width (i * p) (by have := hwin i hi; omega) (hwin i hi)
          (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) ∧
        Incl χ.ω.width (Prof.span PF + 1 - (i * p + (χ.ω.width + 1)))
          (by have := hwin i hi; omega) (by have := hwin i hi; omega)
          (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding)) := by
  classical
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, rfl⟩ := hF
    exact isConnectedSkew_translate t (hχ.1.2.2.2.isConnectedSkew_compose hχ.1.1)
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts hFc hχ.1 hF hχ.2 rfl hp hM hw hspanF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hhF : ∀ k, k ≤ Prof.span PF → heightB PF.cells k = heightB F k := by
    intro k hk
    rw [hFeq, heightB_translate PF.isConnectedSkew_cells v (by
      unfold Prof.span at hk; rw [Prof.span_cells]; exact hk)]
  have hjp : ∀ j, j < span χ.D → j * p + p ≤ span χ.D * p := fun j hj => by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    exact this
  have h1 : ∀ j, j < span χ.D → heightB PF.cells (j * p + χ.ω.width) = 1 := fun j hj => by
    obtain ⟨e1, -, -⟩ := hfacts j hj
    rw [hhF _ (by have := hjp j hj; omega), ← e1]
    exact hD.2 j hj
  have h2 : ∀ j, j < span χ.D → heightB PF.cells ((j + 1) * p - 1) = 1 := fun j hj => by
    obtain ⟨e1, e2, -⟩ := hfacts j hj
    rw [hhF _ (by have := hjp j hj; rw [Nat.add_mul, one_mul]; omega), ← e2, ← e1]
    exact hD.2 j hj
  have hwin : ∀ i, i < span χ.D → i * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := fun i hi => by
    have := hjp i hi; omega
  have hsrc := chart_source_incl hχ hF PF v hFeq
  have hrefl : ∀ i, 1 ≤ i → i < span χ.D →
      Prof.span PF + 1 - (i * p + (χ.ω.width + 1)) = (span χ.D - i) * p := fun i hi1 hi2 => by
    have : (span χ.D - i) * p + i * p = span χ.D * p := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hsrcIncl : ∀ i, 1 ≤ i → ∀ hi : i < span χ.D, ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl χ.ω.width (i * p) (by have := hwin i hi; omega) (hwin i hi) CF IF ∧
      Incl χ.ω.width (Prof.span PF + 1 - (i * p + (χ.ω.width + 1))) (by omega) (by omega) CF IF ∧
      Incl χ.ω.width (i * p) (by have := hwin i hi; omega) (hwin i hi)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) ∧
      Incl χ.ω.width (Prof.span PF + 1 - (i * p + (χ.ω.width + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) := by
    intro i hi1 hi CF IF hCI
    obtain ⟨a1, a2, a3, a4⟩ := hsrc CF IF hCI (i * p) ⟨i, hi1, hi, rfl⟩ (hwin i hi)
    have hr := hrefl i hi1 hi
    have hwr : (span χ.D - i) * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
      have := hwin (span χ.D - i) (by omega); omega
    obtain ⟨b1, b2, b3, b4⟩ := hsrc CF IF hCI ((span χ.D - i) * p)
      ⟨span χ.D - i, by omega, by omega, rfl⟩ hwr
    refine ⟨⟨a1, a2⟩, ?_, ⟨a3, a4⟩, ?_⟩
    · have key : ∀ (a : ℕ) (ha : a = (span χ.D - i) * p) (h1' : 0 + (χ.ω.width + 1) ≤
          Prof.span PF + 1) (h2' : a + (χ.ω.width + 1) ≤ Prof.span PF + 1),
          Incl χ.ω.width a h1' h2' CF IF := by
        intro a ha h1' h2'
        subst ha; exact ⟨b1, b2⟩
      exact key _ hr _ _
    · have key : ∀ (a : ℕ) (ha : a = (span χ.D - i) * p) (h1' : 0 + (χ.ω.width + 1) ≤
          Prof.span PF + 1) (h2' : a + (χ.ω.width + 1) ≤ Prof.span PF + 1),
          Incl χ.ω.width a h1' h2' (IF.map Fin.revPerm.toEmbedding)
            (CF.map Fin.revPerm.toEmbedding) := by
        intro a ha h1' h2'
        subst ha; exact ⟨b3, b4⟩
      exact key _ hr _ _
  exact ⟨hwin, by omega, hspanP, h1, h2, hsrcIncl⟩

/-- **A spanning head in the plain reading.**  When some internal head of the mate has a nonzero
corner in the plain or the turned reading, some internal head has a nonzero plain corner (a nonzero
turned corner at `t` is the plain corner at `M - t`). -/
theorem spanning_head_of_not_nosp {r : ℕ} (PF PH : Profile (r + 1))
    (hm : Prof.span PH = Prof.span PF) {p w M : ℕ} (hspanP : Prof.span PF = M * p + w)
    (hns : ¬ NoSpanMate PF PH hm p w M) :
    ∃ s₀, 1 ≤ s₀ ∧ s₀ < M ∧
      blk (hm ▸ Prof.properPaddedInverse PH) (s₀ * p) (s₀ * p) (w + 1) 0 (Fin.last w) ≠ 0 := by
  obtain ⟨t, ht1, ht2, hnt⟩ : ∃ t, 1 ≤ t ∧ t < M ∧
      ¬ (blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0
          (Fin.last w) = 0 ∧
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0
          (Fin.last w) = 0) := by
    by_contra hcon
    apply hns
    intro t ht1 ht2
    by_contra h
    exact hcon ⟨t, ht1, ht2, h⟩
  by_cases ha : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0
      (Fin.last w) = 0
  · refine ⟨M - t, by omega, by omega, ?_⟩
    have hmwa : (M - t) * p + (w + 1) + t * p = Prof.span PF + 1 := by
      have : (M - t) * p + t * p = M * p := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    rw [← corner_blk_antiT hmwa (hm ▸ Prof.properPaddedInverse PH)]
    intro h0
    exact hnt ⟨ha, h0⟩
  · exact ⟨t, ht1, ht2, ha⟩

/-- **`RibbonSelIncl` at positive width with a spanning internal head, from the inclusions at the
internal heads with both corners zero.** -/
theorem ribbonSelInclSpanning_of_zeroCorner (hzero : RibbonZeroCornerIncl) :
    RibbonSelInclSpanning := by
  classical
  intro F χ p hχ hF hD r PF v hFeq PH hS M' hM' hw0 hwpos hm hns
  obtain ⟨hwin, hp1, hspanP, h1, h2, hsrcIncl⟩ := chart_span_data hχ hF hD PF v hFeq
  obtain ⟨s₀, hs1, hs2, hcor⟩ := spanning_head_of_not_nosp PF PH hm hspanP hns
  obtain ⟨hconjF, hconjH⟩ := conj_of_corner PF PH hS hm hwpos (hwin s₀ hs2) hcor
  have hper : ∀ i, 1 ≤ i → i < span χ.D →
      ∀ hws : i * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width (i * p) hw0 hws (Finset.univ.image (Prof.properCol PH))
          (Finset.univ.image (Prof.properRow PH)) ∧
        Incl χ.ω.width (i * p) hw0 hws
          ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding) := by
    intro i hi1 hi2 hws
    by_cases hc : blk (hm ▸ Prof.properPaddedInverse PH) (i * p) (i * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ≠ 0 ∨
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p) (i * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ≠ 0
    · obtain ⟨CH, IH, hH, i1, i3⟩ : ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
          IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH
            IH ∧
          Incl χ.ω.width (i * p) (by have := hwin i hi2; omega) (hwin i hi2) CH IH ∧
          Incl χ.ω.width (i * p) (by have := hwin i hi2; omega) (hwin i hi2)
            (IH.map Fin.revPerm.toEmbedding) (CH.map Fin.revPerm.toEmbedding) := by
        rcases hc with hc | hc
        · obtain ⟨CH, IH, hH, i1, i3, -⟩ := lem_span_head_incl PF PH hS (by omega) hspanP h1 h2 hi1
            hi2 hm hwpos (hwin i hi2) hconjF hconjH hc (hsrcIncl i hi1 hi2)
          exact ⟨CH, IH, hH, i1, i3⟩
        · obtain ⟨CH, IH, hH, i1, i3, -⟩ := lem_span_head_incl_minus PF PH hS (by omega) hspanP h1
            h2 hi1 hi2 hm hwpos (hwin i hi2) hconjF hconjH hc (hsrcIncl i hi1 hi2)
          exact ⟨CH, IH, hH, i1, i3⟩
      obtain ⟨hc', hi'⟩ := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
      have hwi := hwin i hi2
      exact ⟨incl_of_natSet_eq (by omega) hwi hw0 hws hc' hi' i1,
        incl_of_natSet_eq (by omega) hwi hw0 hws (natSet_map_rev_congr hm.symm _ _ hi')
          (natSet_map_rev_congr hm.symm _ _ hc') i3⟩
    · push Not at hc
      exact hzero F χ p hχ hF hD PF v hFeq PH hS hwpos hm hns i hi1 hi2 hc.1 hc.2 hw0 hws
  refine ⟨fun j hj1 hjM hws => (hper j hj1 (by omega) hws).1,
    fun j hj1 hjM hws => (hper (M' + 1 - j) (by omega) (by omega) hws).2⟩

/-- **`RibbonSelIncl` from the zero-corner inclusions and the nonspanning inputs.** -/
theorem ribbonSelIncl_of_alternatives_zeroCorner (hzero : RibbonZeroCornerIncl)
    (hin : RibbonNonspanningInputs) : RibbonSelIncl :=
  ribbonSelIncl_of_alternatives ribbonSelInclWidthZero (ribbonSelInclSpanning_of_zeroCorner hzero)
    hin

end SkewRestorationClock.Domino
