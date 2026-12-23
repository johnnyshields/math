/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ThinBranchA.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.ThinHeights
import SkewRestorationClock.Windows.BordersWinThinMate
import SkewRestorationClock.Windows.BordersWinEnterSpanning
import SkewRestorationClock.Operators.SpanHeadInclLocal
import SkewRestorationClock.Operators.SpanHeadInclMinusLocal
import SkewRestorationClock.Operators.ConjFromCorner
import SkewRestorationClock.Operators.ChartFamilies

/-!
# The deviation at a thin head with nonzero source corners

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:span-head`, `lem:include`) at the thin heads of a nonribbon outer.

* `headLower_of_corner`: at a head `t` with the six local heights, if the corner of the mate board
  or of its turn at `t p` is nonzero, both deviations of `lem:enter` are lower triangular at `t p`
  (`lem_span_head_incl_local` for the plain corner, `lem_span_head_incl_minus_local` for the turned
  one).
* `enterLower_of_corners`: one of the two source corners at `t p` nonzero gives one of the two
  mate corners nonzero (`corner_pair_of_cuts`: the mate corners are those of the source in some
  order), hence `EnterDeviationLower` of the mate at `t p` in the plain reading and at `(M - t) p`
  in the turned reading.
* `chart_hsrcIncl`: the four source inclusions at an internal head of any chart, from
  `chart_source_incl`.
* `thinLower_of_source_corners`: `enterLower_of_corners` on a proper legal chart at a thin head,
  the six heights from `Grid.thin_heights`.  The only hypothesis beyond the chart is that one of the
  two source corners at the head is nonzero (the nonzero-corner case).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Words Matrix

/-- **The four source inclusions at an internal head of a chart** (any chart, ribbon or not), in
the shape of `hsrcIncl` of `lem_span_head_incl_local`. -/
theorem chart_hsrcIncl {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) {t : ℕ} (ht1 : 1 ≤ t) (htM : t < span χ.D)
    (hspan : Prof.span PF = span χ.D * p + χ.ω.width)
    (hw : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1) :
    ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl χ.ω.width (t * p) (by omega) hw CF IF ∧
      Incl χ.ω.width (Prof.span PF + 1 - (t * p + (χ.ω.width + 1))) (by omega) (by omega) CF IF ∧
      Incl χ.ω.width (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl χ.ω.width (Prof.span PF + 1 - (t * p + (χ.ω.width + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) := by
  intro CF IF hsel
  have key := fun (s : ℕ) (hs : ∃ i, 1 ≤ i ∧ i < span χ.D ∧ s = i * p)
      (hws : s + (χ.ω.width + 1) ≤ Prof.span PF + 1) =>
    chart_source_incl hχ hF PF v hFeq CF IF hsel s hs hws
  have a := incl_pair_of_inclAt (by omega) hw (key (t * p) ⟨t, ht1, htM, rfl⟩ hw)
  have e : Prof.span PF + 1 - (t * p + (χ.ω.width + 1)) = (span χ.D - t) * p := by
    have : (span χ.D - t) * p + t * p = span χ.D * p := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hb : (span χ.D - t) * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by omega
  have b := incl_pair_of_inclAt (by omega) hb
    (key ((span χ.D - t) * p) ⟨span χ.D - t, by omega, by omega, rfl⟩ hb)
  refine ⟨a.1, ?_, a.2, ?_⟩
  · simp only [e]; exact b.1
  · simp only [e]; exact b.2

/-- **Both deviations of the mate at a head, from one nonzero mate corner.**  The corner of the
mate board at `t p` or the corner of its turn is nonzero (`lem_span_head_incl_local` for the plain
corner, `lem_span_head_incl_minus_local` for the turned one). -/
theorem headLower_of_corner {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {M p w t : ℕ} (hp : 1 ≤ p)
    (hspan : Prof.span PF = M * p + w)
    (hA : heightB PF.cells w = 1) (hB : heightB PF.cells (M * p - 1) = 1)
    (hC : heightB PF.cells (t * p - 1) = 1) (hD : heightB PF.cells (t * p + w) = 1)
    (hE : heightB PF.cells ((M - t) * p + w) = 1)
    (hF : heightB PF.cells ((M - t) * p - 1) = 1)
    (ht1 : 1 ≤ t) (htM : t < M) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    {a' : ℕ} (hmw : t * p + (w + 1) + a' = Prof.span PF + 1)
    (hcd : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0 ∨
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0)
    (hsrc : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (t * p) (by omega) hw CF IF ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding)) :
    EnterDeviationLower (m := Prof.span PF) (w := w) (s := t * p)
        (hm ▸ Prof.properPaddedInverse PH) ∧
      EnterDeviationLower (m := Prof.span PF) (w := w) (s := t * p)
        (antiT (hm ▸ Prof.properPaddedInverse PH)) := by
  classical
  rcases hcd with hc | hc
  · obtain ⟨hconjF, hconjH⟩ := conj_of_corner PF PH hS hm hw0 hw hc
    obtain ⟨CH, IH, -, -, -, e1, e2⟩ := lem_span_head_incl_local PF PH hS hp hspan hA hB hC hD hE
      hF ht1 htM hm hw0 hw hconjF hconjH hc hsrc
    exact ⟨enterDeviationLower_of_spanning e1, enterDeviationLower_of_spanning e2⟩
  · have hw' : a' + (w + 1) ≤ Prof.span PF + 1 := by omega
    have hc2 : blk (hm ▸ Prof.properPaddedInverse PH) a' a' (w + 1) 0 (Fin.last w) ≠ 0 := by
      have e := corner_blk_antiT (w := w) (a := a') (a' := t * p)
        (by omega : a' + (w + 1) + t * p = Prof.span PF + 1)
        (hm ▸ Prof.properPaddedInverse PH : Matrix (Fin (Prof.span PF + 1))
          (Fin (Prof.span PF + 1)) LambdaField)
      rw [← e]
      exact hc
    obtain ⟨hconjF, hconjH⟩ := conj_of_corner PF PH hS hm hw0 hw' hc2
    obtain ⟨CH, IH, -, -, -, e1, e2⟩ := lem_span_head_incl_minus_local PF PH hS hp hspan hA hB hC
      hD hE hF ht1 htM hm hw0 hw hconjF hconjH hc hsrc
    exact ⟨enterDeviationLower_of_spanning e1, enterDeviationLower_of_spanning e2⟩

/-- **`EnterDeviationLower` of the mate at a head with a nonzero source corner**, from the six
local heights of the source word at the head `t`: the deviation of the plain board at `t p` and
of the turned board at `(M - t) p`.  One of the two source corners at `t p` is nonzero. -/
theorem enterLower_of_corners {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w t : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (hA : heightB PF.cells w = 1) (hB : heightB PF.cells (M * p - 1) = 1)
    (hC : heightB PF.cells (t * p - 1) = 1) (hD : heightB PF.cells (t * p + w) = 1)
    (hE : heightB PF.cells ((M - t) * p + w) = 1)
    (hF : heightB PF.cells ((M - t) * p - 1) = 1)
    (ht1 : 1 ≤ t) (htM : t < M) (hw0 : 0 < w)
    (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hw' : (M - t) * p + (w + 1) ≤ Prof.span PF + 1)
    (hxy : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0 ∨
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0)
    (hsrc : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (t * p) (by omega) hw CF IF ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding))
    (hsrc' : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w ((M - t) * p) (by omega) hw' CF IF ∧
      Incl w (Prof.span PF + 1 - ((M - t) * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w ((M - t) * p) (by omega) hw' (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - ((M - t) * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding)) :
    EnterDeviationLower (m := Prof.span PH) (w := w) (s := t * p)
        (Prof.properPaddedInverse PH) ∧
      EnterDeviationLower (m := Prof.span PH) (w := w) (s := (M - t) * p)
        (antiT (Prof.properPaddedInverse PH)) := by
  classical
  obtain ⟨hm, ⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ :=
    head_cuts_of_local_heights PF PH hS hp hspan htM (fun _ => hC) hD (fun _ => hE) hF
  have hmw : t * p + (w + 1) + (M - t) * p = Prof.span PF + 1 := by
    have : (M - t) * p + t * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    omega
  have hcd : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0 ∨
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0
        (Fin.last w) ≠ 0 := by
    rcases corner_pair_of_cuts PF PH hS hm (a := t * p) (w := w) hw0 hw cF cF' cFa cFa' cH cH'
      cHa cHa' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hxy with h | h
      · exact Or.inl (h1 ▸ h)
      · exact Or.inr (h2 ▸ h)
    · rcases hxy with h | h
      · exact Or.inr (h1 ▸ h)
      · exact Or.inl (h2 ▸ h)
  have hcd' : blk (hm ▸ Prof.properPaddedInverse PH) ((M - t) * p) ((M - t) * p) (w + 1) 0
      (Fin.last w) ≠ 0 ∨
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) ((M - t) * p) ((M - t) * p) (w + 1) 0
        (Fin.last w) ≠ 0 := by
    have e1 := corner_blk_antiT (w := w) (a := (M - t) * p) (a' := t * p) (by omega)
      (hm ▸ Prof.properPaddedInverse PH)
    have e2 := corner_blk_antiT (w := w) (a := t * p) (a' := (M - t) * p) hmw
      (hm ▸ Prof.properPaddedInverse PH)
    rw [e2]
    rw [← e1]
    exact hcd.symm
  have hMt : M - (M - t) = t := by omega
  have h1 := headLower_of_corner PF PH hS hm hp hspan hA hB hC hD hE hF ht1 htM hw0 hw hmw hcd
    hsrc
  have h2 := headLower_of_corner PF PH hS hm (t := M - t) hp hspan hA hB hF hE
    (by rw [hMt]; exact hD) (by rw [hMt]; exact hC) (by omega) (by omega) hw0 hw'
    (a' := t * p) (by omega) hcd' hsrc'
  exact ⟨enterDeviationLower_cast hm _ h1.1, enterDeviationLower_cast_antiT hm _ h2.2⟩

/-- **`EnterDeviationLower` of the mate at a thin head of a chart with nonzero source corners.**
The six heights are those of `Grid.thin_heights`; the source inclusions are those of
`chart_hsrcIncl`.  The hypothesis `hxy` (one of the two source corners at the head is nonzero)
is the nonzero-corner case; with both zero the mate corners vanish as well. -/
theorem thinLower_of_source_corners {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {n r' : ℕ} (PF : Profile (n + 1))
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M' : ℕ} (hM' : span χ.D = M' + 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt χ.D j) (hw0 : 0 < χ.ω.width)
    (hxy : blk (Prof.properPaddedInverse PF) (j * p) (j * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) ≠ 0 ∨
      blk (antiT (Prof.properPaddedInverse PF)) (j * p) (j * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) ≠ 0) :
    EnterDeviationLower (m := Prof.span PH) (w := χ.ω.width) (s := j * p)
        (Prof.properPaddedInverse PH) ∧
      EnterDeviationLower (m := Prof.span PH) (w := χ.ω.width) (s := (M' + 1 - j) * p)
        (antiT (Prof.properPaddedInverse PH)) := by
  obtain ⟨hsp, hA, hB, hC, hD, hE, hF'⟩ := thin_heights hχ hF PF v hFeq hM' hj1 hjM hth
  obtain ⟨-, -, -, hp2, -⟩ := hχ.span_data hF
  have hmul : ∀ k, k + 1 ≤ M' + 1 → k * p + p ≤ (M' + 1) * p := fun k hk => by
    have := Nat.mul_le_mul_right p hk
    rwa [Nat.add_mul, one_mul] at this
  have hw : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
    have := hmul j (by omega)
    omega
  have hw' : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
    have := hmul (M' + 1 - j) (by omega)
    omega
  have hspD : Prof.span PF = span χ.D * p + χ.ω.width := by rw [hsp, hM']
  have s1 := chart_hsrcIncl hχ hF PF v hFeq hj1 (by omega) hspD hw
  have s2 := chart_hsrcIncl hχ hF PF v hFeq (t := M' + 1 - j) (by omega) (by omega) hspD
    hw'
  exact enterLower_of_corners PF PH hS (M := M' + 1) (by omega) hsp hA hB hC hD hE hF' hj1 hjM
    hw0 hw hw' hxy s1 s2

/-- **Instance (non-vacuity witness)**: the chart `(rowFive, thinOuter)` at the thin head `1`, for
every Schur mate `PH` of the composite: all hypotheses of `thinLower_of_source_corners` hold. -/
theorem thinParent_thinLower_of_source_corners {PH : Profile 3}
    (hS : thinParentProfile.schur = PH.schur) :
    EnterDeviationLower (m := Prof.span PH) (w := (Chart.mk thinOuter rowFive).ω.width)
        (s := 1 * 4) (Prof.properPaddedInverse PH) ∧
      EnterDeviationLower (m := Prof.span PH) (w := (Chart.mk thinOuter rowFive).ω.width)
        (s := (4 + 1 - 1) * 4) (antiT (Prof.properPaddedInverse PH)) :=
  thinLower_of_source_corners (F := (Chart.mk thinOuter rowFive).parent)
    (χ := Chart.mk thinOuter rowFive) (p := 4)
    ⟨⟨thinOuter_connected, by decide +kernel, by decide +kernel, rowFive_legal⟩, rowFive_period⟩
    ⟨0, SkewGluing.translate_zero.symm⟩ thinParentProfile (0, -12) thinParent_eq PH hS
    (M' := 4) thinOuter_span (j := 1) le_rfl (by norm_num) thinOuter_thinAt (by decide)
    (Or.inl thinParent_corner_one)

end SkewRestorationClock.Domino
