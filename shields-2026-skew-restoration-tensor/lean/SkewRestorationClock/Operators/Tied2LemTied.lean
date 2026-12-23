/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2LemTied.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2ClosedC

/-!
# `lem:tied` for a ribbon chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "If both largest signatures are the same positive color of span `d`, the
internal support pairs are contained in the initial ones."

`lem_tied_chart_final` states the lemma for a proper legal chart `χ` of pitch `p` with ribbon outer, a source
`PF` (a translate of a diagram with chart `χ`), a Schur mate `PH` of the same span, and an internal head
`t`.  The hypotheses, in the paper's terms:

* `hd0 : 0 < d`: the color is positive of span `d`.
* `hsep : 2 d + 1 ≤ w`: the two end components `[0, d]`, `[w - d, w]` of the source neutral head are
  separate (the first sentence of the paper's proof).
* `hnosp`: no mate head at an internal site `1, …, M - 1` has a spanning component, in either reading.
* `hcutM`: both mate readings have a cut after the leading component at `t p + d + 1`.
* `hspanp`, `hspanm`: the largest signature of the mate at the head `t` is the component `[0, d]` of
  span `d`, in the plus reading and in the minus reading (`0` a column, `d` a row, no start inside).
* `hassoc`: the two largest signatures are the same color: the Schur functions of the two leading
  components of the window block of the mate at `t` are associate.

The conclusion is the inclusion of the window at `t` in the initial window, for the columns of the plus
reading and the rows of the turned reading, on a common padded-inverse board of the mate.  No further
hypothesis is used: the window bound `t p + w + 1 ≤ span + 1`, the heights of the source word, the equal
source windows at the internal heads, the first-row inclusions of `lem:include`, the nonzero corners at
`M - t`, the associate colors there and the trailing interval are derived
(`lem_tied_chart_closed_corner`).

Non-vacuity: a tied instance with `d = 1`, `w = 3`, `p = 4`, `M = 2` exists computationally
(`lean/_docs/lanes/Tied2/census_witness.py`); it has not been built in Lean.  A chart with `d > 0`
needs `w ≥ 2 d + 1 ≥ 3`, so the chart-figure inner with `w = 2` is not an instance.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **`lem:tied` for a ribbon chart.**  Hypotheses as in the paper; the window bounds are quantified
inside the hypotheses and the conclusion, where they hold. -/
theorem lem_tied_chart_final {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hsep : 2 * d + 1 ≤ χ.ω.width)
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
      ∀ hwfull : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1,
        (∀ x : Fin (χ.ω.width + 1), x ≠ 0 → x ∈ winSel (t * p) χ.ω.width hwfull CH →
          winEmb 0 χ.ω.width (by omega) x ∈ CH) ∧
        (∀ x : Fin (χ.ω.width + 1), x ≠ 0 →
          x ∈ winSel (t * p) χ.ω.width hwfull (IH.map Fin.revPerm.toEmbedding) →
          winEmb 0 χ.ω.width (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨hspanP, -⟩ := tied_chart_facts hchart hF' hD PF PH v hFeq hS hm ht1 ht hd0 hsep hnosp hcutM
  have htp : t * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht.le
  have hwfull : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by omega
  have hw0 : t * p + (d + 1) ≤ Prof.span PF + 1 := by omega
  obtain ⟨CH, IH, hH, h1, h2⟩ := lem_tied_chart_closed_corner hchart hF' hD PF PH v hFeq hS hm ht1 ht
    hd0 hsep hnosp hcutM hwfull (fun CH IH h => hspanp hw0 CH IH h)
    (fun CH IH h => hspanm hw0 CH IH h) hassoc
  exact ⟨CH, IH, hH, fun _ => ⟨h1, h2⟩⟩

end SkewRestorationClock.Operators
