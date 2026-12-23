/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsBothDelta.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Operators.HeadsBothChartWrap

/-!
# `lem:neighbors`, third case, with the hypothesis `δ_s ≠ 0` on the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case; the lemma assumes `δ_s ≠ 0`).

The signed difference `δ_s = λ_s^+ - λ_s^-` of the actual corners of the mate at the head `s` is
nonzero exactly when one of the two corners is nonzero.  The corners of the two readings of the
source
are the same unordered pair (`mate_corner_pair`), so exactly one read of the source spans as well
(`one_read_spans_source`, the converse of `one_read_spans`).  `neighbors_both_blocks_of_chart_delta`
is
`neighbors_both_blocks_of_chart` with the hypothesis on the source replaced by this one on the mate.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **Exactly one read of the source spans at the window `a`** when exactly one read of the mate
does. -/
theorem one_read_spans_source {m a w : ℕ} (hw0 : 0 < w) (hw : a + (w + 1) ≤ m + 1)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : (0 : Fin (m + 1)) ∉ CF) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (hlF : Fin.last m ∉ IF) (hlH : Fin.last m ∉ IH)
    (hK : kOp LF (unitU m LF jtSeries) (unitU m (antiT LF) jtSeries) +
        kOp (antiT LF) (unitU m (antiT LF) jtSeries) (unitU m LF jtSeries) =
      kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) +
        kOp (antiT LH) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries))
    (cF : IsCut LF a) (cF' : IsCut LF (a + (w + 1))) (cFa : IsCut (antiT LF) a)
    (cFa' : IsCut (antiT LF) (a + (w + 1)))
    (cH : IsCut LH a) (cH' : IsCut LH (a + (w + 1))) (cHa : IsCut (antiT LH) a)
    (cHa' : IsCut (antiT LH) (a + (w + 1)))
    (hone : (blk LH a a (w + 1) 0 (Fin.last w) = 0 ∧
        blk (antiT LH) a a (w + 1) 0 (Fin.last w) ≠ 0) ∨
      (blk LH a a (w + 1) 0 (Fin.last w) ≠ 0 ∧ blk (antiT LH) a a (w + 1) 0 (Fin.last w) = 0)) :
    (blk LF a a (w + 1) 0 (Fin.last w) = 0 ∧ blk (antiT LF) a a (w + 1) 0 (Fin.last w) ≠ 0) ∨
      (blk LF a a (w + 1) 0 (Fin.last w) ≠ 0 ∧ blk (antiT LF) a a (w + 1) 0 (Fin.last w) = 0) := by
  have h := mate_corner_pair hw0 hw hF hH h0F h0H hlF hlH hK cF cF' cFa cFa' cH cH' cHa cHa'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact one_read_spans_of_pair (Or.inl ⟨h1.symm, h2.symm⟩) hone
  · exact one_read_spans_of_pair (Or.inr ⟨h2.symm, h1.symm⟩) hone

/-- **The third case of `lem:neighbors` from a chart, with `δ_s ≠ 0` on the mate**: exactly one of
the
two mate corners at the window `s p` is nonzero. -/
theorem neighbors_both_blocks_of_chart_delta {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s + 1 < span χ.D)
    (zj : blk (hm ▸ Prof.properPaddedInverse PH) (1 * p) (1 * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0)
    (zj' : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (1 * p) (1 * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0)
    (zk : blk (hm ▸ Prof.properPaddedInverse PH) ((s + 1) * p) ((s + 1) * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0)
    (zk' : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) ((s + 1) * p) ((s + 1) * p)
      (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0)
    (hdelta : (blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) = 0 ∧
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ≠ 0) ∨
      (blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ≠ 0 ∧
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) = 0)) :
    BothBlocksConcl PF PH hm p χ.ω.width s := by
  obtain ⟨CF, IF, CH, IH, hFb, hHb, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨hm', ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := chart_head_cuts hχ hF hD PF PH v hFeq hS
    (i := s) (by omega)
  have hone := one_read_spans_source hw0 (by
      obtain ⟨hspanP, -, -, -, -⟩ := chart_loss_data hχ hF PF PH v hFeq hS hm
      have : s * p ≤ span χ.D * p := Nat.mul_le_mul_right p (by omega)
      omega) hFb hHb h0F h0H hlF hlH hK a1 a2 a3 a4 b1 b2 b3 b4 hdelta
  exact neighbors_both_blocks_of_chart hχ hF hD PF PH v hFeq hS hm hw0 hs1 hs2 zj zj' zk zk' hone

/-- `neighbors_both_blocks_of_chart_delta` with the width named: the corners are read at a numeral
`w`
with `χ.ω.width = w`. -/
theorem neighbors_both_blocks_of_chart_delta_width {F : Diagram} {χ : Chart} {p w : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hwd : χ.ω.width = w)
    (hw0 : 0 < w) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s + 1 < span χ.D)
    (zj : blk (hm ▸ Prof.properPaddedInverse PH) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0)
    (zj' : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (1 * p) (1 * p) (w + 1) 0
      (Fin.last w) = 0)
    (zk : blk (hm ▸ Prof.properPaddedInverse PH) ((s + 1) * p) ((s + 1) * p) (w + 1) 0
      (Fin.last w) = 0)
    (zk' : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) ((s + 1) * p) ((s + 1) * p)
      (w + 1) 0 (Fin.last w) = 0)
    (hdelta : (blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (w + 1) 0 (Fin.last w) = 0 ∧
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (w + 1) 0
          (Fin.last w) ≠ 0) ∨
      (blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (w + 1) 0 (Fin.last w) ≠ 0 ∧
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (w + 1) 0
          (Fin.last w) = 0)) :
    BothBlocksConcl PF PH hm p w s := by
  subst hwd
  exact neighbors_both_blocks_of_chart_delta hχ hF hD PF PH v hFeq hS hm hw0 hs1 hs2 zj zj' zk zk'
    hdelta

end SkewRestorationClock.Operators
