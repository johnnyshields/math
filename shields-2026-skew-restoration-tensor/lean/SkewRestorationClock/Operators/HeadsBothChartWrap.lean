/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsBothChartWrap.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Operators.HeadsBothChart
import SkewRestorationClock.Operators.ChartFamilies
import SkewRestorationClock.Operators.Tied2Conj
import SkewRestorationClock.Operators.TiedMateCuts
import SkewRestorationClock.Operators.ConjFromCorner
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# `lem:neighbors`, third case, from a proper legal chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case, tex lines 423 to 427).

For a proper legal chart `χ` of pitch `p` and width `w` of a diagram `F` whose outer `D` is a ribbon
of length `M`, and a connected mate `H` of `F`, the heights `H(j p + w) = H((j + 1) p - 1) = 1`, the
span `M p + w`, the window bounds and the source inclusions of `lem:include` at every internal
window
are consequences of the chart (`chart_facts`, `chart_loss_data`, `chart_source_incl`).  The two
conjugate diagrams are nondegenerate when the source has a nonzero corner at a window
(`conjN_pos_of_source_corner`).  `neighbors_both_blocks_of_chart` is
`neighbors_both_blocks_chart` with these hypotheses discharged: it takes the chart, the end corners
of
the mate and the one-spanning-read hypothesis.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **Nondegenerate conjugates from a nonzero source corner.**  If one of the two source reads has a
nonzero corner at the window `[a, a + w]`, neither `conjN PF` nor `conjN PH` vanishes. -/
theorem conjN_pos_of_source_corner {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {a w : ℕ} (hw0 : 0 < w)
    (hw : a + (w + 1) ≤ Prof.span PF + 1)
    (hne : blk (Prof.properPaddedInverse PF) a a (w + 1) 0 (Fin.last w) ≠ 0 ∨
      blk (antiT (Prof.properPaddedInverse PF)) a a (w + 1) 0 (Fin.last w) ≠ 0) :
    (∃ s, conjN PF = s + 1) ∧ (∃ s, conjN PH = s + 1) := by
  have hq1 : 1 ≤ a + w := by omega
  have hq : a + w ≤ Prof.span PF := by omega
  have key : heightB PF.cells (a + w - 1) = 1 → heightB PF.cells (Prof.span PF - (a + w)) = 1 →
      False := fun e1 e2 => by
    obtain ⟨c1, c2⟩ := mate_cuts_of_balanced PF (rfl : Prof.span PF = Prof.span PF) hq1 hq e1 e2
    rcases hne with h | h
    · exact h (corner_zero_of_cut hw0 hw c1)
    · exact h (corner_zero_of_cut hw0 hw c2)
  refine ⟨?_, ?_⟩
  · cases hc : conjN PF with
    | succ s => exact ⟨s, rfl⟩
    | zero =>
      exact (key (heightB_eq_one_of_conjN_zero PF hc (by omega))
        (heightB_eq_one_of_conjN_zero PF hc (by omega))).elim
  · cases hc : conjN PH with
    | succ s => exact ⟨s, rfl⟩
    | zero =>
      obtain ⟨c1, c2⟩ := mate_cuts_of_balanced PH hm hq1 hq
        (heightB_eq_one_of_conjN_zero PH hc (by omega))
        (heightB_eq_one_of_conjN_zero PH hc (by omega))
      obtain ⟨e1, e2⟩ := source_heights_of_mate_cuts PF PH hS hm hq1 hq c1 c2
      exact (key e1 e2).elim

theorem Incl_congr {m w b b' : ℕ} (h : b = b') (hw0 : 0 + (w + 1) ≤ m + 1) (hb : b + (w + 1) ≤ m +
    1)
    (hb' : b' + (w + 1) ≤ m + 1) {C I : Finset (Fin (m + 1))} (H : Incl w b hw0 hb C I) :
    Incl w b' hw0 hb' C I := by
  subst h; exact H

/-- **The heights of the chart's diagram at every head are one** (ribbon outer). -/
theorem chart_heads_one {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) :
    (∀ j, j < span χ.D → heightB PF.cells (j * p + χ.ω.width) = 1) ∧
    (∀ j, j < span χ.D → heightB PF.cells ((j + 1) * p - 1) = 1) := by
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
  constructor
  · intro j hj
    obtain ⟨e1, -, -⟩ := hfacts j hj
    rw [hhF _ (by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ span χ.D by omega)
      nlinarith), ← e1]
    exact hD.2 j hj
  · intro j hj
    obtain ⟨e1, e2, -⟩ := hfacts j hj
    rw [hhF _ (by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ span χ.D by omega)
      omega), ← e2, ← e1]
    exact hD.2 j hj

/-- **The third case of `lem:neighbors` from a chart.**  Let `χ` be a proper legal chart of pitch
`p`
and width `w > 0` of `F = translate v PF.cells` with ribbon outer `D` of length `M`, `PH` a profile
with
the same Schur function, `s` with `1 ≤ s` and `s + 1 < M`.  If both mate reads have corner zero at
the
windows `p` and `(s + 1) p`, and exactly one source read has a nonzero corner at `s p`, then the
mate's
plain projection blocks at the two end windows are equal, or its turned ones are. -/
theorem neighbors_both_blocks_of_chart {F : Diagram} {χ : Chart} {p : ℕ}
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
    (hone : (blk (Prof.properPaddedInverse PF) (s * p) (s * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) (s * p) (s * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ≠ 0) ∨
      (blk (Prof.properPaddedInverse PF) (s * p) (s * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ≠ 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) (s * p) (s * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) = 0)) :
    BothBlocksConcl PF PH hm p χ.ω.width s := by
  obtain ⟨hspanP, hp, hM2, -, -⟩ := chart_loss_data hχ hF PF PH v hFeq hS hm
  obtain ⟨h1, h2⟩ := chart_heads_one hχ hF hD PF v hFeq
  have hwin : ∀ i, i < span χ.D → i * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
    intro i hi
    have : i * p ≤ span χ.D * p := Nat.mul_le_mul_right p hi.le
    omega
  have hconj := conjN_pos_of_source_corner PF PH hS hm hw0 (a := s * p) (hwin s (by omega))
    (by
      rcases hone with ⟨-, h⟩ | ⟨h, -⟩
      · exact Or.inr h
      · exact Or.inl h)
  have hI := chart_source_incl hχ hF PF v hFeq
  refine neighbors_both_blocks_chart PF PH hS hp hspanP h1 h2 hm hw0 hwin hconj.1 hconj.2 ?_ hs1 hs2
    zj zj' zk zk' hone
  intro i hi1 hi CF IF hsel
  have hM : span χ.D - i < span χ.D := by omega
  have hrefl : Prof.span PF + 1 - (i * p + (χ.ω.width + 1)) = (span χ.D - i) * p := by
    have hmi : (span χ.D - i) * p + i * p = span χ.D * p := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have A := hI CF IF hsel (i * p) ⟨i, hi1, hi, rfl⟩ (hwin i hi)
  have B := hI CF IF hsel ((span χ.D - i) * p) ⟨span χ.D - i, by omega, hM, rfl⟩ (hwin _ hM)
  refine ⟨⟨A.1, A.2.1⟩, Incl_congr hrefl.symm _ (hwin _ hM) _ ⟨B.1, B.2.1⟩, ⟨A.2.2.1, A.2.2.2⟩,
    Incl_congr hrefl.symm _ (hwin _ hM) _ ⟨B.2.2.1, B.2.2.2⟩⟩

/-- `neighbors_both_blocks_of_chart` with the width named: the corners are read at a numeral `w`
with
`χ.ω.width = w`. -/
theorem neighbors_both_blocks_of_chart_width {F : Diagram} {χ : Chart} {p w : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hwd : χ.ω.width = w) (hw0 : 0 <
    w)
    {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s + 1 < span χ.D)
    (zj : blk (hm ▸ Prof.properPaddedInverse PH) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0)
    (zj' : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (1 * p) (1 * p) (w + 1) 0
      (Fin.last w) = 0)
    (zk : blk (hm ▸ Prof.properPaddedInverse PH) ((s + 1) * p) ((s + 1) * p) (w + 1) 0
      (Fin.last w) = 0)
    (zk' : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) ((s + 1) * p) ((s + 1) * p)
      (w + 1) 0 (Fin.last w) = 0)
    (hone : (blk (Prof.properPaddedInverse PF) (s * p) (s * p) (w + 1) 0 (Fin.last w) = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) (s * p) (s * p) (w + 1) 0 (Fin.last w) ≠ 0) ∨
      (blk (Prof.properPaddedInverse PF) (s * p) (s * p) (w + 1) 0 (Fin.last w) ≠ 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) (s * p) (s * p) (w + 1) 0 (Fin.last w) = 0)) :
    BothBlocksConcl PF PH hm p w s := by
  subst hwd
  exact neighbors_both_blocks_of_chart hχ hF hD PF PH v hFeq hS hm hw0 hs1 hs2 zj zj' zk zk' hone

end SkewRestorationClock.Operators
