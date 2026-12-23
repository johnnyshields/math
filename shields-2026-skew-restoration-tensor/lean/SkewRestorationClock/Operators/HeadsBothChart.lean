/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsBothChart.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Operators.HeadsBothReads
import SkewRestorationClock.Operators.HeadsOneRead
import SkewRestorationClock.Operators.HeadsPairChart
import SkewRestorationClock.Operators.Tied2SrcEq

/-!
# `lem:neighbors`, third case, for a profile pair with the heights of every head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case, tex lines 423 to 427).

For a profile pair (`PF` the source, `PH` the mate) with the heights `H(jp + w) = H((j + 1) p - 1) =
1` at
every head and the source inclusions at every internal window, let `s` be an internal index with
`s + 1 < M`.  If both mate reads have corner zero at the end windows `p` and `(s + 1) p`, and the
source has exactly one nonzero corner at `s p`, then the plain blocks of the mate at the two end
windows
are equal, or the turned blocks are (`neighbors_both_blocks_chart`).  The source end blocks equal in
both
reads are the hypotheses `hFeq`, `hFeq'`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- The conclusion of `neighbors_both_blocks_chart`: the mate's plain projection blocks at the
windows
`p` and `(s + 1) p` are equal, or its turned ones are. -/
def BothBlocksConcl {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hm : Prof.span PH = Prof.span PF) (p w s : ℕ) : Prop :=
  blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (1 * p) (1 * p) (w + 1) =
      blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ((s + 1) * p)
        ((s + 1) * p) (w + 1) ∨
    blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) (1 * p) (1 * p)
        (w + 1) =
      blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) ((s + 1) * p)
        ((s + 1) * p) (w + 1)

theorem neighbors_both_blocks_chart {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hwin : ∀ i, i < M → i * p + (w + 1) ≤ Prof.span PF + 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hsrcIncl : ∀ i, 1 ≤ i → ∀ hi : i < M, ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi) CF IF ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by have := hwin i hi; omega)
        (by have := hwin i hi; omega) CF IF ∧
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by have := hwin i hi; omega)
        (by have := hwin i hi; omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding))
    {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s + 1 < M)
    -- the end windows of the mate: both corners zero
    (zj : blk (hm ▸ Prof.properPaddedInverse PH) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0)
    (zj' : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (1 * p) (1 * p) (w + 1) 0
      (Fin.last w) = 0)
    (zk : blk (hm ▸ Prof.properPaddedInverse PH) ((s + 1) * p) ((s + 1) * p) (w + 1) 0
      (Fin.last w) = 0)
    (zk' : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) ((s + 1) * p) ((s + 1) * p) (w + 1) 0
      (Fin.last w) = 0)
    -- the source has exactly one spanning read at `s`
    (hone : (blk (Prof.properPaddedInverse PF) (s * p) (s * p) (w + 1) 0 (Fin.last w) = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) (s * p) (s * p) (w + 1) 0 (Fin.last w) ≠ 0) ∨
      (blk (Prof.properPaddedInverse PF) (s * p) (s * p) (w + 1) 0 (Fin.last w) ≠ 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) (s * p) (s * p) (w + 1) 0 (Fin.last w) = 0))
    :
    BothBlocksConcl PF PH hm p w s := by
  unfold BothBlocksConcl
  have hjp : ∀ j, j < M → j * p + p ≤ M * p := fun j hj => by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    exact this
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨CFx, IFx, CHx, IHx, hFx, hHx, hχ⟩ := span_head_boards_chi PF PH hS hm
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hFx hF
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hHx hH
  have hcuts : ∀ i, i < M →
      (IsCut (Prof.properPaddedInverse PF) (i * p) ∧
        IsCut (Prof.properPaddedInverse PF) (i * p + (w + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (i * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (i * p + (w + 1))) ∧
      (IsCut (hm ▸ Prof.properPaddedInverse PH) (i * p) ∧
        IsCut (hm ▸ Prof.properPaddedInverse PH) (i * p + (w + 1)) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p + (w + 1))) := by
    intro i hi
    obtain ⟨_, hF', hH'⟩ := head_cuts_of_heights PF PH hS hp hspan h1 h2 hi
    have e : i * p + w + 1 = i * p + (w + 1) := by omega
    rw [e] at hF' hH'
    exact ⟨hF', hH'⟩
  have c4' : ∀ i, i < M → Cuts4 (Prof.properPaddedInverse PF) (hm ▸ Prof.properPaddedInverse PH)
      (i * p) ∧ Cuts4 (Prof.properPaddedInverse PF) (hm ▸ Prof.properPaddedInverse PH)
      (i * p + (w + 1)) := fun i hi => by
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := hcuts i hi
    exact ⟨⟨a1, a3, b1, b3⟩, ⟨a2, a4, b2, b4⟩⟩
  have hc0 := hcuts 0 (by omega)
  simp only [zero_mul, zero_add] at hc0
  have e1 : (s + 1) * p = 1 * p + s * p := by ring
  obtain ⟨cs, cs'⟩ := c4' s (by omega)
  obtain ⟨cj, cj'⟩ := c4' 1 (by omega)
  obtain ⟨ck0, ck0'⟩ := c4' (s + 1) hs2
  have ck := ck0
  have ck' := ck0'
  rw [e1] at ck ck'
  have hc0' : Cuts4 (Prof.properPaddedInverse PF) (hm ▸ Prof.properPaddedInverse PH) (w + 1) :=
    ⟨hc0.1.2.1, hc0.1.2.2.2, hc0.2.2.1, hc0.2.2.2.2⟩
  obtain ⟨hF2, h0F2, hlF2⟩ := board_antiT hF h0F hlF
  obtain ⟨hH2, h0H2, hlH2⟩ := board_antiT hH h0H hlH
  have hwj : 1 * p + (w + 1) ≤ Prof.span PF + 1 := hwin 1 (by omega)
  have hws0 : s * p + (w + 1) ≤ Prof.span PF + 1 := hwin s (by omega)
  have hwk : (s + 1) * p + (w + 1) ≤ Prof.span PF + 1 := hwin (s + 1) hs2
  have hws : 1 * p + s * p + (w + 1) ≤ Prof.span PF + 1 := by rw [← e1]; exact hwk
  have hs1' : 1 ≤ s * p := Nat.mul_pos hs1 hp
  -- exactly one read of the mate spans at `s p`
  have honeH := one_read_spans hw0 hws0 hF hH h0F h0H hlF hlH hK cs.1 cs'.1 cs.2.1 cs'.2.1 cs.2.2.1
    cs'.2.2.1 cs.2.2.2 cs'.2.2.2 hone
  -- the source corners at the end windows vanish
  have srcz : ∀ {a : ℕ} (hwa : a + (w + 1) ≤ Prof.span PF + 1)
      (ca : Cuts4 (Prof.properPaddedInverse PF) (hm ▸ Prof.properPaddedInverse PH) a)
      (ca' : Cuts4 (Prof.properPaddedInverse PF) (hm ▸ Prof.properPaddedInverse PH) (a + (w + 1))),
      blk (hm ▸ Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) = 0 →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) = 0 →
      blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) a a (w + 1) 0
        (Fin.last w) = 0 ∧
      blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) a a (w + 1) 0
        (Fin.last w) = 0 := by
    intro a hwa ca ca' zH zH'
    have hpair := mate_corner_pair hw0 hwa hF hH h0F h0H hlF hlH hK ca.1 ca'.1 ca.2.1 ca'.2.1
      ca.2.2.1
      ca'.2.2.1 ca.2.2.2 ca'.2.2.2
    rw [corner_projOp_blk hF h0F hwa ca.1 ca'.1, corner_projOp_blk hF2 h0F2 hwa ca.2.1 ca'.2.1]
    rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨by rw [e1]; exact zH, by rw [e2]; exact zH'⟩
    · exact ⟨by rw [e1]; exact zH', by rw [e2]; exact zH⟩
  obtain ⟨zF, zF'⟩ := srcz hwj cj cj' zj zj'
  have hvar := exists_variation (Prof.span PF)
  have hsrc := hsrcIncl s hs1 (by omega) _ _ hF
  have hsrc1 := hsrc.1
  have hsrc3 := hsrc.2.2.1
  -- the end windows in the form `1 p + s p`
  rw [e1] at zk zk' ⊢
  have zk1 : blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
      (1 * p + s * p) (1 * p + s * p) (w + 1) 0 (Fin.last w) = 0 := by
    rw [corner_projOp_blk hH h0H hws ck.2.2.1 ck'.2.2.1]; exact zk
  have zk1' : blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
      (1 * p + s * p) (1 * p + s * p) (w + 1) 0 (Fin.last w) = 0 := by
    rw [corner_projOp_blk hH2 h0H2 hws ck.2.2.2 ck'.2.2.2]; exact zk'
  have zj1 : blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
      (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0 := by
    rw [corner_projOp_blk hH h0H hwj cj.2.2.1 cj'.2.2.1]; exact zj
  have zj1' : blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
      (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0 := by
    rw [corner_projOp_blk hH2 h0H2 hwj cj.2.2.2 cj'.2.2.2]; exact zj'
  -- the source end blocks agree in both reads (`kblock_eq_of_corner`, `head_eq_of_corner`)
  obtain ⟨zF2, zF2'⟩ := srcz hws ck ck' zk zk'
  have hsj := hsrcIncl 1 (le_refl 1) (by omega) _ _ hF
  have hsk := hsrcIncl (s + 1) (by omega) hs2 _ _ hF
  have zFb : blk (Prof.properPaddedInverse PF) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0 := by
    rw [← corner_projOp_blk hF h0F hwj cj.1 cj'.1]; exact zF
  have zFb' : blk (antiT (Prof.properPaddedInverse PF)) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0
    := by
    rw [← corner_projOp_blk hF2 h0F2 hwj cj.2.1 cj'.2.1]; exact zF'
  have zFc : blk (Prof.properPaddedInverse PF) (1 * p + s * p) (1 * p + s * p) (w + 1) 0
      (Fin.last w) = 0 := by
    rw [← corner_projOp_blk hF h0F hws ck.1 ck'.1]; exact zF2
  have zFc' : blk (antiT (Prof.properPaddedInverse PF)) (1 * p + s * p) (1 * p + s * p) (w + 1) 0
      (Fin.last w) = 0 := by
    rw [← corner_projOp_blk hF2 h0F2 hws ck.2.1 ck'.2.1]; exact zF2'
  have hFeq : blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (1 * p + s * p)
      (1 * p + s * p) (w + 1) =
      blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (1 * p) (1 * p) (w + 1) :=
        by
    rw [← e1]
    exact (src_proj_eq_plain hw0 hF h0F hlF (a := 1 * p) (b := (s + 1) * p)
      (a' := Prof.span PF + 1 - (1 * p + (w + 1)))
      (b' := Prof.span PF + 1 - ((s + 1) * p + (w + 1))) (by omega) (by omega) cj.1 cj'.1 ck0.1
      ck0'.1 hc0'.1 hc0'.2.1 hsj.1.1 hsj.1.2 hsk.1.1 hsk.1.2 hsj.2.2.2.1 hsj.2.2.2.2 hsk.2.2.2.1
      hsk.2.2.2.2 (by rw [e1, zFb, zFc])).symm
  have hFeq' : blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
      (1 * p + s * p) (1 * p + s * p) (w + 1) =
      blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) (1 * p) (1 * p)
        (w + 1) := by
    rw [← e1]
    exact (src_proj_eq_turn hw0 hF h0F hlF (a := 1 * p) (b := (s + 1) * p)
      (a' := Prof.span PF + 1 - (1 * p + (w + 1)))
      (b' := Prof.span PF + 1 - ((s + 1) * p + (w + 1))) (by omega) (by omega) cj.2.1 cj'.2.1
      ck0.2.1 ck0'.2.1 hc0'.2.1 hc0'.1 hsj.2.2.1.1 hsj.2.2.1.2 hsk.2.2.1.1 hsk.2.2.1.2 hsj.2.1.1
      hsj.2.1.2 hsk.2.1.1 hsk.2.1.2 (by rw [e1, zFb', zFc'])).symm
  rcases honeH with ⟨hz, hcor⟩ | ⟨hcor, hz⟩
  · -- the minus read spans at `s p`
    right
    have hzs : blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (s * p)
        (s * p) (w + 1) 0 (Fin.last w) = 0 := by
      rw [corner_projOp_blk hH h0H hws0 cs.2.2.1 cs'.2.2.1]; exact hz
    obtain ⟨CH₁, IH₁, hH₁, -, hrev, -, -⟩ := lem_span_head_incl_minus PF PH hS hp hspan h1 h2 hs1
      (by omega) hm hw0 hws0 hconjF hconjH hcor (hsrcIncl s hs1 (by omega))
    obtain ⟨rfl, rfl⟩ := padded_sel_unique hH₁ hH
    exact proj_eq_of_corner_minus hw0 hF hH h0F h0H hlF hlH hχ hws hws0 hs1' cs cs' cj ck' cj' ck
      hc0' hvar zk1 zk1' zj1 zj1' hcor hzs zF zF' hFeq hFeq' hrev.1 hrev.2 hsrc1.1 hsrc1.2
      hsrc3.1 hsrc3.2
  · -- the plain read spans at `s p`
    left
    have hzs : blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
        (s * p) (s * p) (w + 1) 0 (Fin.last w) = 0 := by
      rw [corner_projOp_blk hH2 h0H2 hws0 cs.2.2.2 cs'.2.2.2]; exact hz
    obtain ⟨CH₁, IH₁, hH₁, hpl, -, -, -⟩ := lem_span_head_incl PF PH hS hp hspan h1 h2 hs1
      (by omega) hm hw0 hws0 hconjF hconjH hcor (hsrcIncl s hs1 (by omega))
    obtain ⟨rfl, rfl⟩ := padded_sel_unique hH₁ hH
    exact proj_eq_of_corner hw0 hF hH h0F h0H hlF hlH hχ hws hws0 hs1' cs cs' cj ck' cj' ck
      hc0' hvar zk1 zk1' zj1 zj1' hcor hzs zF zF' hFeq hFeq' hpl.1 hpl.2 hsrc1.1 hsrc1.2
      hsrc3.1 hsrc3.2

/-- **`hboth` for a profile pair** (`lem:neighbors`, third case): a `HeadSplit` whose heads at the
indices
`1` and `s + 1` are the projection blocks of the mate at the windows `p` and `(s + 1) p` has equal
deviations there. -/
theorem neighbors_both_chart {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hwin : ∀ i, i < M → i * p + (w + 1) ≤ Prof.span PF + 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hsrcIncl : ∀ i, 1 ≤ i → ∀ hi : i < M, ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi) CF IF ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by have := hwin i hi; omega)
        (by have := hwin i hi; omega) CF IF ∧
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by have := hwin i hi; omega)
        (by have := hwin i hi; omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding))
    {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s + 1 < M)
    (zj : blk (hm ▸ Prof.properPaddedInverse PH) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0)
    (zj' : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (1 * p) (1 * p) (w + 1) 0
      (Fin.last w) = 0)
    (zk : blk (hm ▸ Prof.properPaddedInverse PH) ((s + 1) * p) ((s + 1) * p) (w + 1) 0
      (Fin.last w) = 0)
    (zk' : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) ((s + 1) * p) ((s + 1) * p) (w + 1) 0
      (Fin.last w) = 0)
    (hone : (blk (Prof.properPaddedInverse PF) (s * p) (s * p) (w + 1) 0 (Fin.last w) = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) (s * p) (s * p) (w + 1) 0 (Fin.last w) ≠ 0) ∨
      (blk (Prof.properPaddedInverse PF) (s * p) (s * p) (w + 1) 0 (Fin.last w) ≠ 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) (s * p) (s * p) (w + 1) 0 (Fin.last w) = 0))
    {W : LambdaField⟦X⟧} {M' : ℕ} (hW : PowerSeries.constantCoeff W ≠ 0)
    (S : HeadSplit w W M')
    (hB1 : S.Bp 1 = blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
      (1 * p) (1 * p) (w + 1))
    (hBk : S.Bp (s + 1) = blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
      ((s + 1) * p) ((s + 1) * p) (w + 1))
    (hC1 : S.Bm 1 = blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
      (1 * p) (1 * p) (w + 1))
    (hCk : S.Bm (s + 1) = blk (projOp (Prof.span PF)
      (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) ((s + 1) * p) ((s + 1) * p) (w + 1)) :
    S.X (s + 1) = S.X 1 := by
  rcases neighbors_both_blocks_chart PF PH hS hp hspan h1 h2 hm hw0 hwin hconjF hconjH hsrcIncl hs1
    hs2 zj zj' zk zk' hone with h | h
  · exact hboth_plain hW S hB1 hBk h
  · exact hboth_minus hW S hC1 hCk h

end SkewRestorationClock.Operators
