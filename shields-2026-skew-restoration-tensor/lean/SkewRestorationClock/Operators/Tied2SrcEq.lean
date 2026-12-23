/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2SrcEq.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsSourceEq
import SkewRestorationClock.Operators.ConjWindow

/-!
# The end blocks of the source projection agree in both readings

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case): the inputs `hFeq`, `hFeq'` of `proj_eq_of_corner`.  For a
source board `LF` whose windows `a` and `b` of width `w + 1` have the inclusions of `lem:include` in the
plain reading and, at the reflected windows `a'`, `b'` (`a + (w + 1) + a' = m + 1`), in the reversed
reading, and have equal corners, the diagonal blocks of the projection at `a` and `b` are equal
(`src_proj_eq_plain`), and so are those of the turned board (`src_proj_eq_turn`).  The reversed reading of
`LF` is the board `antiT LF` with selection `(IF.map rev, CF.map rev)` (`board_antiT`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon

/-- **Equal projection blocks from the inclusions of one board and its turn.**  The turned board is a
second hypothesis `hL'`, so the same statement serves both readings. -/
theorem src_proj_eq_core {m w a b a' b' : ℕ} (hw0 : 0 < w)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I C' I' : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) (antiT L) C' I')
    (h0 : (0 : Fin (m + 1)) ∉ C) (h0' : (0 : Fin (m + 1)) ∉ C') (hlast : Fin.last m ∉ I)
    (ha : a + (w + 1) + a' = m + 1) (hb : b + (w + 1) + b' = m + 1)
    (hca : IsCut L a) (hca' : IsCut L (a + (w + 1))) (hcb : IsCut L b)
    (hcb' : IsCut L (b + (w + 1))) (hc0 : IsCut L (w + 1)) (hc0' : IsCut (antiT L) (w + 1))
    (hIa : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb a w (by omega) j ∈ I)
    (hCa : (Finset.univ.filter fun j => winEmb a w (by omega) j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C))
    (hIb : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb b w (by omega) j ∈ I)
    (hCb : (Finset.univ.filter fun j => winEmb b w (by omega) j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C))
    (hIa' : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I') ⊆
      Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ I')
    (hCa' : (Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ C') ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C'))
    (hIb' : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I') ⊆
      Finset.univ.filter fun j => winEmb b' w (by omega) j ∈ I')
    (hCb' : (Finset.univ.filter fun j => winEmb b' w (by omega) j ∈ C') ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C'))
    (hcorner : blk L a a (w + 1) 0 (Fin.last w) = blk L b b (w + 1) 0 (Fin.last w)) :
    blk (projOp m L jtSeries) a a (w + 1) = blk (projOp m L jtSeries) b b (w + 1) :=
  head_eq_of_corner hL h0 hlast (by omega) (by omega) hca hca' hcb hcb'
    (kblock_eq_of_corner hL hL' h0 h0' ha hb hca hca' hcb hcb' hc0 hc0' hIa hCa hIb hCb hIa' hCa'
      hIb' hCb' hcorner)

/-- **The source end blocks of the projection agree, plain reading.**  `hIa'`, `hCa'` are the
inclusions of the reversed reading, stated on `CF.map rev` (rows) and `IF.map rev` (columns). -/
theorem src_proj_eq_plain {m w a b a' b' : ℕ} (hw0 : 0 < w)
    {LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlF : Fin.last m ∉ IF)
    (ha : a + (w + 1) + a' = m + 1) (hb : b + (w + 1) + b' = m + 1)
    (hca : IsCut LF a) (hca' : IsCut LF (a + (w + 1))) (hcb : IsCut LF b)
    (hcb' : IsCut LF (b + (w + 1))) (hc0 : IsCut LF (w + 1)) (hc0' : IsCut (antiT LF) (w + 1))
    (hIa : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb a w (by omega) j ∈ IF)
    (hCa : (Finset.univ.filter fun j => winEmb a w (by omega) j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIb : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb b w (by omega) j ∈ IF)
    (hCb : (Finset.univ.filter fun j => winEmb b w (by omega) j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIa' : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCa' : (Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding))
    (hIb' : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb b' w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCb' : (Finset.univ.filter fun j => winEmb b' w (by omega) j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding))
    (hcorner : blk LF a a (w + 1) 0 (Fin.last w) = blk LF b b (w + 1) 0 (Fin.last w)) :
    blk (projOp m LF jtSeries) a a (w + 1) = blk (projOp m LF jtSeries) b b (w + 1) := by
  obtain ⟨hL', h0', -⟩ := board_antiT hF h0F hlF
  exact src_proj_eq_core hw0 hF hL' h0F h0' hlF ha hb hca hca' hcb hcb' hc0 hc0' hIa hCa hIb hCb
    hIa' hCa' hIb' hCb' hcorner

/-- **The source end blocks of the projection agree, turned reading** (blocks of `antiT LF`).  The
inclusions of the turned board `antiT LF` (selection `(IF.map rev, CF.map rev)`) are stated at `a`, `b`,
and those of the plain board at the reflected windows `a'`, `b'`. -/
theorem src_proj_eq_turn {m w a b a' b' : ℕ} (hw0 : 0 < w)
    {LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlF : Fin.last m ∉ IF)
    (ha : a + (w + 1) + a' = m + 1) (hb : b + (w + 1) + b' = m + 1)
    (hca : IsCut (antiT LF) a) (hca' : IsCut (antiT LF) (a + (w + 1))) (hcb : IsCut (antiT LF) b)
    (hcb' : IsCut (antiT LF) (b + (w + 1))) (hc0 : IsCut (antiT LF) (w + 1))
    (hc0' : IsCut LF (w + 1))
    (hIa : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb a w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCa : (Finset.univ.filter fun j => winEmb a w (by omega) j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding))
    (hIb : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb b w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCb : (Finset.univ.filter fun j => winEmb b w (by omega) j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding))
    (hIa' : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ IF)
    (hCa' : (Finset.univ.filter fun j => winEmb a' w (by omega) j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIb' : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb b' w (by omega) j ∈ IF)
    (hCb' : (Finset.univ.filter fun j => winEmb b' w (by omega) j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hcorner : blk (antiT LF) a a (w + 1) 0 (Fin.last w) =
      blk (antiT LF) b b (w + 1) 0 (Fin.last w)) :
    blk (projOp m (antiT LF) jtSeries) a a (w + 1) = blk (projOp m (antiT LF) jtSeries) b b (w + 1) := by
  obtain ⟨hT, h0T, hlT⟩ := board_antiT hF h0F hlF
  have hT' : IsPaddedInverse (mulMat m jtSeries) (antiT (antiT LF)) CF IF := by
    rw [antiT_antiT]; exact hF
  have hlI : Fin.last m ∉ CF.map Fin.revPerm.toEmbedding := hlT
  exact src_proj_eq_core hw0 hT hT' h0T h0F hlI ha hb hca hca' hcb hcb' hc0
    (by rw [antiT_antiT]; exact hc0') hIa hCa hIb hCb hIa' hCa' hIb' hCb' hcorner

end SkewRestorationClock.Operators
