/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2TrailFirst.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.Tied2ColsEq
import SkewRestorationClock.Operators.Tied2HTrail

/-!
# The trailing zone of the first head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "The terminal interval at sites `0` through `M - 1` is fixed by reflection."

`tied_trail_first`: for the first head (window `p`) of the mate and the trailing positions
`w - d ≤ x ≤ w`: a row of the initial head at `x` is a row of the first head at `p + x`, and a column of
the first head at `p + x` is a column of the initial head at `x`.  The columns half is `tied_hTrail`
(rows of the leading windows of the heads `M - 1` and `M` agree).  The rows half is `tied_cols_eq` on the
turned reading: the turned window at `M p` is the reflected trailing window of the initial head, and
the turned window at `(M - 1) p` the reflected trailing window of the first head.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The trailing zone of the first head, in terms of values.** -/
theorem tied_trail_first {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w d : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (hd0 : 0 < d) (hdw : d + 1 ≤ w) (hM : 2 ≤ M) (hm : Prof.span PH = Prof.span PF)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (hall : ∀ i ≤ M, heightB PF.cells (i * p + d) = 1 ∧
      heightB PF.cells (i * p + (w - d - 1)) = 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hwfull : 1 * p + (w + 1) ≤ Prof.span PF + 1)
    (hws : (M - 1) * p + (d + 1) ≤ Prof.span PF + 1) (hwM : M * p + (d + 1) ≤ Prof.span PF + 1)
    (hcs : blk (hm ▸ Prof.properPaddedInverse PH) ((M - 1) * p) ((M - 1) * p) (d + 1) 0
      (Fin.last d) ≠ 0)
    (hcsm : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) ((M - 1) * p) ((M - 1) * p) (d + 1) 0
      (Fin.last d) ≠ 0)
    (hA1 : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (hm ▸ Prof.properPaddedInverse PH) ((M - 1) * p) ((M - 1) * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) ((M - 1) * p) ((M - 1) * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur)
    (hsrcSel : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      winSel ((M - 1) * p) d hws CF = winSel (M * p) d hwM CF ∧
        winSel ((M - 1) * p) d hws IF = winSel (M * p) d hwM IF ∧
        winSel ((M - 1) * p) d hws (CF.map Fin.revPerm.toEmbedding) =
          winSel (M * p) d hwM (CF.map Fin.revPerm.toEmbedding) ∧
        winSel ((M - 1) * p) d hws (IF.map Fin.revPerm.toEmbedding) =
          winSel (M * p) d hwM (IF.map Fin.revPerm.toEmbedding))
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl d ((M - 1) * p) (by omega) hws CF IF ∧
      Incl d ((M - 1) * p) (by omega) hws (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding)) :
    ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      ∀ x : ℕ, w - d ≤ x → x ≤ w →
        (x ∈ natSet IH → p + x ∈ natSet IH) ∧ (p + x ∈ natSet CH → x ∈ natSet CH) := by
  intro CH IH hH x hx1 hx2
  have hs1 : 1 ≤ M - 1 := by omega
  have hsM : M - 1 < M := by omega
  have hst : (M - 1) + 1 = M := by omega
  have hMp : M * p = (M - 1) * p + p := by
    have h : M = (M - 1) + 1 := by omega
    conv_lhs => rw [h]
    rw [Nat.add_mul, one_mul]
  have hspan' := hspan
  have hT := tied_hTrail PF PH hS (M := M) (p := p) (w := w) (d := d) (s := M - 1) (t := 1) hp hspan
    hd0 hdw hs1 hsM hst hwfull hm h1 h2 hall hconjF hconjH hws hwM hcs hcsm hA1 hsrcSel hsrcIncl CH IH hH
  have hC := tied_cols_eq PF PH hS (M := M) (p := p) (w := w) (d := d) (s := M - 1) hp hspan hd0 hdw
    hs1 hsM hm h1 h2 hall hws hwM hcs hcsm hA1 hsrcSel hsrcIncl CH IH hH
  refine ⟨fun hxI => ?_, fun hxC => ?_⟩
  · -- rows: the turned windows at `(M - 1) p` and `M p` have the same columns
    have hy : w - x < d + 1 := by omega
    have hm1 : (⟨w - x, hy⟩ : Fin (d + 1)) ∈ winSel (M * p) d hwM (IH.map Fin.revPerm.toEmbedding) := by
      rw [mem_winSel_iff, mem_natSet_map_rev]
      refine ⟨by omega, ?_⟩
      have : Prof.span PF - (M * p + (w - x)) = x := by omega
      simpa [this] using hxI
    rw [← hC.2, mem_winSel_iff, mem_natSet_map_rev] at hm1
    obtain ⟨-, h3⟩ := hm1
    have : Prof.span PF - ((M - 1) * p + (w - x)) = p + x := by omega
    simpa [this] using h3
  · have hxF : x < w + 1 := by omega
    have h4 : (⟨x, hxF⟩ : Fin (w + 1)) ∈ winSel (1 * p) w hwfull CH := by
      rw [mem_winSel_iff]; simpa using hxC
    have h5 := hT.1 ⟨x, hxF⟩ hx1 h4
    have h6 : (⟨x, hxF⟩ : Fin (w + 1)) ∈ winSel 0 w (by omega) CH :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5⟩
    rw [mem_winSel_iff] at h6
    simpa using h6

end SkewRestorationClock.Operators
