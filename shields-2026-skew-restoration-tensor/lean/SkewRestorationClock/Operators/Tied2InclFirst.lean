/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2InclFirst.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.Tied2RowsInit
import SkewRestorationClock.Operators.TiedLeading

/-!
# The inclusion `Incl` of a tied window in the initial window, for the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): the support pair of a tied internal head is contained in the initial one.

`tied_incl`: for a tied window `[s p, s p + d]` (`d > 0`) of the mate, the plus board and its turn
satisfy `Incl d (s p)`: the rows of the window at `0` are rows of the window at `s p`
(`tied_rows_init`) and the columns of the window at `s p` are columns of the window at `0`, or `0`
(`lem_tied_win_src`).  No chart is involved; the profiles `PF`, `PH` carry the boards.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **`Incl d (s p)` for the mate, plus reading and turn.** -/
theorem tied_incl {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {p d s : ℕ} (hp : 1 ≤ p) (hd0 : 0 < d) (hs1 : 1 ≤ s)
    (hm : Prof.span PH = Prof.span PF)
    (hws : s * p + (d + 1) ≤ Prof.span PF + 1) (hbm : s * p + (d + 1) ≤ Prof.span PF)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (wcs : WinCuts PF PH hm (s * p) (s * p + (d + 1))) (wc0 : WinCuts PF PH hm (0 * p) (d + 1))
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (s * p) d hws CH ∧ Fin.last d ∈ winSel (s * p) d hws IH ∧
        NoStart (winSel (s * p) d hws CH) (winSel (s * p) d hws IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (s * p) d hws CH' ∧ Fin.last d ∈ winSel (s * p) d hws IH' ∧
        NoStart (winSel (s * p) d hws CH') (winSel (s * p) d hws IH'))
    (hcs : blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hcsm : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (d + 1) 0
      (Fin.last d) ≠ 0)
    (hA1 : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur)
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl d (s * p) (by omega) hws CF IF ∧
      Incl d (s * p) (by omega) hws (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding)) :
    ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      Incl d (s * p) (by omega) hws CH IH ∧
        Incl d (s * p) (by omega) hws (IH.map Fin.revPerm.toEmbedding)
          (CH.map Fin.revPerm.toEmbedding) := by
  intro CH IH hH
  obtain ⟨CH₂, IH₂, hH₂, hc1, hc2⟩ := lem_tied_win_src p PF PH hS s hm wcs wc0 hd0 hws hspanp hspanm
    hA1 hsrcIncl
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hH₂ hH
  obtain ⟨r1, r2⟩ := tied_rows_init PF PH hS hp hd0 hs1 hm hws hbm hconjF hconjH wcs wc0 hcs hcsm hA1
    hsrcIncl CH₂ IH₂ hH₂
  refine ⟨⟨r1, ?_⟩, ⟨r2, ?_⟩⟩
  · intro x hx
    by_cases hx0 : x = 0
    · exact Finset.mem_insert.mpr (Or.inl hx0)
    · obtain ⟨h, hh⟩ := hc1 x hx0 hx
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
  · intro x hx
    by_cases hx0 : x = 0
    · exact Finset.mem_insert.mpr (Or.inl hx0)
    · obtain ⟨h, hh⟩ := hc2 x hx0 hx
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)

end SkewRestorationClock.Operators
