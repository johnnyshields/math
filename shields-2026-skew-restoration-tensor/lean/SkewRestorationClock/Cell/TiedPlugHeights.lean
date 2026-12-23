/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TiedPlugHeights.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.TiedPlug
import SkewRestorationClock.Operators.Tied2CornerSpan

/-!
# The tied case with the window cuts from heights and the corners from the signature

`firstHeadBetween_tied_of_heights` is `firstHeadBetween_tied` with the window cuts `wcs`, `wc0`
(source and mate, both readings, at the ends of the leading windows at `0` and at `p`) derived from
the six heights `H(p - 1)`, `H(N - p)`, `H(p + d)`, `H(N - p - d - 1)`, `H(d)`, `H(N - d - 1)` of
the source word (`winCuts_of_heights`), and the corners `hcs`, `hcsm` of the leading window of the
first internal head derived from the tied signature `hspanp`, `hspanm` (`corner_ne_zero_of_span`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words Matrix PowerSeries

/-- **The tied case for the first internal head, window cuts from heights, corners from the
signature.** -/
theorem firstHeadBetween_tied_of_heights {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {p d w b : ℕ} (hp : 1 ≤ p) (hd0 : 0 < d)
    (hm : Prof.span PH = Prof.span PF)
    (hbm : b + w = Prof.span PF)
    (hws : 1 * p + (d + 1) ≤ Prof.span PF + 1) (hbm' : 1 * p + (d + 1) ≤ Prof.span PF)
    (hw0 : 0 + (w + 1) ≤ Prof.span PF + 1) (hwp : p + (w + 1) ≤ Prof.span PF + 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hhp : heightB PF.cells (p - 1) = 1) (hhp' : heightB PF.cells (Prof.span PF - p) = 1)
    (hhq : heightB PF.cells (p + d) = 1)
    (hhq' : heightB PF.cells (Prof.span PF - (p + (d + 1))) = 1)
    (hh0 : heightB PF.cells d = 1) (hh0' : heightB PF.cells (Prof.span PF - (d + 1)) = 1)
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws CH ∧ Fin.last d ∈ winSel (1 * p) d hws IH ∧
        NoStart (winSel (1 * p) d hws CH) (winSel (1 * p) d hws IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws CH' ∧ Fin.last d ∈ winSel (1 * p) d hws IH' ∧
        NoStart (winSel (1 * p) d hws CH') (winSel (1 * p) d hws IH'))
    (hA1 : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (hm ▸ Prof.properPaddedInverse PH) (1 * p) (1 * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (1 * p) (1 * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur)
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl d (1 * p) (by omega) hws CF IF ∧
      Incl d (1 * p) (by omega) hws (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding))
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH)
      CH IH)
    (h0 : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlast : Fin.last (Prof.span PF) ∉ IH)
    (ca : IsCut (hm ▸ Prof.properPaddedInverse PH) p)
    (caw : IsCut (hm ▸ Prof.properPaddedInverse PH) (p + (w + 1)))
    (cb : IsCut (hm ▸ Prof.properPaddedInverse PH) b)
    (rest : ∀ x : ℕ, d < x → x ≤ w →
      ((x ∈ natSet IH → p + x ∈ natSet IH) ∧
        (p + x ∈ natSet CH → x = 0 ∨ x ∈ natSet CH)))
    (hfree : ∀ x, rhoRow w (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 →
      blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p (w + 1) *ᵥ x =
        blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) b b (w + 1) *ᵥ x) :
    FirstHeadBetween CH IH p b w hbm hw0 hwp := by
  have wcs : WinCuts PF PH hm (1 * p) (1 * p + (d + 1)) := by
    refine winCuts_of_heights PF PH hS hm (Or.inr ⟨by omega, by omega, ?_, ?_⟩)
      ⟨by omega, by omega, ?_, ?_⟩
    · simpa using hhp
    · simpa using hhp'
    · simpa [Nat.add_assoc] using hhq
    · simpa [Nat.add_assoc] using hhq'
  have wc0 : WinCuts PF PH hm (0 * p) (d + 1) := by
    refine winCuts_of_heights PF PH hS hm (Or.inl (by simp)) ⟨by omega, by omega, ?_, ?_⟩
    · simpa using hh0
    · simpa using hh0'
  obtain ⟨hcs, hcsm⟩ := corner_ne_zero_of_span PF PH hS hm hd0 hws wcs hspanp hspanm
  have hlead := (tied_incl PF PH hS hp hd0 le_rfl hm hws hbm' hconjF hconjH wcs wc0 hspanp hspanm
    hcs hcsm hA1 hsrcIncl CH IH hH).1
  have hw0d : 0 + (d + 1) ≤ Prof.span PF + 1 := by omega
  have hlead' : Incl d p hw0d (by omega) CH IH := by simpa using hlead
  refine firstHeadBetween_of_incl hbm hH h0 hlast hw0 hwp ca caw cb
    (incl_of_lead_rest hw0d (by omega) hw0 hwp hlead' rest) hfree

end SkewRestorationClock.Cell
