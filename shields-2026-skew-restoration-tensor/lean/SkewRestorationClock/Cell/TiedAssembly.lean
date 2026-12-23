/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TiedAssembly.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.TiedPlugHeights

/-!
# The tied case, assembled from its three zones

`firstHeadBetween_tied_cell` is `firstHeadBetween_tied_of_heights` with `rest` replaced by the two
zone statements of `rest_of_zones`: `trail` (the trailing zone `w - d ≤ x ≤ w`, the conclusion of
`Operators.tied_trail_first`) and `mid` (the middle zone `d < x < w - d`, the conclusion of
`tied_mid_zone`).  The leading zone is `tied_incl`.

Named inputs, all precise Props of the signature: the tied signature `hspanp`, `hspanm`, `hA1`;
the source inclusion `hsrcIncl`; `hconjF`, `hconjH`; the six heights; `eq:free-first` (`hfree`); and
`trail`, `mid`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words Matrix PowerSeries

/-- **The tied case for the first internal head, from the three zones.** -/
theorem firstHeadBetween_tied_cell {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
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
    (trail : ∀ x : ℕ, w - d ≤ x → x ≤ w →
      (x ∈ natSet IH → p + x ∈ natSet IH) ∧ (p + x ∈ natSet CH → x ∈ natSet CH))
    (mid : ∀ x : ℕ, d < x → x < w - d →
      (x ∈ natSet IH → p + x ∈ natSet IH) ∧ (p + x ∈ natSet CH → x ∈ natSet CH))
    (hfree : ∀ x, rhoRow w (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 →
      blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p (w + 1) *ᵥ x =
        blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) b b (w + 1) *ᵥ x) :
    FirstHeadBetween CH IH p b w hbm hw0 hwp := by
  exact firstHeadBetween_tied_of_heights PF PH hS hp hd0 hm hbm hws hbm' hw0 hwp hconjF hconjH
    hhp hhp' hhq hhq' hh0 hh0' hspanp hspanm hA1 hsrcIncl hH h0 hlast ca caw cb
    (rest_of_zones trail mid) hfree

end SkewRestorationClock.Cell
