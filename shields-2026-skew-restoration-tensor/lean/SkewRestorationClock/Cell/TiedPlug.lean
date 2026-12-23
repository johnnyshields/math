/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TiedPlug.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.AdmissionCases
import SkewRestorationClock.Operators.Tied2InclFirst
import SkewRestorationClock.Operators.Tied2TrailFirst

/-!
# The tied case: the leading inclusion of `tied_incl` in `FirstHeadBetween`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, both top signatures coincide at positive span): "Thus the first leading support
is contained in the initial one [...] The inclusion now follows on the entire head."

`firstHeadBetween_tied` plugs `Operators.tied_incl` (the inclusion `Incl d p` of the leading
window of the first internal head, plus reading, for the mate board of two profiles) into
`firstHeadBetween_of_incl` through `incl_of_lead_rest`: the positions `d < x ≤ w` (the middle and
the trailing interval) enter as the hypothesis `rest`, and the terminal inclusions come from
`eq:free-first`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words Matrix PowerSeries

/-- **The tied case for the first internal head**, with the leading window from `tied_incl`. -/
theorem firstHeadBetween_tied {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {p d w b : ℕ} (hp : 1 ≤ p) (hd0 : 0 < d)
    (hm : Prof.span PH = Prof.span PF)
    (hbm : b + w = Prof.span PF)
    (hws : 1 * p + (d + 1) ≤ Prof.span PF + 1) (hbm' : 1 * p + (d + 1) ≤ Prof.span PF)
    (hw0 : 0 + (w + 1) ≤ Prof.span PF + 1) (hwp : p + (w + 1) ≤ Prof.span PF + 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (wcs : WinCuts PF PH hm (1 * p) (1 * p + (d + 1))) (wc0 : WinCuts PF PH hm (0 * p) (d + 1))
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws CH ∧ Fin.last d ∈ winSel (1 * p) d hws IH ∧
        NoStart (winSel (1 * p) d hws CH) (winSel (1 * p) d hws IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws CH' ∧ Fin.last d ∈ winSel (1 * p) d hws IH' ∧
        NoStart (winSel (1 * p) d hws CH') (winSel (1 * p) d hws IH'))
    (hcs : blk (hm ▸ Prof.properPaddedInverse PH) (1 * p) (1 * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hcsm : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (1 * p) (1 * p) (d + 1) 0
      (Fin.last d) ≠ 0)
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
  have hlead := (tied_incl PF PH hS hp hd0 le_rfl hm hws hbm' hconjF hconjH wcs wc0 hspanp hspanm
    hcs hcsm hA1 hsrcIncl CH IH hH).1
  have hw0d : 0 + (d + 1) ≤ Prof.span PF + 1 := by omega
  have hlead' : Incl d p hw0d (by omega) CH IH := by simpa using hlead
  refine firstHeadBetween_of_incl hbm hH h0 hlast hw0 hwp ca caw cb
    (incl_of_lead_rest hw0d (by omega) hw0 hwp hlead' rest) hfree

/-- **The `rest` of `firstHeadBetween_tied` from the trailing zone and the middle zone.**  The
positions `d < x ≤ w` split into the middle zone `d < x < w - d` and the trailing zone
`w - d ≤ x ≤ w`.  `trail` is the conclusion of `Operators.tied_trail_first` (the trailing zone
of the first head, both directions); `mid` is the middle-zone statement (initial and first-head
selections agree on `[d + 1, w - d - 1]`, from `tied_middle_flags` with `M = 1`, `s = p`,
`a = d + 1`, whose remaining input is the count `hΔ` for the pair of heads `(0, 1)`). -/
theorem rest_of_zones {m : ℕ} {C I : Finset (Fin (m + 1))} {d w p : ℕ}
    (trail : ∀ x : ℕ, w - d ≤ x → x ≤ w →
      (x ∈ natSet I → p + x ∈ natSet I) ∧ (p + x ∈ natSet C → x ∈ natSet C))
    (mid : ∀ x : ℕ, d < x → x < w - d →
      (x ∈ natSet I → p + x ∈ natSet I) ∧ (p + x ∈ natSet C → x ∈ natSet C)) :
    ∀ x : ℕ, d < x → x ≤ w →
      ((x ∈ natSet I → p + x ∈ natSet I) ∧ (p + x ∈ natSet C → x = 0 ∨ x ∈ natSet C)) := by
  intro x hx1 hx2
  by_cases h : w - d ≤ x
  · have := trail x h hx2
    exact ⟨this.1, fun hc => Or.inr (this.2 hc)⟩
  · have := mid x hx1 (by omega)
    exact ⟨this.1, fun hc => Or.inr (this.2 hc)⟩

end SkewRestorationClock.Cell
