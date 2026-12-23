/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TiedSlots.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.TiedAssembly
import SkewRestorationClock.Operators.TiedIncl
import SkewRestorationClock.Operators.Tied2TrailFirstW

/-!
# The tied case with the source inclusion from the slot structure

`firstHeadBetween_tied_slots` is `firstHeadBetween_tied_cell` with `hsrcIncl` (the first-row
inclusions of `lem:include` for the leading window of the first internal head of the source)
derived from the slot structure of the source words (`SlotWords`: every head repeats the initial
window except in the slot residues; `hsrcIncl_short`).  `tied_trail_cell` is the trailing zone
`tied_trail_first_cuts` with the window cuts at `0`, `(M - 1) p`, `M p` from heights and the source
inclusion at `(M - 1) p` from `SlotWords`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words Matrix PowerSeries

/-- **The tied case for the first internal head, source inclusion from the slot words.** -/
theorem firstHeadBetween_tied_slots {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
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
    {M : ℕ} {R C : Finset ℕ} (hSW : SlotWords (wordX PF.cells) (wordY PF.cells) p M w R C)
    (hM : 2 ≤ M) (hbM : b = M * p) (hdw : d ≤ w)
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
  have hN : Prof.span PF = M * p + w := by omega
  exact firstHeadBetween_tied_cell PF PH hS hp hd0 hm hbm hws hbm' hw0 hwp hconjF hconjH
    hhp hhp' hhq hhq' hh0 hh0' hspanp hspanm hA1
    (hsrcIncl_short PF hSW (by omega) hN hdw (by omega) (by omega) hws) hH h0 hlast ca caw cb trail
    mid hfree

/-- **The trailing zone of the first head for a cell source.**  `tied_trail_first_cuts` with the
window cuts from ten heights and `hsrcIncl` at `(M - 1) p` from the slot words; `hsrcSel` stays an
input (the neutral head at `(M - 1) p` and the terminal head have the same leading window). -/
theorem tied_trail_cell {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w d : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (hd0 : 0 < d) (hdw : d + 1 ≤ w) (hM : 2 ≤ M) (hm : Prof.span PH = Prof.span PF)
    (ha1 : heightB PF.cells ((M - 1) * p - 1) = 1)
    (ha2 : heightB PF.cells (Prof.span PF - (M - 1) * p) = 1)
    (hb1 : heightB PF.cells ((M - 1) * p + d) = 1)
    (hb2 : heightB PF.cells (Prof.span PF - ((M - 1) * p + (d + 1))) = 1)
    (hc1 : heightB PF.cells (M * p - 1) = 1) (hc2 : heightB PF.cells (Prof.span PF - M * p) = 1)
    (hd1 : heightB PF.cells (M * p + d) = 1)
    (hd2 : heightB PF.cells (Prof.span PF - (M * p + (d + 1))) = 1)
    (he1 : heightB PF.cells d = 1) (he2 : heightB PF.cells (Prof.span PF - (d + 1)) = 1)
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
    {R C : Finset ℕ} (hSW : SlotWords (wordX PF.cells) (wordY PF.cells) p M w R C) :
    ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      ∀ x : ℕ, w - d ≤ x → x ≤ w →
        (x ∈ natSet IH → p + x ∈ natSet IH) ∧ (p + x ∈ natSet CH → x ∈ natSet CH) := by
  have hmp : 1 ≤ (M - 1) * p := Nat.mul_pos (by omega) hp
  have hM1 : (M - 1) * p + p = M * p := by
    rw [← Nat.succ_mul]; congr 1; omega
  have wcs : WinCuts PF PH hm ((M - 1) * p) ((M - 1) * p + (d + 1)) :=
    winCuts_of_heights PF PH hS hm (Or.inr ⟨hmp, by omega, ha1, ha2⟩)
      ⟨by omega, by omega,
        by rw [show (M - 1) * p + (d + 1) - 1 = (M - 1) * p + d by omega]; exact hb1, hb2⟩
  have wcM : WinCuts PF PH hm (M * p) (M * p + (d + 1)) :=
    winCuts_of_heights PF PH hS hm (Or.inr ⟨by omega, by omega, hc1, hc2⟩)
      ⟨by omega, by omega, by rw [show M * p + (d + 1) - 1 = M * p + d by omega]; exact hd1, hd2⟩
  have wc0 : WinCuts PF PH hm 0 (d + 1) :=
    winCuts_of_heights PF PH hS hm (Or.inl rfl)
      ⟨by omega, by omega, by simpa using he1, he2⟩
  exact tied_trail_first_cuts PF PH hS hp hspan hd0 hdw hM hm wcs wcM wc0 hconjF hconjH hwfull hws
    hwM hcs hcsm hA1 hsrcSel
    (hsrcIncl_short PF hSW (by omega) hspan (by omega) (by omega) (by omega) hws)

end SkewRestorationClock.Cell
