/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TiedWordsC.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.SourceTied
import SkewRestorationClock.Cell.TiedWords
import SkewRestorationClock.Operators.Tied2TrailFirstC
import SkewRestorationClock.Operators.Tied2CornerEq
import SkewRestorationClock.Cell.TiedMid
import SkewRestorationClock.Cell.TiedSlots
import SkewRestorationClock.Operators.SpanHeadIncl

/-!
# The tied case from the source word, with the tied signature at the first internal head only

`firstHeadBetween_tied_words_c` is `firstHeadBetween_tied_words` with the tied signature
(`hspanp`, `hspanm`, `hA1`) at the first internal head `p` alone: the corners and the equal mate
corners at the last internal head `(M - 1) p` are carried from the head `p` through the equal source
windows (`mate_corner_eq_of_assoc`, `mate_corner_eq_transfer`, `corner_ne_zero_terminal`), and the
trailing zone is `tied_trail_first_corner`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Ribbon Matrix PowerSeries

/-- **The tied case for the first internal head: the tied signature at `p` and the source word.**
The inputs are exactly: `hspanp`, `hspanm`, `hA1` (the case hypothesis, at the first internal
head), `SourceTiedWords` and `TiedHeights`, `hconjF`, `hconjH` and `eq:free-first` (`hfree`). -/
theorem firstHeadBetween_tied_words_c {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {p M w d : ℕ} (hp : 1 ≤ p) (hsep : 2 * d + 1 ≤ w)
    (hspan : Prof.span PF = M * p + w) (hd0 : 0 < d) (hM : 2 ≤ M)
    (hm : Prof.span PH = Prof.span PF) (hSTW : SourceTiedWords PF p M w d)
    (hTH : TiedHeights PF p M w d)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hws : 1 * p + (d + 1) ≤ Prof.span PF + 1)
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
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH)
      CH IH)
    (h0 : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlast : Fin.last (Prof.span PF) ∉ IH)
    (hfree : ∀ x, rhoRow w (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 →
      blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p (w + 1) *ᵥ x =
        blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (M * p) (M * p)
          (w + 1) *ᵥ x) :
    FirstHeadBetween CH IH p (M * p) w (by omega)
      (by have := Nat.le_mul_of_pos_left p (show 0 < M by omega); omega)
      (by have := Nat.le_mul_of_pos_left p (show 0 < M by omega); omega) := by
  obtain ⟨-, -, -, -, -, -, hχ⟩ := span_head_boards_chi PF PH hS hm
  have hMp1 : 1 ≤ M * p := Nat.mul_pos (by omega) hp
  have hpM : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hpM2 : 2 * p ≤ M * p := Nat.mul_le_mul_right p hM
  have hMm : (M - 1) * p = M * p - p := Nat.sub_mul M 1 p ▸ by simp
  have hwwp : M * p + w - p = (M - 1) * p + w := by omega
  -- mate cuts at the first internal head and at the terminal head
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  have h0F := Prof.properPadded_zero_notMem PF
  have hlF := Prof.properPadded_last_notMem PF
  have transfer : ∀ q, 1 ≤ q → q ≤ Prof.span PF → heightB PF.cells (q - 1) = 1 →
      heightB PF.cells (Prof.span PF - q) = 1 →
      IsCut (hm ▸ Prof.properPaddedInverse PH) q := by
    intro q h1 h2 h3 h4
    obtain ⟨a1, a2⟩ := source_cuts_of_heights PF h1 h2 h3 h4
    exact (isCut_transfer hF hH h0F h0 hlF hlast hχ a1 a2).1
  have ca : IsCut (hm ▸ Prof.properPaddedInverse PH) p :=
    transfer p hp (by omega) hTH.p1
      (by rw [show Prof.span PF - p = M * p + w - p by omega]; exact hTH.p2)
  have caw : IsCut (hm ▸ Prof.properPaddedInverse PH) (p + (w + 1)) :=
    transfer (p + (w + 1)) (by omega) (by omega)
      (by rw [show p + (w + 1) - 1 = p + w by omega]; exact hTH.pw)
      (by rw [show Prof.span PF - (p + (w + 1)) = M * p - p - 1 by omega]; exact hTH.Mpp)
  have cb : IsCut (hm ▸ Prof.properPaddedInverse PH) (M * p) :=
    transfer (M * p) hMp1 (by omega) hTH.Mp
      (by rw [show Prof.span PF - M * p = w by omega]; exact hTH.w_)
  -- the three zones
  have hmid : ∀ x : ℕ, d < x → x < w - d →
      (x ∈ natSet IH → p + x ∈ natSet IH) ∧ (p + x ∈ natSet CH → x ∈ natSet CH) := by
    by_cases hw2 : 2 * d + 2 ≤ w
    · exact tied_mid_words PF PH hS (L := w - (2 * d + 2)) hp (by omega) hspan hd0 hM hm hSTW hTH
        hws hspanp hspanm hH h0 hlast hfree
    · intro x h1 h2; omega
  have wcs : WinCuts PF PH hm ((M - 1) * p) ((M - 1) * p + (d + 1)) := by
    refine winCuts_of_heights PF PH hS hm (Or.inr ⟨by rw [hMm]; omega, by omega, ?_, ?_⟩)
      ⟨by omega, by omega, ?_, ?_⟩
    · rw [hMm]; exact hTH.Mpp
    · rw [show Prof.span PF - (M - 1) * p = p + w by omega]; exact hTH.pw
    · rw [show (M - 1) * p + (d + 1) - 1 = M * p - p + d by omega]; exact hTH.Mpd
    · rw [show Prof.span PF - ((M - 1) * p + (d + 1)) = p + (w - d - 1) by omega]; exact hTH.pdL
  have hws' : (M - 1) * p + (d + 1) ≤ Prof.span PF + 1 := by omega
  have wc1 : WinCuts PF PH hm (1 * p) (1 * p + (d + 1)) := by
    refine winCuts_of_heights PF PH hS hm (Or.inr ⟨by omega, by omega, ?_, ?_⟩)
      ⟨by omega, by omega, ?_, ?_⟩
    · simpa using hTH.p1
    · rw [show Prof.span PF - 1 * p = M * p + w - p by omega]; exact hTH.p2
    · rw [show 1 * p + (d + 1) - 1 = p + d by omega]; exact hTH.pd
    · rw [show Prof.span PF - (1 * p + (d + 1)) = M * p + w - (p + d + 1) by omega]; exact hTH.pd'
  have wc0 : WinCuts PF PH hm 0 (d + 1) := by
    refine winCuts_of_heights PF PH hS hm (Or.inl rfl) ⟨by omega, by omega, ?_, ?_⟩
    · simpa using hTH.d_
    · rw [show Prof.span PF - (d + 1) = M * p + (w - d - 1) by omega]; exact hTH.JL
  have wcM : WinCuts PF PH hm (M * p) (M * p + (d + 1)) :=
    winCuts_of_heights PF PH hS hm (Or.inr ⟨hMp1, by omega, hTH.Mp,
      by rw [show Prof.span PF - M * p = w by omega]; exact hTH.w_⟩)
      ⟨by omega, by omega, by rw [show M * p + (d + 1) - 1 = M * p + d by omega]; exact hTH.J,
        by rw [show Prof.span PF - (M * p + (d + 1)) = w - d - 1 by omega]; exact hTH.dL⟩
  obtain ⟨hct, hctm⟩ := corner_ne_zero_of_span PF PH hS hm hd0 hws wc1 hspanp hspanm
  have hsrc1 := hsrcSel_of_neutral PF hspan hsep (j := 1) (j' := M - 1)
    le_rfl (by omega) (by omega) (by omega) hp hSTW.neutral hws hws'
  have hcc := mate_corner_eq_of_assoc PF PH hS hm hd0 hws wc1 hct hctm hA1
  have wcs : WinCuts PF PH hm ((M - 1) * p) ((M - 1) * p + (d + 1)) := by
    refine winCuts_of_heights PF PH hS hm (Or.inr ⟨by rw [hMm]; omega, by omega, ?_, ?_⟩)
      ⟨by omega, by omega, ?_, ?_⟩
    · rw [hMm]; exact hTH.Mpp
    · rw [show Prof.span PF - (M - 1) * p = p + w by omega]; exact hTH.pw
    · rw [show (M - 1) * p + (d + 1) - 1 = M * p - p + d by omega]; exact hTH.Mpd
    · rw [show Prof.span PF - ((M - 1) * p + (d + 1)) = p + (w - d - 1) by omega]; exact hTH.pdL
  have hcor := mate_corner_eq_transfer PF PH hS hm hd0 hws hws' wc1 wcs wc0 hsrc1 hcc
  obtain ⟨hcs, hcsm⟩ := corner_ne_zero_terminal PF PH hS hm (p := p) (M := M - 1) (s := 1) hd0 hws
    hws' wc1 wcs (by simpa using wc0) hct hctm hsrc1
  obtain ⟨R, C, hSW⟩ := hSTW.slots
  have hsrcSM := hsrcSel_of_neutral PF hspan hsep (j := M - 1) (j' := M)
    (by omega) (by omega) (by omega) le_rfl hp hSTW.neutral hws' (by omega)
  have htrail := tied_trail_first_corner PF PH hS hp hspan hd0 (by omega) hM hm wcs wcM wc0 hconjF
    hconjH (by omega) hws' (by omega) hcs hcsm hcor hsrcSM
    (hsrcIncl_short PF hSW (by omega) hspan (by omega) (by omega) (by omega) hws')
  exact firstHeadBetween_tied_slots PF PH hS hp hd0 hm (by omega) hws (by omega) (by omega)
    (by omega) hconjF hconjH hTH.p1
    (by rw [show Prof.span PF - p = M * p + w - p by omega]; exact hTH.p2) hTH.pd
    (by rw [show Prof.span PF - (p + (d + 1)) = M * p + w - (p + d + 1) by omega]; exact hTH.pd')
    hTH.d_ (by rw [show Prof.span PF - (d + 1) = M * p + (w - d - 1) by omega]; exact hTH.JL)
    hspanp hspanm hA1 hSW hM rfl (by omega) hH h0 hlast ca caw cb
    (htrail CH IH hH) hmid hfree

end SkewRestorationClock.Cell
