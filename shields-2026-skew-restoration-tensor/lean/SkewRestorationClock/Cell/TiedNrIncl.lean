/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TiedNrIncl.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.TiedNrCore
import SkewRestorationClock.Operators.Tied2RowsInitC
import SkewRestorationClock.Operators.Tied2ColsInitC
import SkewRestorationClock.Operators.Tied2InclZones
import SkewRestorationClock.Operators.Tied2InclSig

/-!
# The initial inclusion at the first internal head, from the four-site source word

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, the tied case) and «The end inclusions for ribbon outers» (`lem:tied`): "Thus the
first leading support is contained in the initial one and the trailing interval is unchanged [...].
On the middle interval [...] Apply `lem:stationary` on the single edge from 0 to 1 [...].  The
inclusion now follows on the entire head."

`incl_of_zones`: the inclusion `Incl w p` from the leading, middle and trailing zones.
`incl_tied_words_loc`: the three zones for the first internal head of a source whose neutrality is known at
the four sites only (`SourceTiedWordsLoc`), with the leading colors of the two mate readings given by the
equality of the two mate corners (`hcct`); the zones are `tied_rows_init_corner`, `tied_cols_init_corner`
(leading), `tied_mid_words_loc` (middle) and `tied_trail_first_corner` (trailing).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Ribbon Matrix PowerSeries

/-- **`Incl w p` from the three zones.** -/
theorem incl_of_zones {m d w p : ℕ} {C I : Finset (Fin (m + 1))} (hdw : d + 1 ≤ w)
    (hw0 : 0 + (w + 1) ≤ m + 1) (hb : p + (w + 1) ≤ m + 1)
    (hlI : ∀ x, x ≤ d → x ∈ natSet I → p + x ∈ natSet I)
    (hlC : ∀ x, x ≤ d → x ≠ 0 → p + x ∈ natSet C → x ∈ natSet C)
    (hmid : ∀ x : ℕ, d < x → x < w - d →
      (x ∈ natSet I → p + x ∈ natSet I) ∧ (p + x ∈ natSet C → x ∈ natSet C))
    (htr : ∀ x : ℕ, w - d ≤ x → x ≤ w →
      (x ∈ natSet I → p + x ∈ natSet I) ∧ (p + x ∈ natSet C → x ∈ natSet C)) :
    Incl w p hw0 hb C I := by
  rw [incl_iff hw0 hb]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hxw : (x : ℕ) ≤ w := by have := x.2; omega
    by_cases h1 : (x : ℕ) ≤ d
    · exact hlI x h1 hx
    · by_cases h2 : (x : ℕ) < w - d
      · exact (hmid x (by omega) h2).1 hx
      · exact (htr x (by omega) hxw).1 hx
  · have hxw : (x : ℕ) ≤ w := by have := x.2; omega
    by_cases hx0 : (x : ℕ) = 0
    · exact Or.inl hx0
    · right
      by_cases h1 : (x : ℕ) ≤ d
      · exact hlC x h1 hx0 hx
      · by_cases h2 : (x : ℕ) < w - d
        · exact (hmid x (by omega) h2).2 hx
        · exact (htr x (by omega) hxw).2 hx

/-- **The initial inclusion at the first internal head**, from `SourceTiedWordsLoc`, `TiedHeights`, the
conjugate diagrams `hconjF`, `hconjH`, the tied signature at the first internal head (`hspanp`,
`hspanm`), the equality of the two mate corners there (`hcct`) and `eq:free-first` (`hfree`). -/
theorem incl_tied_words_loc {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {p M w d : ℕ} (hp : 1 ≤ p) (hsep : 2 * d + 1 ≤ w)
    (hspan : Prof.span PF = M * p + w) (hd0 : 0 < d) (hM : 2 ≤ M)
    (hm : Prof.span PH = Prof.span PF) (hSTW : SourceTiedWordsLoc PF p M w d)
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
    (hcct : blk (hm ▸ Prof.properPaddedInverse PH) (1 * p) (1 * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (1 * p) (1 * p) (d + 1) 0 (Fin.last d))
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH)
      CH IH)
    (h0 : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlast : Fin.last (Prof.span PF) ∉ IH)
    (hfree : ∀ x, rhoRow w (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 →
      blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) p p (w + 1) *ᵥ x =
        blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (M * p) (M * p)
          (w + 1) *ᵥ x) :
    Incl w p (by omega)
      (by have := Nat.le_mul_of_pos_left p (show 0 < M by omega); omega) CH IH := by
  obtain ⟨-, -, -, -, -, -, hχ⟩ := span_head_boards_chi PF PH hS hm
  have hMp1 : 1 ≤ M * p := Nat.mul_pos (by omega) hp
  have hpM : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hpM2 : 2 * p ≤ M * p := Nat.mul_le_mul_right p hM
  have hMm : (M - 1) * p = M * p - p := Nat.sub_mul M 1 p ▸ by simp
  have hwwp : M * p + w - p = (M - 1) * p + w := by omega
  -- the three zones
  have hmid : ∀ x : ℕ, d < x → x < w - d →
      (x ∈ natSet IH → p + x ∈ natSet IH) ∧ (p + x ∈ natSet CH → x ∈ natSet CH) := by
    by_cases hw2 : 2 * d + 2 ≤ w
    · exact tied_mid_words_loc PF PH hS (L := w - (2 * d + 2)) hp (by omega) hspan hd0 hM hm hSTW hTH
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
  have hsrc1 := hsrcSel_of_neutral_loc PF hspan hsep (j := 1) (j' := M - 1)
    le_rfl (by omega) (by omega) (by omega) (Or.inl rfl) (Or.inr (Or.inl rfl)) hp hSTW.neutral hws hws'
  have hcc := hcct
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
  have hsrcSM := hsrcSel_of_neutral_loc PF hspan hsep (j := M - 1) (j' := M)
    (by omega) (by omega) (by omega) le_rfl (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hp
    hSTW.neutral hws' (by omega)
  have htrail := tied_trail_first_corner PF PH hS hp hspan hd0 (by omega) hM hm wcs wcM wc0 hconjF
    hconjH (by omega) hws' (by omega) hcs hcsm hcor hsrcSM
    (hsrcIncl_short PF hSW (by omega) hspan (by omega) (by omega) (by omega) hws')

  have wc0' : WinCuts PF PH hm (0 * p) (d + 1) := by simpa using wc0
  have hIncl1 := hsrcIncl_short PF hSW (by omega) hspan (by omega) (by omega) (by omega) hws
  have hbm1 : 1 * p + (d + 1) ≤ Prof.span PF := by omega
  obtain ⟨hlP, -⟩ := tied_rows_init_corner PF PH hS hp hd0 (le_refl 1) hm hws hbm1 hconjF hconjH
    wc1 wc0' hct hctm hcc hIncl1 CH IH hH
  obtain ⟨hclP, -⟩ := tied_cols_init_corner PF PH hS hd0 hm hws wc1 wc0' hct hctm hcc hIncl1
    CH IH hH
  have hlI := zone_lead IH (by omega) hws hlP
  have hlC := zone_lead_rev CH hclP
  refine incl_of_zones (by omega) _ _ (fun x hx h => ?_) (fun x hx hx0 h => ?_) hmid
    (htrail CH IH hH)
  · have := hlI x hx h
    rwa [one_mul] at this
  · rw [← one_mul p] at h
    exact hlC x hx hx0 h

end SkewRestorationClock.Cell
