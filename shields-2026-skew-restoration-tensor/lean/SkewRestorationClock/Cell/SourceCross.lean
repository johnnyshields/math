/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceCross.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.SourceTied
import SkewRestorationClock.Operators.TiedCross

/-!
# The crossing counts of the source windows from the tied signature

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:tied`): "Use the pole of the shorter whole at `h_d` on the leading interval."

`cross_lead_of_signature`, `cross_trail_of_signature`: from the tied signature at the first internal
head (`hspanp`, `hspanm`: the mate's leading window spans in both readings), the neutral head lists
of the source and the heights, the source board has no cut inside the leading window of the head
`M` (turned read) and inside the trailing window of the head `0`.  These are the fields `crossLead`,
`crossTrail` of `SourceTiedWords` for the sorted pairing of the proper board of the source.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Ribbon Matrix PowerSeries

/-- **The crossing counts of the source windows, both directions.** -/
theorem cross_of_signature {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {p M w d : ℕ} (hp : 1 ≤ p) (hsep : 2 * d + 1 ≤ w)
    (hspan : Prof.span PF = M * p + w) (hd0 : 0 < d) (hM : 2 ≤ M)
    (hm : Prof.span PH = Prof.span PF) (hSN : SourceNeutral PF p M w d)
    (hTH : TiedHeights PF p M w d) (hws : 1 * p + (d + 1) ≤ Prof.span PF + 1)
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws CH ∧ Fin.last d ∈ winSel (1 * p) d hws IH ∧
        NoStart (winSel (1 * p) d hws CH) (winSel (1 * p) d hws IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (1 * p) d hws CH' ∧ Fin.last d ∈ winSel (1 * p) d hws IH' ∧
        NoStart (winSel (1 * p) d hws CH') (winSel (1 * p) d hws IH'))
    (eF : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (heF : ∀ c c' : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < (c' : Fin (Prof.span PF + 1)) →
        ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF c' : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ)) :
    (∀ j, 0 < j → j ≤ d → 0 < cross eF (M * p + j)) ∧
      (∀ k, 0 < k → k ≤ d → 0 < cross eF (w - d + k)) := by
  have hpM2 : 2 * p ≤ M * p := Nat.mul_le_mul_right p hM
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  have h0F := Prof.properPadded_zero_notMem PF
  have hlF := Prof.properPadded_last_notMem PF
  obtain ⟨hF2, h0F2, hlF2⟩ := board_antiT hF h0F hlF
  have heFT := turnPair_mono eF heF
  have hwFT := turnPair_weak eF hweak
  have cz : ∀ {q : ℕ}, IsCut (Prof.properPaddedInverse PF) q → cross eF q = 0 := fun h =>
    cross_zero_of (balanced_of_isCut heF hweak hF h)
  have hcutq : ∀ q, 1 ≤ q → q ≤ Prof.span PF → heightB PF.cells (q - 1) = 1 →
      heightB PF.cells (Prof.span PF - q) = 1 → cross eF q = 0 := fun q h1 h2 h3 h4 =>
    cz (source_cuts_of_heights PF h1 h2 h3 h4).1
  -- cuts of the source at `p`, `M p`, `w - d`, `(M - 1) p + (w - d)`
  have cp : cross eF p = 0 := hcutq p hp (by omega) hTH.p1
    (by rw [show Prof.span PF - p = M * p + w - p by omega]; exact hTH.p2)
  have cMp : cross eF (M * p) = 0 := hcutq (M * p) (by omega) (by omega) hTH.Mp
    (by rw [show Prof.span PF - M * p = w by omega]; exact hTH.w_)
  have cwd : cross eF (w - d) = 0 := hcutq (w - d) (by omega) (by omega)
    hTH.dL
    (by rw [show Prof.span PF - (w - d) = M * p + d by omega]; exact hTH.J)
  have cMw : cross eF ((M - 1) * p + (w - d)) = 0 := by
    have hMm : (M - 1) * p = M * p - p := Nat.sub_mul M 1 p ▸ by simp
    refine hcutq _ (by omega) (by omega) ?_ ?_
    · rw [show (M - 1) * p + (w - d) - 1 = M * p + w - (p + d + 1) by omega]; exact hTH.pd'
    · rw [show Prof.span PF - ((M - 1) * p + (w - d)) = p + d by omega]; exact hTH.pd
  -- positivity in the leading window of the first internal head
  have wcs : WinCuts PF PH hm (1 * p) (1 * p + (d + 1)) := by
    refine winCuts_of_heights PF PH hS hm (Or.inr ⟨by omega, by omega, ?_, ?_⟩)
      ⟨by omega, by omega, ?_, ?_⟩
    · simpa using hTH.p1
    · rw [show Prof.span PF - 1 * p = M * p + w - p by omega]; exact hTH.p2
    · rw [show 1 * p + (d + 1) - 1 = p + d by omega]; exact hTH.pd
    · rw [show Prof.span PF - (1 * p + (d + 1)) = M * p + w - (p + d + 1) by omega]; exact hTH.pd'
  have wc0 : WinCuts PF PH hm (0 * p) (d + 1) := by
    refine winCuts_of_heights PF PH hS hm (Or.inl (by simp)) ⟨by omega, by omega, ?_, ?_⟩
    · simpa using hTH.d_
    · rw [show Prof.span PF - (d + 1) = M * p + (w - d - 1) by omega]; exact hTH.JL
  obtain ⟨hcP, hcT⟩ := source_cross_pos p PF PH hS 1 hm wcs wc0 hd0 hws hspanp hspanm eF heF hweak
  constructor
  · intro j hj0 hjd
    have hwM : M * p + 0 + (d + 1) ≤ Prof.span PF + 1 := by omega
    have hwt : 1 * p + 0 + (d + 1) ≤ Prof.span PF + 1 := by omega
    obtain ⟨hC, hI⟩ := winSel_eq_of_headLists PF (p := p) (w := w) (j := M) (j' := 1) (r₀ := 0)
      (len := d) hwM hwt (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun q _ hq => by
        have := hSN.terminal q (by omega)
        exact ⟨this.1, this.2⟩)
    have := cross_win_eq eF hweak (a := M * p + 0) (a' := 1 * p + 0) (w := d) hwM hwt
      (by simpa using cMp) (by simpa using cp) hC hI (k := j) (by omega)
    simp only [add_zero, one_mul] at this
    rw [this]
    exact hcP (p + j) (by omega) (by omega)
  · intro k hk0 hkd
    have hw0' : 0 * p + (w - d) + (d + 1) ≤ Prof.span PF + 1 := by omega
    have hwT' : (M - 1) * p + (w - d) + (d + 1) ≤ Prof.span PF + 1 := by
      have : (M - 1) * p + p = M * p := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    have hneu : ∀ q, d + 1 ≤ q → q ≤ w → (M - 1 : ℕ) ≥ 1 →
        ((q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 0).1 ↔
            q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w (M - 1)).1) ∧
          (q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w 0).2 ↔
            q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w (M - 1)).2)) := by
      intro q hq1 hq2 hM1
      obtain ⟨a0, a1⟩ := hSN.initial q hq1
      rw [hSN.neutral (M - 1) hM1 (by omega)]
      exact ⟨a0, a1⟩
    obtain ⟨hC, hI⟩ := winSel_eq_of_headLists PF (p := p) (w := w) (j := 0) (j' := M - 1)
      (r₀ := w - d) (len := d) hw0' hwT' (by omega) (by
        have := Nat.mul_pos (show 0 < M - 1 by omega) hp; omega) (by omega) (by
        have : (M - 1) * p + p = M * p := by rw [← Nat.succ_mul]; congr 1; omega
        omega) (by omega) (fun q h1 h2 => hneu q (by omega) (by omega) (by omega))
    have e1 := cross_win_eq eF hweak (a := 0 * p + (w - d)) (a' := (M - 1) * p + (w - d)) (w := d)
      hw0' hwT' (by simpa using cwd) cMw hC hI (k := k) (by omega)
    rw [zero_mul, zero_add] at e1
    rw [e1]
    have hq := hcT (p + d + 1 - k) (by omega) (by omega)
    rw [cross_turn] at hq
    have : Prof.span PF + 1 - (p + d + 1 - k) = (M - 1) * p + (w - d) + k := by
      have : (M - 1) * p + p = M * p := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    rwa [this] at hq

end SkewRestorationClock.Cell
