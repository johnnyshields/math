/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2PoleBridge.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2LastCol
import SkewRestorationClock.Operators.Tied2PoleHst

/-!
# Starts of the mate at local `0` are starts of the source at local `0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): the poles of `c = D_{0,d}`.

`mate_start_src_start`: the `(0, d)` entries of the four gauged first rows (mate plain and turned, source
plain and turned) with no entry above `d` form the same unordered pair on the mate side and the source
side (`row0_extreme`, `enter_observed_first`, `corner_pair_eq`).  With `start_pole` (a color of span `d`
starting at the local position `0` is a pole of the `(0, d)` entry) and `colorStart_zero_of_pole` (the
converse), a color of span `d` with a start at local `0` of a mate reading has one at local `0` of a
source reading.  `startsColor_assoc_of_mem`: two colors starting at the same position of one board are
associates.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix

/-- **Two colors starting at the same position of a board are associates.** -/
theorem startsColor_assoc_of_mem {m : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I) {s s' : Lambda}
    {x : ℕ} (h : x ∈ startsColor e s) (h' : x ∈ startsColor e s') : Associated s s' := by
  obtain ⟨c, ⟨-, hc⟩, hcx⟩ := (mem_startsColor e s x).mp h
  obtain ⟨c', ⟨-, hc'⟩, hcx'⟩ := (mem_startsColor e s' x).mp h'
  have : c = c' := Subtype.ext (Fin.ext (hcx.trans hcx'.symm))
  subst this
  exact hc.trans hc'.symm

/-- **A color of span `d` starting at local `0` is a pole of the `(0, d)` entry.** -/
theorem start_pole {w : ℕ} (H : HeadBoard w) (E : PoleExp) (d : ℕ) (hdw : d < w + 1)
    (hb : (E.b : ℕ) = d) (hst : H.start E.s 0 = 1) : ¬ Regular (E.ι (H.L 0 ⟨d, hdw⟩)) := by
  intro hreg
  have h := simplePole_dDiag H E.hs E.hirr E.ι E.hι 0
  rw [hst] at h
  have e : dDiag H.L (E.b : ℕ) 0 = H.L 0 ⟨d, hdw⟩ := by
    unfold dDiag
    rw [dif_pos (by omega)]
    congr 1 <;> apply Fin.ext <;> simp [hb]
  rw [e] at h
  have h1 := h.coeff_neg_one
  rw [hreg.coeff_neg (by norm_num)] at h1
  simp at h1

theorem mate_start_src_start {m w a d : ℕ} {C I CF IF : Finset (Fin (m + 1))}
    {L LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I} {eF : CF ≃ IF}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hws : a + (w + 1) ≤ m + 1) (hi1 : 1 ≤ a) (hd0 : 0 < d) (hdw : d ≤ w)
    (ca : IsCut L a) (caw : IsCut L (a + (w + 1)))
    (ka : IsCut (antiT L) a) (kaw : IsCut (antiT L) (a + (w + 1)))
    (fa : IsCut LF a) (faw : IsCut LF (a + (w + 1)))
    (ga : IsCut (antiT LF) a) (gaw : IsCut (antiT LF) (a + (w + 1)))
    (cH0 : IsCut L (w + 1)) (cK0 : IsCut (antiT L) (w + 1)) (cF0 : IsCut LF (w + 1))
    (cG0 : IsCut (antiT LF) (w + 1))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF hF hws fa faw).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT hF h0F hlastF).1 hws ga gaw).L 0 y = 0)
    (hrP : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hws ca caw).L 0 y = 0)
    (hrM : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hws ka kaw).L 0 y = 0)
    (E : PoleExp) (hb : (E.b : ℕ) = d) :
    (HeadBoard.ofWindow he hweak hL hws ca caw).start E.s 0 = 1 ∨
        (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
          (board_antiT hL h0 hlast).1 hws ka kaw).start E.s 0 = 1 →
      (HeadBoard.ofWindow heF hwF hF hws fa faw).start E.s 0 = 1 ∨
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
          (board_antiT hF h0F hlastF).1 hws ga gaw).start E.s 0 = 1 := by
  classical
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hf, -⟩ := enter_observed_first hF hL h0F h0 hlastF hlast hχ hws fa faw cF0 ga gaw cG0 ca
    caw cH0 ka kaw cK0 hi1 hvar
  have hsum := dDiag_sum_of_first (a := a) (b := d) hdw hf
  have d0 : ∀ (A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField),
      dDiag A d 0 = A 0 ⟨d, by omega⟩ := by
    intro A
    unfold dDiag
    rw [dif_pos (by omega)]
    simp [Fin.ext_iff]
  rw [d0, d0, d0, d0] at hsum
  have gP := gauge_row0 (unitU m L jtSeries)⁻¹ (valueV m L jtSeries) (gauge_inv_const hL h0)
    (valueV_const hL h0) d (HeadBoard.ofWindow he hweak hL hws ca caw).L hrP
  have gM := gauge_row0 (unitU m (antiT L) jtSeries)⁻¹ (valueV m (antiT L) jtSeries)
    (gauge_inv_const hL' h0') (valueV_const hL' h0') d
    (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' hws ka kaw).L hrM
  have gS := gauge_row0 (unitU m LF jtSeries)⁻¹ (valueV m LF jtSeries) (gauge_inv_const hF h0F)
    (valueV_const hF h0F) d (HeadBoard.ofWindow heF hwF hF hws fa faw).L hrS
  have gT := gauge_row0 (unitU m (antiT LF) jtSeries)⁻¹ (valueV m (antiT LF) jtSeries)
    (gauge_inv_const hF' h0F') (valueV_const hF' h0F') d
    (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF) hF' hws ga gaw).L hrT
  rw [d0, d0] at gP gM gS gT
  rw [projOp_head he hweak hL h0 hws ca caw,
    projOp_head (turnPair_mono e he) (turnPair_weak e hweak) hL' h0' hws ka kaw,
    projOp_head heF hwF hF h0F hws fa faw,
    projOp_head (turnPair_mono eF heF) (turnPair_weak eF hwF) hF' h0F' hws ga gaw] at hsum
  rw [gP, gM, gS, gT] at hsum
  set HP := HeadBoard.ofWindow he hweak hL hws ca caw with hHP
  set HM := HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' hws ka kaw with hHM
  set HS := HeadBoard.ofWindow heF hwF hF hws fa faw with hHS
  set HT := HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF) hF' hws ga gaw with hHT
  set Dd := extendDer (letterDer ((⟨d, hd0⟩ : ℕ+) : ℕ)) with hDd
  have hsq : ∀ H : HeadBoard w, (∀ y : Fin (w + 1), d < (y : ℕ) → H.L 0 y = 0) →
      Dd (H.L 0 ⟨d, by omega⟩) = -(H.L 0 ⟨d, by omega⟩ ^ 2) := by
    intro H hH
    by_cases hx : H.L 0 ⟨d, by omega⟩ = 0
    · rw [hx]; simp
    · have h1 := row0_extreme H ⟨d, by omega⟩ hd0 hx (fun y' hy' => hH y' hy') ⟨d, hd0⟩ rfl
      have h3 := deriv_inv_of_deriv_one Dd h1
      rwa [inv_inv] at h3
  have hpair := corner_pair_eq Dd (hsq HP hrP) (hsq HM hrM) (hsq HS hrS) (hsq HT hrT) hsum
  have hdw' : d < w + 1 := by omega
  have key : ∀ (A B : HeadBoard w), (A.L 0 ⟨d, hdw'⟩ = B.L 0 ⟨d, hdw'⟩) →
      A.start E.s 0 = 1 → B.start E.s 0 = 1 := by
    intro A B hAB hA
    have hn := start_pole A E d hdw' hb hA
    rw [hAB] at hn
    by_contra hB
    apply hn
    by_contra hnr
    have hcs := colorStart_zero_of_pole B E d hd0 hdw' hnr
    apply hB
    unfold HeadBoard.start
    rw [if_pos hcs]
  intro hmate
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hmate with h | h
    · exact Or.inl (key _ _ h1 h)
    · exact Or.inr (key _ _ h2 h)
  · rcases hmate with h | h
    · exact Or.inr (key _ _ h1 h)
    · exact Or.inl (key _ _ h2 h)

end SkewRestorationClock.Operators
