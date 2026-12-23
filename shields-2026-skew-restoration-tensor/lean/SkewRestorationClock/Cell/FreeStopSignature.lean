/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopSignature.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopUnique
import SkewRestorationClock.Operators.UniqueEndSpan
import SkewRestorationClock.Cell.FreeFirstData

/-!
# The first-row signature at a window from a single source entry

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`, the first-row
signature calculation): the largest signature of the first row occurs once in the source pair, so
the first rows of the two mate heads differ at the largest span.

`row0_mate_ne_of_ne`: for heads `HP`, `HM` (mate) and `HS`, `HT` (source), whose bare first rows
vanish above `y > 0`, with `HP.L 0 y + HM.L 0 y = HS.L 0 y + HT.L 0 y` and the source entries at `y`
distinct, the mate entries at `y` differ.  The extreme first-row entry `x` has a monic reciprocal in
the letter of span `y` (`row0_extreme`), so the letter derivative is `∂ x = -x^2` (also at `x = 0`).
Applying `∂` to the paired sum with `2 a = α + β` gives `(α - β)^2 = 0` for the common mate value `a`.
This covers a single source entry (the other is zero) and two distinct ones.

`firstRowSigAt_of_data`, `firstRowSigAt_mirror_of_data`: the first rows of the two readings of the mate
board agree above `d` and differ at `d`, at the window `s` and at the mirror window `s'`, from the
bare first rows of the source heads (vanishing above `d`, distinct at `d`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

/-- **The letter derivative of an extreme first-row entry**: `∂ x = -x^2` for the entry at `y` of a
head whose first row vanishes above `y`. -/
theorem row0_entry_der {w : ℕ} (H : HeadBoard w) (y : Fin (w + 1)) (hy : 0 < (y : ℕ))
    (hH : ∀ y' : Fin (w + 1), (y : ℕ) < (y' : ℕ) → H.L 0 y' = 0) (ℓ : ℕ+)
    (hℓ : (ℓ : ℕ) = (y : ℕ)) :
    extendDer (letterDer ℓ) (H.L 0 y) = -(H.L 0 y) ^ 2 := by
  by_cases hx : H.L 0 y = 0
  · rw [hx]; simp
  · have e := row0_extreme H y hy hx hH ℓ hℓ
    set D : DerOn LambdaField := extendDer (letterDer ℓ) with hD
    have h1 : D (1 : LambdaField) = 0 := by
      have := derOn_intCast D 1
      simpa using this
    have hl := Strip.derOn_mul D (H.L 0 y) (H.L 0 y)⁻¹
    rw [mul_inv_cancel₀ hx, h1, e] at hl
    -- `0 = x * 1 + x⁻¹ * D x`
    have : D (H.L 0 y) = -(H.L 0 y) ^ 2 := by
      field_simp at hl
      linear_combination -hl
    exact this

/-- **The mate entries at the largest span differ when the source entries there differ.** -/
theorem row0_mate_ne_of_ne {w : ℕ} (HP HM HS HT : HeadBoard w) (y : Fin (w + 1))
    (hy : 0 < (y : ℕ))
    (hP : ∀ y' : Fin (w + 1), (y : ℕ) < (y' : ℕ) → HP.L 0 y' = 0)
    (hM : ∀ y' : Fin (w + 1), (y : ℕ) < (y' : ℕ) → HM.L 0 y' = 0)
    (hS : ∀ y' : Fin (w + 1), (y : ℕ) < (y' : ℕ) → HS.L 0 y' = 0)
    (hT : ∀ y' : Fin (w + 1), (y : ℕ) < (y' : ℕ) → HT.L 0 y' = 0)
    (hsum : HP.L 0 y + HM.L 0 y = HS.L 0 y + HT.L 0 y)
    (hne : HS.L 0 y ≠ HT.L 0 y) :
    HP.L 0 y ≠ HM.L 0 y := by
  intro heq
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ+, (ℓ : ℕ) = (y : ℕ) := ⟨⟨(y : ℕ), hy⟩, rfl⟩
  have dP := row0_entry_der HP y hy hP ℓ hℓ
  have dS := row0_entry_der HS y hy hS ℓ hℓ
  have dT := row0_entry_der HT y hy hT ℓ hℓ
  rw [← heq] at hsum
  have hd := congrArg (extendDer (letterDer ℓ)) hsum
  rw [map_add, map_add, dP, dS, dT] at hd
  apply hne
  have hsq : (HS.L 0 y - HT.L 0 y) ^ 2 = 0 := by
    linear_combination 2 * hd + (HS.L 0 y + HT.L 0 y + 2 * HP.L 0 y) * hsum
  exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp hsq)

/-- **The first-row signature at a window from distinct source entries** (`lem:unique-end`).  For the
mate board `L` with the source board `LF` paired at the window `a` (the hypotheses of
`mate_row0_vanish`): if the bare first rows of the source heads vanish above `d`, and exactly one of
their entries at `d` are distinct, the first rows of the two readings of `L` agree above `d` and differ
at `d`. -/
theorem firstRowSigAt_of_source_ne {m w a d : ℕ} {C I CF IF : Finset (Fin (m + 1))}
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
    (hws : a + (w + 1) ≤ m + 1) (hi1 : 1 ≤ a)
    (ca : IsCut L a) (caw : IsCut L (a + (w + 1)))
    (ka : IsCut (antiT L) a) (kaw : IsCut (antiT L) (a + (w + 1)))
    (fa : IsCut LF a) (faw : IsCut LF (a + (w + 1)))
    (ga : IsCut (antiT LF) a) (gaw : IsCut (antiT LF) (a + (w + 1)))
    (cH0 : IsCut L (w + 1)) (cK0 : IsCut (antiT L) (w + 1)) (cF0 : IsCut LF (w + 1))
    (cG0 : IsCut (antiT LF) (w + 1))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (hd : 0 < d) (hdw : d < w + 1)
    (hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF hF hws fa faw).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT hF h0F hlastF).1 hws ga gaw).L 0 y = 0)
    (hne : (HeadBoard.ofWindow heF hwF hF hws fa faw).L 0 ⟨d, hdw⟩ ≠
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT hF h0F hlastF).1 hws ga gaw).L 0 ⟨d, hdw⟩) :
    FirstRowSigAt L w a d hdw := by
  classical
  obtain ⟨hvP, hvM⟩ := mate_row0_vanish he hweak hL h0 hlast heF hwF hF h0F hlastF hχ hws hi1 ca
    caw ka kaw fa faw ga gaw cH0 cK0 cF0 cG0 hvar hrS hrT
  refine ⟨firstRowSigAt_agree_of_bare L hws ca caw ka kaw (fun y hy => hvP y hy)
    (fun y hy => hvM y hy), ?_⟩
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hf, -⟩ := enter_observed_first hF hL h0F h0 hlastF hlast hχ hws fa faw cF0 ga gaw cG0 ca
    caw cH0 ka kaw cK0 hi1 hvar
  have hdw' : d ≤ w := by omega
  set HP := HeadBoard.ofWindow he hweak hL hws ca caw with hHP
  set HM := HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' hws ka kaw with hHM
  set HS := HeadBoard.ofWindow heF hwF hF hws fa faw with hHS
  set HT := HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF) hF' hws ga gaw
    with hHT
  have hsum : dDiag (mulMat w (unitU m L jtSeries)⁻¹ * HP.L * mulMat w (valueV m L jtSeries)) d 0 +
      dDiag (mulMat w (unitU m (antiT L) jtSeries)⁻¹ * HM.L *
        mulMat w (valueV m (antiT L) jtSeries)) d 0 =
      dDiag (mulMat w (unitU m LF jtSeries)⁻¹ * HS.L * mulMat w (valueV m LF jtSeries)) d 0 +
      dDiag (mulMat w (unitU m (antiT LF) jtSeries)⁻¹ * HT.L *
        mulMat w (valueV m (antiT LF) jtSeries)) d 0 := by
    rw [← projOp_head he hweak hL h0 hws ca caw,
      ← projOp_head (turnPair_mono e he) (turnPair_weak e hweak) hL' h0' hws ka kaw,
      ← projOp_head heF hwF hF h0F hws fa faw,
      ← projOp_head (turnPair_mono eF heF) (turnPair_weak eF hwF) hF' h0F' hws ga gaw]
    exact dDiag_sum_of_first hdw' hf
  have d0 : ∀ (A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField),
      dDiag A d 0 = A 0 ⟨d, hdw⟩ := by
    intro A
    unfold dDiag
    rw [dif_pos (by omega)]
    simp [Fin.ext_iff]
  have g := fun (H : HeadBoard w) (u v : LambdaField⟦X⟧) (hu : constantCoeff u = 1)
      (hv : constantCoeff v = 1) (hr : ∀ y' : Fin (w + 1), d < (y' : ℕ) → H.L 0 y' = 0) =>
    gauge_row0 u v hu hv d H.L hr
  rw [g HP _ _ (gauge_inv_const hL h0) (valueV_const hL h0) hvP,
    g HM _ _ (gauge_inv_const hL' h0') (valueV_const hL' h0') hvM,
    g HS _ _ (gauge_inv_const hF h0F) (valueV_const hF h0F) hrS,
    g HT _ _ (gauge_inv_const hF' h0F') (valueV_const hF' h0F') hrT, d0, d0, d0, d0] at hsum
  have hne := row0_mate_ne_of_ne HP HM HS HT ⟨d, hdw⟩ hd hvP hvM hrS hrT hsum hne
  rw [projOp_head he hweak hL h0 hws ca caw,
    projOp_head (turnPair_mono e he) (turnPair_weak e hweak) hL' h0' hws ka kaw]
  have e1 := g HP _ _ (gauge_inv_const hL h0) (valueV_const hL h0) hvP
  have e2 := g HM _ _ (gauge_inv_const hL' h0') (valueV_const hL' h0') hvM
  rw [d0, d0] at e1 e2
  intro hh
  apply hne
  rw [← e1, ← e2]
  exact hh

variable {m w s s' : ℕ}

/-- The cuts of a board and of its turn at a window give those at the mirror window. -/
theorem mirror_cuts_of_cuts (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hmws : s + (w + 1) + s' = m + 1)
    (c1 : IsCut L s) (c2 : IsCut L (s + (w + 1)))
    (k1 : IsCut (antiT L) s) (k2 : IsCut (antiT L) (s + (w + 1))) :
    IsCut L s' ∧ IsCut L (s' + (w + 1)) ∧ IsCut (antiT L) s' ∧
      IsCut (antiT L) (s' + (w + 1)) := by
  have e1 : m + 1 - s' = s + (w + 1) := by omega
  have e2 : m + 1 - (s' + (w + 1)) = s := by omega
  refine ⟨?_, ?_, isCut_antiT_of L (by rw [e1]; exact c2),
    isCut_antiT_of L (by rw [e2]; exact c1)⟩
  · have := isCut_antiT_of (antiT L) (d := s') (by rw [e1]; exact k2)
    rwa [Operators.antiT_antiT] at this
  · have := isCut_antiT_of (antiT L) (d := s' + (w + 1)) (by rw [e2]; exact k1)
    rwa [Operators.antiT_antiT] at this

/-- **The first-row signature at the window `s` of the mate board from a single source entry.** -/
theorem firstRowSigAt_of_data (D : EnterBoardData m w s) {d : ℕ} (hd : 0 < d) (hdw : d < w + 1)
    {e : D.CH ≃ D.IH}
    (he : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0)
    (hne : (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 ⟨d, hdw⟩ ≠
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 ⟨d, hdw⟩) :
    FirstRowSigAt D.LH w s d hdw :=
  firstRowSigAt_of_source_ne he hweak D.hH D.h0H D.hlastH heF hwF D.hF D.h0F D.hlastF D.hχ
    D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0 D.cK0 D.cF0 D.cG0
    (fun k hk1 hkm => by
      obtain ⟨Dk, hD⟩ := Ribbon.exists_variation m k hk1 hkm
      exact ⟨Dk, hD⟩) hd hdw hrS hrT hne

/-- **The first-row signature at the mirror window `s'` from a single source entry.** -/
theorem firstRowSigAt_mirror_of_data (D : EnterBoardData m w s) (hmws : s + (w + 1) + s' = m + 1)
    (hs' : 1 ≤ s') {d : ℕ} (hd : 0 < d) (hdw : d < w + 1)
    {e : D.CH ≃ D.IH}
    (he : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hws' : s' + (w + 1) ≤ m + 1)
    (hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF D.hF hws' (mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2).1
        (mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2).2.1).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 hws'
        (mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2).2.2.1
        (mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2).2.2.2).L 0 y = 0)
    (hne : (HeadBoard.ofWindow heF hwF D.hF hws'
        (mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2).1
        (mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2).2.1).L 0 ⟨d, hdw⟩ ≠
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 hws'
        (mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2).2.2.1
        (mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2).2.2.2).L 0 ⟨d, hdw⟩) :
    FirstRowSigAt D.LH w s' d hdw :=
  have hH := mirror_cuts_of_cuts D.LH hmws D.cH1 D.cH2 D.cK1 D.cK2
  have hF := mirror_cuts_of_cuts D.LF hmws D.cF1 D.cF2 D.cG1 D.cG2
  firstRowSigAt_of_source_ne he hweak D.hH D.h0H D.hlastH heF hwF D.hF D.h0F D.hlastF D.hχ
    hws' hs' hH.1 hH.2.1 hH.2.2.1 hH.2.2.2 hF.1 hF.2.1 hF.2.2.1 hF.2.2.2 D.cH0 D.cK0 D.cF0 D.cG0
    (fun k hk1 hkm => by
      obtain ⟨Dk, hD⟩ := Ribbon.exists_variation m k hk1 hkm
      exact ⟨Dk, hD⟩) hd hdw hrS hrT hne

end SkewRestorationClock.Cell
