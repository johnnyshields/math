/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2LastCol.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndSpanBoard
import SkewRestorationClock.Operators.HeadsSrcCorner
import SkewRestorationClock.Operators.Tied2Data
import SkewRestorationClock.Operators.StarDuality
import SkewRestorationClock.Operators.Tied2Oriented
import SkewRestorationClock.Operators.Tied2UniqueChart

/-!
# The first-row entry of `D = B^+ - B^-` at the largest span is nonzero

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:lower-entry`): "\(r\) has last nonzero entry at \(d>0\)".

`d0_entry_ne_of_distinct`: the `(0, d)` entries of the bare first rows of the two mate readings and of the two
source readings at a window, all with no entry above `d` in the first row, each satisfy `∂_{h_d} x = -x^2`
(`row0_extreme`), and the paired sums agree (`enter_observed_first`), so by `corner_pair_eq` the pair of mate
entries is the pair of source entries.  If the source entries differ, so do the mate entries, i.e. the
`(0, d)` entry of `D` is nonzero.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix

theorem d0_entry_ne_of_distinct {m w a d : ℕ} {C I CF IF : Finset (Fin (m + 1))}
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
    (hFne : blk LF a a (w + 1) 0 ⟨d, by omega⟩ ≠ blk (antiT LF) a a (w + 1) 0 ⟨d, by omega⟩) :
    (blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m (antiT L) jtSeries) a a (w + 1))
      0 ⟨d, by omega⟩ ≠ 0 := by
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
  have hP : (blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m (antiT L) jtSeries) a a (w + 1))
      0 ⟨d, by omega⟩ = HP.L 0 ⟨d, by omega⟩ - HM.L 0 ⟨d, by omega⟩ := by
    rw [Matrix.sub_apply, projOp_head he hweak hL h0 hws ca caw,
      projOp_head (turnPair_mono e he) (turnPair_weak e hweak) hL' h0' hws ka kaw, gP, gM]
  rw [hP]
  intro h0'
  have hPM : HP.L 0 ⟨d, by omega⟩ = HM.L 0 ⟨d, by omega⟩ := sub_eq_zero.mp h0'
  apply hFne
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · show HS.L 0 ⟨d, by omega⟩ = HT.L 0 ⟨d, by omega⟩
    rw [← h1, ← h2]; exact hPM
  · show HS.L 0 ⟨d, by omega⟩ = HT.L 0 ⟨d, by omega⟩
    rw [← h1, ← h2]; exact hPM.symm

/-- **`UniqueLastColumn` at a window from the first-row entry of `D` at the reflected window.**  The
difference `D_a` of the principal blocks at the window `a` has its first row vanishing above `d` and the
entry `d` nonzero (`hz`, `hd`); then `D_{a'} = -D_a^*` at the reflected window `a'` has last column of order
exactly `w - d` (`diff_dual`, `lastCol_of_dual`), and `D_{a'}` itself has the entry `(0, d)` nonzero
(`hd'`). -/
theorem uniqueLastColumn_of_dual {m w a a' d : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (hmwa : a + (w + 1) + a' = m + 1)
    (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1))) (k1 : IsCut (antiT L) a')
    (k2 : IsCut (antiT L) (a' + (w + 1))) (c1' : IsCut L a') (c2' : IsCut L (a' + (w + 1)))
    (k1' : IsCut (antiT L) a) (k2' : IsCut (antiT L) (a + (w + 1)))
    (hU : constantCoeff (unitU m L jtSeries) ≠ 0)
    (hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0) (hdw : d ≤ w)
    (hz : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m (antiT L) jtSeries) a a (w + 1)) 0 y = 0)
    (hd : (blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m (antiT L) jtSeries) a a (w + 1))
      0 ⟨d, by omega⟩ ≠ 0)
    (hd' : (blk (projOp m L jtSeries) a' a' (w + 1) - blk (projOp m (antiT L) jtSeries) a' a' (w + 1))
      0 ⟨d, by omega⟩ ≠ 0) :
    (blk (projOp m L jtSeries) a' a' (w + 1) 0 - blk (projOp m (antiT L) jtSeries) a' a' (w + 1) 0)
        ⟨d, by omega⟩ ≠ 0 ∧
      (∀ i : Fin (w + 1), (i : ℕ) < w - d →
        (blk (projOp m L jtSeries) a' a' (w + 1) - blk (projOp m (antiT L) jtSeries) a' a' (w + 1))
          i (Fin.last w) = 0) ∧
      (blk (projOp m L jtSeries) a' a' (w + 1) - blk (projOp m (antiT L) jtSeries) a' a' (w + 1))
        ⟨w - d, by omega⟩ (Fin.last w) ≠ 0 := by
  have hdual := diff_dual (w := w) hmwa c1 c2 k1 k2 c1' c2' k1' k2' hU hU'
  have hW : constantCoeff (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [map_mul, map_mul, constantCoeff_jtSeries, one_mul]
    exact mul_ne_zero hU hU'
  obtain ⟨h1, h2⟩ := lastCol_of_dual hW _ _ hdual hdw hz hd
  exact ⟨hd', h1, h2⟩

/-- **`UniqueLastColumn` at every internal window from the distinctness of the source corners.**  The first
rows of the internal source heads vanish above `d` (`hrowS`) and the `(0, d)` entries of the two source
readings at the head `t` differ (`hFne`: the largest signature occurs once). -/
theorem uniqueLastColumn_chart {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D) {d : ℕ} (hd0 : 0 < d) (hdw : d ≤ χ.ω.width)
    (hrowS : ∀ t', (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t' = j * p) → ∀ y : Fin (χ.ω.width + 1),
      d < (y : ℕ) →
      blk (Prof.properPaddedInverse PF) t' t' (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) t' t' (χ.ω.width + 1) 0 y = 0)
    (hFne : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (χ.ω.width + 1) 0 ⟨d, by omega⟩ ≠
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (χ.ω.width + 1) 0 ⟨d, by omega⟩) :
    ∀ t', 1 ≤ t' → t' < span χ.D →
      UniqueLastColumn (hm ▸ Prof.properPaddedInverse PH) χ.ω.width (t' * p) d := by
  classical
  intro t' ht1' ht'
  obtain ⟨hmM, hp1, hM2, h0Fset, hχc⟩ := chart_loss_data hχ hF' PF PH v hFeq hS hm
  obtain ⟨hm', cutsF, cutsG, cutsH, cutsK⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨e1, e2⟩ := padded_sel_unique hF hF0
  subst e1 e2
  obtain ⟨e3, e4⟩ := padded_sel_unique hH hH0
  subst e3 e4
  have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span PF →
      ∃ D : DerL, IsVariation D (Prof.span PF) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    exists_variation (Prof.span PF)
  have hz : ∀ (L : Matrix (Fin (Prof.span PF + 1)) (Fin (Prof.span PF + 1)) LambdaField),
      (∀ t, (∃ j, j ≤ span χ.D ∧ t = j * p) → IsCut L t ∧ IsCut L (t + (χ.ω.width + 1))) →
      IsCut L (χ.ω.width + 1) := fun L h => by simpa using (h 0 ⟨0, by omega, by simp⟩).2
  obtain ⟨hL', h0', hl'⟩ := board_antiT hH h0H0 hlH0
  have heT := turnPair_mono eH heH
  have hwT := turnPair_weak eH hwH
  -- the data at an internal window `j p`
  have key : ∀ j, 1 ≤ j → j < span χ.D →
      (∀ y : Fin (χ.ω.width + 1), d < (y : ℕ) →
        (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (j * p) (j * p)
            (χ.ω.width + 1) -
          blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) (j * p)
            (j * p) (χ.ω.width + 1)) 0 y = 0) ∧
      (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (j * p) (j * p)
            (χ.ω.width + 1) -
          blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) (j * p)
            (j * p) (χ.ω.width + 1)) 0 ⟨d, by omega⟩ ≠ 0 := by
    intro j hj1 hjM
    have hj : ∃ j', j' ≤ span χ.D ∧ j * p = j' * p := ⟨j, hjM.le, rfl⟩
    have hws : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
      have := Nat.mul_le_mul_right p hjM.le; omega
    have hpos : 1 ≤ j * p := Nat.mul_pos (by omega) (by omega)
    have mr := mate_row0_vanish (d := d) heH hwH hH h0H0 hlH0 heF hwF hF h0F0 hlF0 hχc hws hpos
      (cutsH _ hj).1 (cutsH _ hj).2 (cutsK _ hj).1 (cutsK _ hj).2 (cutsF _ hj).1 (cutsF _ hj).2
      (cutsG _ hj).1 (cutsG _ hj).2 (hz _ cutsH) (hz _ cutsK) (hz _ cutsF) (hz _ cutsG) hvar
      (fun y hy => (hrowS _ ⟨j, hj1, hjM, rfl⟩ y hy).1)
      (fun y hy => (hrowS _ ⟨j, hj1, hjM, rfl⟩ y hy).2)
    have r1 := gauged_row0_zero (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)⁻¹
      (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
      (HeadBoard.ofWindow heH hwH hH hws (cutsH _ hj).1 (cutsH _ hj).2).L d mr.1
    have r2 := gauged_row0_zero
      (unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)⁻¹
      (valueV (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
      (HeadBoard.ofWindow heT hwT hL' hws (cutsK _ hj).1 (cutsK _ hj).2).L d mr.2
    rw [← projOp_head heH hwH hH h0H0 hws (cutsH _ hj).1 (cutsH _ hj).2] at r1
    rw [← projOp_head heT hwT hL' h0' hws (cutsK _ hj).1 (cutsK _ hj).2] at r2
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [Matrix.sub_apply, r1 y hy, r2 y hy, sub_zero]
    · -- the corners differ at every internal head
      obtain ⟨q1, q2⟩ := blk_head_eq hχ hF' hD PF PH v hFeq hS hm hw0 hnosp ht1 ht hj1 hjM
      have hFj : blk (Prof.properPaddedInverse PF) (j * p) (j * p) (χ.ω.width + 1) 0 ⟨d, by omega⟩ ≠
          blk (antiT (Prof.properPaddedInverse PF)) (j * p) (j * p) (χ.ω.width + 1) 0 ⟨d, by omega⟩ := by
        rw [congrFun (congrFun q1 0) ⟨d, by omega⟩, congrFun (congrFun q2 0) ⟨d, by omega⟩]
        exact hFne
      exact d0_entry_ne_of_distinct (d := d) heH hwH hH h0H0 hlH0 heF hwF hF h0F0 hlF0 hχc hws hpos
        hd0 hdw (cutsH _ hj).1 (cutsH _ hj).2 (cutsK _ hj).1 (cutsK _ hj).2 (cutsF _ hj).1
        (cutsF _ hj).2 (cutsG _ hj).1 (cutsG _ hj).2 (hz _ cutsH) (hz _ cutsK) (hz _ cutsF)
        (hz _ cutsG) hvar (fun y hy => (hrowS _ ⟨j, hj1, hjM, rfl⟩ y hy).1)
        (fun y hy => (hrowS _ ⟨j, hj1, hjM, rfl⟩ y hy).2) mr.1 mr.2 hFj
  intro hdw'
  have hmj : (span χ.D - t') * p + (χ.ω.width + 1) + t' * p = Prof.span PF + 1 := by
    have : (span χ.D - t') * p + t' * p = span χ.D * p := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hjt : ∃ j', j' ≤ span χ.D ∧ t' * p = j' * p := ⟨t', ht'.le, rfl⟩
  have hja : ∃ j', j' ≤ span χ.D ∧ (span χ.D - t') * p = j' * p := ⟨span χ.D - t', by omega, rfl⟩
  obtain ⟨kz, kd⟩ := key (span χ.D - t') (by omega) (by omega)
  obtain ⟨-, kd'⟩ := key t' ht1' ht'
  exact uniqueLastColumn_of_dual hmj (cutsH _ hja).1 (cutsH _ hja).2 (cutsK _ hjt).1 (cutsK _ hjt).2
    (cutsH _ hjt).1 (cutsH _ hjt).2 (cutsK _ hja).1 (cutsK _ hja).2
    (by rw [unitU_const hH h0H0]; exact one_ne_zero) (by rw [unitU_const hL' h0']; exact one_ne_zero)
    hdw' kz kd kd'

end SkewRestorationClock.Operators
