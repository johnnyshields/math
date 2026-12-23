-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/OrdinaryClockFreeProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/OrdinaryClockFreeProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/OrdinaryClockFreeProof.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.OrdinaryGTargetProof
import SkewRibbonRecognition.Cofaces.ThetaCoeffZero
import SkewRibbonRecognition.Cofaces.AmpCountsH
import SkewRibbonRecognition.Children.OrdinaryFirstResponseFour
import SkewRibbonRecognition.Comparison.LandingFirstRespLists
import SkewRibbonRecognition.Cofaces.LandingF1OrdH

/-!
# `F_0` at a denominator input above the width vanishes

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:intercept-exclusion`, `ph:coface-data`:
at an ordinary landing the order-zero response `F_0(inr g)` with `v < g - δ` is the constant term
of the residual `Θ_{g-δ}`.  The constant fixed block is block lower-triangular for the split of the
native rows and columns at `v` (the counts of rows and of columns at most `v` agree, by the
interlacing of the windows), so the left record vanishes on the rows above `v`, and
`Θ_{g-δ}(0) = 0`.  In particular `F_0(inr g)` is clock-free.

* `fineF_zero_inr_eq_zero_ord`, `ordinaryClockFree_proved`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonPeriod

theorem landing_lists_align {L : LandingData} (hc : L.μ.case = .a) {s t : ℤ}
    (hph : L.μ.HasPhases s t) (i : Fin (landingRows L).card) :
    listOf (landingRows L) (landingRows L).card i ≤ L.μ.width ↔
      listOf (landingColsOrd L t.toNat) (landingRows L).card i ≤ L.μ.width := by
  classical
  have hl := L.legal
  have hcard := landing_lists_cardH hc hph
  rw [listOf_le_iff _ _ rfl, listOf_le_iff _ _ hcard]
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWordsH hl hc hph
  have hcnt := (amp_window_countsH hl hc hph).1
  have e1 : (landingRows L).filter (· ≤ (L.μ.width : ℤ)) = ampBp L.μ := by
    ext x
    rw [landingRows_eq L]
    simp only [nativeRows, ampBp, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, -⟩, hxv⟩; exact ⟨hx, hxv⟩
    · rintro ⟨hx, hxv⟩; exact ⟨⟨hx, by omega⟩, hxv⟩
  have e2 : (landingColsOrd L t.toNat).filter (· ≤ (L.μ.width : ℤ)) = ampCp L.μ t := by
    ext x
    rw [landingColsOrd_eq_f1H hc hph]
    have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
    simp only [nativeCols, ampCp, Finset.mem_filter, Finset.mem_erase, htz]
    constructor
    · rintro ⟨⟨hxt, hx, -⟩, hxv⟩; exact ⟨hxt, hx, hxv⟩
    · rintro ⟨hxt, hx, hxv⟩; exact ⟨⟨hxt, hx, by omega⟩, hxv⟩
  rw [e1, e2, hcnt]

theorem fineF_zero_inr_eq_zero_ord {L : LandingData} {s t : ℕ} (hc : L.μ.case = .a)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) {M : ℕ}
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) M)
    (g : OutsideG L.μ.E L.μ.width) (hg1 : (L.μ.width : ℤ) < g.val - L.δ) :
    fineF L t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 0 (.inr g) = 0 := by
  classical
  have hl := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWordsH hl hc hph
  have hgz : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by
    have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1; omega)
  have halign := landing_lists_align (L := L) hc hph
  simp only [Int.toNat_natCast] at halign
  unfold fineF
  show coeffZ 0 (kindF false (alphabet (fineH L t)) L.μ.period.toNat (s : ℤ) L.δ _ _
    (g.val.toNat : ℤ)) = 0
  unfold coeffZ kindF ordinaryFG
  simp only [show ¬ ((0 : ℤ) < 0) from lt_irrefl _, if_false, Bool.false_eq_true, ite_false]
  exact thetaSeries_coeff_zero_of_high _ (fun m hm => alphabet_neg _ hm) _ _ (L.μ.width : ℤ) _ _ _
    halign d.hD (by omega) (by omega)

theorem ordinaryClockFree_proved : OrdinaryClockFree := by
  classical
  intro n F H χ ψ L hb hcur hW hca s t hph hsh σ p g hne hp' hg1
  have hph' : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hph⟩
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcur hca hph'
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcurW := landingWaveCurrents_of_first Hb μ hfirst
  have d := wholeData_ordinary_landing Hb.o hca hph' μ hμ hfirst hcurW
  rw [fineF_zero_inr_eq_zero_ord hca hph' d g hg1]
  exact map_zero _

end SkewRibbonRecognition
