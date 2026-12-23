/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqLargestCell.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.UniqLargestOnce
import SkewRestorationClock.Cell.UniqCellCounts

/-!
# The greatest signature at every window before the stop

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`, `prop:admission`): "Suppose a greatest signature before the stop occurs exactly once" and
"Before the stop, on the source both heads are the nonspanning neutral choice.  The first-row signature
calculation of `sec:heads` therefore gives the same greatest beginning span `d < w` and top multiplicities
at each preceding mate pair."

`hlo_of_neutral_heads`: in the cell setting, if the greatest signature of span `d < w` occurs once at the
window `p` (`hlo1`) and the source heads at the windows `j p`, `2 ≤ j < k`, have vanishing corners in both
readings (the nonspanning source heads before the stop), then the same holds at each window `j p`,
`1 ≤ j < k`.  The source heads at `j`, `M - j`, `M - 1` are then the head `1` in both readings
(`source_heads_eq_loc`, `head_sel_eq_loc`), so their blocks agree (`blk_eq_of_winSel`) and the signature
transfers (`largestOnceAt_transfer`).  The corner of the head `1` and of the head `M - 1` come from the
first window (`hlo1`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

set_option maxHeartbeats 1600000 in
theorem hlo_of_neutral_heads {r p w M k d : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk2 : 2 ≤ k) (hkM : k < M)
    (hfc : FreeHeadCuts (castBoard P₂ hspan) p w M (CoverHead P₂ p w))
    (hsp₂ : Prof.span P₂ = M * p + w)
    (hfree : ∀ i, 1 ≤ i → i < k → ¬ CoverHead P₂ p w i ∧ ¬ CoverHead P₂ p w (M - i))
    (hdw : d < w)
    (hlo1 : LargestOnceAt (Prof.properPaddedInverse P₁) (antiT (Prof.properPaddedInverse P₁))
      (1 * p) w d)
    (hcorn : ∀ j, 2 ≤ j → j < k →
      Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) 0
        (Fin.last w) = 0) :
    ∀ j, 1 ≤ j → j < k → LargestOnceAt (Prof.properPaddedInverse P₁)
      (antiT (Prof.properPaddedInverse P₁)) (j * p) w d := by
  classical
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  subst hwid
  subst hM
  have hsp : Prof.span P₁ = span χ.D * p + χ.ω.width := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hw0' : 0 < χ.ω.width := by omega
  have hnc0 : ¬ CoverHead P₂ p χ.ω.width 0 := not_cover_zero
  have hncM : ¬ CoverHead P₂ p χ.ω.width (span χ.D) := not_cover_top hsp₂
  -- the cuts of the source at the window `i p`, for a free head `i`
  have hcutsAt : ∀ i, 1 ≤ i → i < span χ.D → ¬ CoverHead P₂ p χ.ω.width i →
      ¬ CoverHead P₂ p χ.ω.width (span χ.D - i) →
      IsCut (Prof.properPaddedInverse P₁) (i * p) ∧
      IsCut (Prof.properPaddedInverse P₁) (i * p + (χ.ω.width + 1)) ∧
      IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p) ∧
      IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p + (χ.ω.width + 1)) := by
    intro i hi1 hiM fi fr
    obtain ⟨D, hLF, -⟩ := enterBoardData_of_chart_at ⟨hχ, hper⟩ hch P₁ P₂ 0
      (SkewGluing.translate_zero).symm hS hspan hfc (j := i) hi1 hiM hnc0 fi fr hncM
    rw [← hLF]
    exact ⟨D.cF1, D.cF2, D.cG1, D.cG2⟩
  have hfr1 := hfree 1 le_rfl (by omega)
  have cut1 := hcutsAt 1 le_rfl (by omega) hfr1.1 hfr1.2
  have cutM1 := hcutsAt (span χ.D - 1) (by omega) (by omega) hfr1.2
    (by rw [show span χ.D - (span χ.D - 1) = 1 by omega]; exact hfr1.1)
  have cut0 : IsCut (Prof.properPaddedInverse P₁) (0 * p) ∧
      IsCut (Prof.properPaddedInverse P₁) (0 * p + (χ.ω.width + 1)) ∧
      IsCut (antiT (Prof.properPaddedInverse P₁)) (0 * p) ∧
      IsCut (antiT (Prof.properPaddedInverse P₁)) (0 * p + (χ.ω.width + 1)) := by
    obtain ⟨D, hLF, -⟩ := enterBoardData_of_chart_at ⟨hχ, hper⟩ hch P₁ P₂ 0
      (SkewGluing.translate_zero).symm hS hspan hfc (j := 1) le_rfl (by omega) hnc0 hfr1.1 hfr1.2
      hncM
    rw [zero_mul, zero_add, ← hLF]
    exact ⟨Strip.isCut_zero' _, D.cF0, Strip.isCut_zero' _, D.cG0⟩
  -- the antitranspose swaps the corners of the heads `i` and `M - i`
  have hturnc : ∀ i, 1 ≤ i → i < span χ.D →
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) (i * p) (i * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) =
      Operators.blk (Prof.properPaddedInverse P₁) ((span χ.D - i) * p) ((span χ.D - i) * p)
        (χ.ω.width + 1) 0 (Fin.last χ.ω.width) := by
    intro i hi1 hiM
    have e1 : (span χ.D - i) * p + (χ.ω.width + 1) + i * p = Prof.span P₁ + 1 := by
      have : span χ.D * p = (span χ.D - i) * p + i * p := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    have hb := Operators.blk_antiT (Prof.properPaddedInverse P₁) e1
    rw [hb, antiT_apply, Fin.rev_last, Fin.rev_zero]
  -- the corners of the head `1`, from the first window
  have hc1P : Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0 := by
    by_contra hne
    exact (hlo1.2.2.2.1 χ.ω.width hdw le_rfl).1 ⟨cut1.2.1, hne⟩
  have hc1T : Operators.blk (antiT (Prof.properPaddedInverse P₁)) (1 * p) (1 * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0 := by
    by_contra hne
    exact (hlo1.2.2.2.1 χ.ω.width hdw le_rfl).2 ⟨cut1.2.2.2, hne⟩
  have hcM1 := (hturnc 1 le_rfl (by omega)).symm.trans hc1T
  intro j hj1 hjk
  rcases Nat.eq_or_lt_of_le hj1 with rfl | hj2
  · exact hlo1
  have hfj := hfree j hj1 hjk
  have cutJ := hcutsAt j hj1 (by omega) hfj.1 hfj.2
  have hfj' : ¬ CoverHead P₂ p χ.ω.width (span χ.D - j) ∧
      ¬ CoverHead P₂ p χ.ω.width (span χ.D - (span χ.D - j)) := by
    refine ⟨hfj.2, ?_⟩
    rw [show span χ.D - (span χ.D - j) = j by omega]; exact hfj.1
  have cutMJ := hcutsAt (span χ.D - j) (by omega) (by omega) hfj'.1 hfj'.2
  obtain ⟨hcj, hcjT⟩ := hcorn j hj2 hjk
  have hcMJ : Operators.blk (Prof.properPaddedInverse P₁) ((span χ.D - j) * p)
      ((span χ.D - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 :=
    (hturnc j hj1 (by omega)).symm.trans hcjT
  -- the heads `j`, `M - j`, `M - 1` are the head `1`
  have hF0 := Prof.isPaddedInverse_properPaddedInverse P₁
  obtain ⟨hF0', -, -⟩ := board_antiT hF0 (Prof.properPadded_zero_notMem P₁)
    (Prof.properPadded_last_notMem P₁)
  have heq : ∀ J : ℕ, 1 ≤ J → J < span χ.D →
      (IsCut (Prof.properPaddedInverse P₁) (J * p) ∧
        IsCut (Prof.properPaddedInverse P₁) (J * p + (χ.ω.width + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse P₁)) (J * p) ∧
        IsCut (antiT (Prof.properPaddedInverse P₁)) (J * p + (χ.ω.width + 1))) →
      Operators.blk (Prof.properPaddedInverse P₁) (J * p) (J * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 →
      headLists (wordX P₁.cells) (wordY P₁.cells) p χ.ω.width J =
        headLists (wordX P₁.cells) (wordY P₁.cells) p χ.ω.width 1 := by
    intro J hJ1 hJM hcutsJ hcornJ
    exact source_heads_eq_loc ⟨hχ, hper⟩ hch P₁ 0 (SkewGluing.translate_zero).symm hw0' (J := J)
      (fun i hi hcase => by
        rcases hcase with rfl | rfl | rfl
        · exact cut0
        · exact cut1
        · exact hcutsJ)
      (fun t ht1 htM hcase => by
        rcases hcase with rfl | rfl
        · exact hc1P
        · exact hcornJ) J hJ1 hJM rfl
  have hJ := heq j hj1 (by omega) cutJ hcj
  have hMJ := heq (span χ.D - j) (by omega) (by omega) cutMJ hcMJ
  have hM1 := heq (span χ.D - 1) (by omega) (by omega) cutM1 hcM1
  have hneutral : ∀ i, 1 ≤ i → i < span χ.D →
      (i = j ∨ i = 1 ∨ i = span χ.D - j ∨ i = span χ.D - 1) →
      headLists (wordX P₁.cells) (wordY P₁.cells) p χ.ω.width i =
        headLists (wordX P₁.cells) (wordY P₁.cells) p χ.ω.width 1 := by
    intro i hi1 hiM hcase
    rcases hcase with rfl | rfl | rfl | rfl
    · exact hJ
    · rfl
    · exact hMJ
    · exact hM1
  have hbd : ∀ i, i ≤ span χ.D → i * p ≤ span χ.D * p := fun i hi => Nat.mul_le_mul_right p hi
  have hwj : j * p + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by have := hbd j (by omega); omega
  have hw1 : 1 * p + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by
    have := hbd 1 (by omega); omega
  obtain ⟨s1, s2, s3, s4⟩ := head_sel_eq_loc P₁ (M := span χ.D) (p := p) (w := χ.ω.width)
    (j := j) (j' := 1) hsp (by omega) hj1 (by omega) le_rfl (by omega) hneutral hwj hw1
  have hbP := blk_eq_of_winSel hF0 hwj hw1 cutJ.1 cutJ.2.1 cut1.1 cut1.2.1 s1 s2
  have hbT := blk_eq_of_winSel hF0' hwj hw1 cutJ.2.2.1 cutJ.2.2.2 cut1.2.2.1 cut1.2.2.2 s4 s3
  exact largestOnceAt_transfer hwj hw1 cutJ.1 cutJ.2.1 cut1.1 cut1.2.1 cutJ.2.2.1 cutJ.2.2.2
    cut1.2.2.1 cut1.2.2.2 hbP hbT hlo1

end SkewRestorationClock.Cell
