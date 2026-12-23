/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqBeforeRows.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.UniqBefore
import SkewRestorationClock.Cell.UniqLargestCell

/-!
# The neutral source heads and the mate first rows before the stop

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`prop:admission`):
"Before the stop, on the source both heads are the nonspanning neutral choice.  The first-row signature calculation
of `sec:heads` therefore gives the same greatest beginning span `d < w` and top multiplicities at each preceding mate
pair."

`source_blocks_neutral_of_cell`: the source heads `1 ≤ j < k` have the principal blocks of the head `1`, plain and
turned, when the source corners vanish at the heads `1, …, k - 1` (`hc1P`, `hc1T` at the head `1`, `hcorn` at
`2 ≤ j < k`; applied with `k` the stop `j₀` when a spanning head stops the run).  `mate_rows_zero_before_stop`
and `mate_rows_agree_before_stop`: the first rows of the two mate readings vanish above `d`, hence agree above
`d`, at the windows `j p`, `1 ≤ j < k`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

set_option maxHeartbeats 1600000 in
/-- **The source heads before the stop are the head `1`.** -/
theorem source_blocks_neutral_of_cell {r p w M k : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk2 : 2 ≤ k) (hkM : k < M)
    (hfc : FreeHeadCuts (castBoard P₂ hspan) p w M (CoverHead P₂ p w))
    (hsp₂ : Prof.span P₂ = M * p + w)
    (hfree : ∀ i, 1 ≤ i → i < k → ¬ CoverHead P₂ p w i ∧ ¬ CoverHead P₂ p w (M - i))
    (hw0pos : 0 < w)
    (hc1P : Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0)
    (hc1T : Operators.blk (antiT (Prof.properPaddedInverse P₁)) (1 * p) (1 * p) (w + 1) 0
      (Fin.last w) = 0)
    (hcorn : ∀ j, 2 ≤ j → j < k →
      Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) 0
        (Fin.last w) = 0) :
    ∀ j, 1 ≤ j → j < k →
      Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) =
        Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (w + 1) ∧
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) =
        Operators.blk (antiT (Prof.properPaddedInverse P₁)) (1 * p) (1 * p) (w + 1) := by
  classical
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  subst hwid
  subst hM
  have hsp : Prof.span P₁ = span χ.D * p + χ.ω.width := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hw0' : 0 < χ.ω.width := hw0pos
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
  have hcM1 := (hturnc 1 le_rfl (by omega)).symm.trans hc1T
  intro j hj1 hjk
  rcases Nat.eq_or_lt_of_le hj1 with rfl | hj2
  · exact ⟨rfl, rfl⟩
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
  exact ⟨hbP, hbT⟩

/-- **The first rows of the two mate readings vanish above `d` at every head before the stop.**  The source heads
`1 ≤ j < k` have the blocks of the head `1` (`hneut`), whose first rows vanish above `d` (`hrow1`); the first rows of
the mate follow (`mate_row0_vanish`). -/
theorem mate_rows_zero_before_stop {r p w M k d : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hspan : Prof.span P₂ = Prof.span P₁) (hED : FreeEnterData P₁ P₂ hspan p w M)
    (hfree : ∀ i, 1 ≤ i → i < k → ¬ CoverHead P₂ p w i ∧ ¬ CoverHead P₂ p w (M - i))
    (hkM : k ≤ M)
    (hneut : ∀ j, 1 ≤ j → j < k →
      Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) =
        Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (w + 1) ∧
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) =
        Operators.blk (antiT (Prof.properPaddedInverse P₁)) (1 * p) (1 * p) (w + 1))
    (hrow1 : ∀ y : Fin (w + 1), d < (y : ℕ) →
      Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (w + 1) 0 y = 0 ∧
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) (1 * p) (1 * p) (w + 1) 0 y = 0) :
    ∀ j, 1 ≤ j → j < k → ∀ y : Fin (w + 1), d < (y : ℕ) →
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (j * p) (j * p) (w + 1) 0 y
        = 0 ∧
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (j * p) (j * p)
        (w + 1) 0 y = 0 := by
  intro j hj1 hjk y hy
  obtain ⟨D, hLF, hLH⟩ := hED j hj1 (by omega) (hfree j hj1 hjk).1 (hfree j hj1 hjk).2
  obtain ⟨e, he, hweak⟩ := Windows.exists_sorted_weak_pairing D.hH
  obtain ⟨eF, heF, hwF⟩ := Windows.exists_sorted_weak_pairing D.hF
  have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span P₁ →
      ∃ Dk : DerL, IsVariation Dk (Prof.span P₁) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    fun k hk1 hkm => by
      obtain ⟨Dk, hD⟩ := Ribbon.exists_variation (Prof.span P₁) k hk1 hkm
      exact ⟨Dk, hD⟩
  obtain ⟨hrP, hrM⟩ := mate_row0_vanish (d := d) he hweak D.hH D.h0H D.hlastH heF hwF D.hF D.h0F
    D.hlastF D.hχ D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0 D.cK0 D.cF0
    D.cG0 hvar
    (fun y hy => by
      change Operators.blk D.LF (j * p) (j * p) (w + 1) 0 y = 0
      rw [hLF, (hneut j hj1 hjk).1]; exact (hrow1 y hy).1)
    (fun y hy => by
      change Operators.blk (antiT D.LF) (j * p) (j * p) (w + 1) 0 y = 0
      rw [hLF, (hneut j hj1 hjk).2]; exact (hrow1 y hy).2)
  obtain ⟨hL', h0', hlast'⟩ := board_antiT D.hH D.h0H D.hlastH
  rw [← hLH]
  refine ⟨?_, ?_⟩
  · rw [blk_projOp_head D.LH D.hws D.cH1 D.cH2]
    exact gauged_row0_zero _ _ _ d (fun y' hy' => hrP y' hy') y hy
  · rw [blk_projOp_head (antiT D.LH) D.hws D.cK1 D.cK2]
    exact gauged_row0_zero _ _ _ d (fun y' hy' => hrM y' hy') y hy

/-- **The two readings of the mate agree above `d` at every head before the stop** (`hrzj` of the stop branch and
`hrzj2` of the unit branch at `d = 0`). -/
theorem mate_rows_agree_before_stop {r p w M k d : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hspan : Prof.span P₂ = Prof.span P₁) (hED : FreeEnterData P₁ P₂ hspan p w M)
    (hfree : ∀ i, 1 ≤ i → i < k → ¬ CoverHead P₂ p w i ∧ ¬ CoverHead P₂ p w (M - i))
    (hkM : k ≤ M)
    (hneut : ∀ j, 1 ≤ j → j < k →
      Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) =
        Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (w + 1) ∧
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) =
        Operators.blk (antiT (Prof.properPaddedInverse P₁)) (1 * p) (1 * p) (w + 1))
    (hrow1 : ∀ y : Fin (w + 1), d < (y : ℕ) →
      Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (w + 1) 0 y = 0 ∧
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) (1 * p) (1 * p) (w + 1) 0 y = 0) :
    ∀ j, 1 ≤ j → j < k → ∀ i : Fin (w + 1), d < (i : ℕ) →
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (j * p) (j * p) (w + 1) -
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (j * p) (j * p)
          (w + 1)) 0 i = 0 := by
  intro j hj1 hjk i hi
  obtain ⟨h1, h2⟩ := mate_rows_zero_before_stop hspan hED hfree hkM hneut hrow1 j hj1 hjk i hi
  rw [Matrix.sub_apply, h1, h2, sub_self]

end SkewRestorationClock.Cell
