/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Cell.FreeStopLargest
import SkewRestorationClock.Cell.UniqUnitSpanCovNW
import SkewRestorationClock.Operators.Tied2D00

/-!
# Free-stop coefficient at an earlier zero

For `lem:free-stop` in «Admitting a mark on a single copy», an internal head
before the first cell start suffices when its row-deleted deviation is zero.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Grid SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Windows SkewRestorationClock.Compensation
  Matrix PowerSeries

/-- No positive signature and opposite indicators for the unit at the start of a window. -/
def UnitSignatureOnce {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (w a : ℕ) : Prop :=
  ¬ HasPosSig L a w ∧ ¬ HasPosSig (antiT L) a w ∧
    Operators.blk L a a (w + 1) 0 0 ≠ Operators.blk (antiT L) a a (w + 1) 0 0

private theorem firstRowSigAt_of_unit {m w p j : ℕ} (D : EnterBoardData m w (j * p))
    (hu : UnitSignatureOnce D.LF w (j * p)) :
    FirstRowSigAt D.LH w (j * p) 0 (Nat.zero_lt_succ _) := by
  classical
  obtain ⟨e, he, hw⟩ := exists_sorted_weak_pairing D.hH
  obtain ⟨eF, heF, hwF⟩ := exists_sorted_weak_pairing D.hF
  obtain ⟨hFt, -, -⟩ := board_antiT D.hF D.h0F D.hlastF
  have hS := bare_row0_zero_of_noSig heF hwF D.hF D.cF1 D.cF2 (Nat.zero_le w)
    (fun k hk hk' h => hu.1 ⟨k, hk, hk', h⟩)
  have hT := bare_row0_zero_of_noSig (turnPair_mono eF heF) (turnPair_weak eF hwF)
    hFt D.cG1 D.cG2 (Nat.zero_le w) (fun k hk hk' h => hu.2.1 ⟨k, hk, hk', h⟩)
  have hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ Dk : DerL,
      IsVariation Dk m jtSeries ((X : LambdaField⟦X⟧) ^ k) := fun k h1 h2 => by
    obtain ⟨Dk, hDk⟩ := Ribbon.exists_variation m k h1 h2
    exact ⟨Dk, hDk⟩
  obtain ⟨hP, hM⟩ := mate_row0_vanish he hw D.hH D.h0H D.hlastH heF hwF D.hF D.h0F
    D.hlastF D.hχ D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2
    D.cH0 D.cK0 D.cF0 D.cG0 hvar hS hT
  have ha := head_diag_unit (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2) 0
    (fun y hy => hS y (by simpa using hy))
  have hb := head_diag_unit (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
      hFt D.hws D.cG1 D.cG2) 0 (fun y hy => hT y (by simpa using hy))
  rw [startInd_cast_unit (i := j) (p := p) (by simp) heF hwF D.hF D.hws D.cF1 D.cF2 rfl] at ha
  rw [startInd_cast_unit (i := j) (p := p) (by simp) (turnPair_mono eF heF)
    (turnPair_weak eF hwF) hFt D.hws D.cG1 D.cG2 rfl] at hb
  have hne : startInd (startsColor eF 1) p j 0 ≠ startInd (startsColor (turnPair eF) 1) p j 0 := by
    intro h
    apply hu.2.2
    exact ha.trans ((congrArg (fun n : ℤ => (n : LambdaField)) h).trans hb.symm)
  have hcount : startInd (startsColor eF 1) p j 0 +
      startInd (startsColor (turnPair eF) 1) p j 0 = 1 := by
    have := startInd_zero_or_one (startsColor eF 1) p j 0
    have := startInd_zero_or_one (startsColor (turnPair eF) 1) p j 0
    omega
  refine ⟨firstRowSigAt_agree_of_bare D.LH D.hws D.cH1 D.cH2 D.cK1 D.cK2 hP hM, ?_⟩
  have hiff := D00_zero_iff he hw D.hH D.h0H D.hlastH heF hwF D.hF D.h0F D.hlastF D.hχ
    D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0 D.cK0 D.cF0 D.cG0
    hvar hP hM hS hT
  exact sub_ne_zero.mp (fun hz => hiff.mp hz hcount)

set_option maxHeartbeats 1600000 in
-- The two orientations require dependent rewriting at the earlier stop.
/-- The signature argument stops at any earlier zero deviation, including for a unit. -/
theorem lem_free_stop_at_earlier_zero {r kk p w M k j₀ d c : ℕ}
    {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk2 : 2 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k)
    (hcd : c + d = w) (hc : 1 ≤ c) (hj₀ : 2 ≤ j₀) (hj₀k : j₀ < k)
    (hsig : ∀ j, 1 ≤ j → j < j₀ → LargestOnceAt (Prof.properPaddedInverse P₁)
      (antiT (Prof.properPaddedInverse P₁)) (j * p) w d ∨
        (d = 0 ∧ UnitSignatureOnce (Prof.properPaddedInverse P₁) w (j * p)))
    (hnsP : Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) 0 (Fin.last w) = 0)
    (hnsM : Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p)
        (1 * p) (w + 1) 0 (Fin.last w) = 0)
    (hstop : devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0
        (w + 1)) (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries)
        (j₀ * p) (j₀ * p) (w + 1)) = 0) :
    (devOf (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1)) *ᵥ mono w w) ⟨c, by omega⟩ = 0 := by
  classical
  obtain ⟨hfc, cbM, hpE, hfreeP, hfreeM⟩ := cellSetting_facts K hS hχ hch hper hwid hM hspan hk2 hkM
    hsK hini hterm hcells hKwin hearlyP hearlyT hattain
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hfr := free_before_start hearlyP hearlyT
  subst hwid
  subst hM
  have hsp : Prof.span P₁ = span χ.D * p + χ.ω.width := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hsp₂ : Prof.span P₂ = span χ.D * p + χ.ω.width := hspan.trans hsp
  have hnc0 : ¬ CoverHead P₂ p χ.ω.width 0 := not_cover_zero
  have hncM : ¬ CoverHead P₂ p χ.ω.width (span χ.D) := not_cover_top hsp₂
  have hjp : 1 ≤ p := by omega
  have hfj := hfr j₀ (by omega) hj₀k
  have hreadP : IsCut (castBoard P₂ hspan) (j₀ * p + (χ.ω.width + 1)) ∨
      CellStartY p χ.ω.width (j₀ * p) (castBoard P₂ hspan) :=
    Or.inl (hfc j₀ (by omega) hfj.1).2
  have hreadT : IsCut (antiT (castBoard P₂ hspan)) (j₀ * p + (χ.ω.width + 1)) ∨
      CellStartY p χ.ω.width (j₀ * p) (antiT (castBoard P₂ hspan)) := by
    refine Or.inl (isCut_antiT_of _ ?_)
    have h1 := (hfc (span χ.D - j₀) (by omega) hfj.2).1
    have h3 := Nat.mul_le_mul_right p (show j₀ ≤ span χ.D by omega)
    rw [show Prof.span P₁ + 1 - (j₀ * p + (χ.ω.width + 1)) = (span χ.D - j₀) * p by
      rw [hsp, Nat.sub_mul]; omega]
    exact h1
  have hrows (j : ℕ) (hj : 1 ≤ j) (hj' : j < j₀) :
      FirstRowSigAt (castBoard P₂ hspan) χ.ω.width (j * p) d (by omega) := by
    have hf := hfr j hj (by omega)
    obtain ⟨D, hLF, hLH⟩ := enterBoardData_of_chart_at ⟨hχ, hper⟩ hch P₁ P₂ 0
      SkewGluing.translate_zero.symm hS hspan hfc hj (by omega) hnc0 hf.1 hf.2 hncM
    rw [← hLH]
    rcases hsig j hj hj' with h | ⟨rfl, h⟩
    · rw [← hLF] at h
      exact firstRowSigAt_of_largestOnce D h
    · rw [← hLF] at h
      exact firstRowSigAt_of_unit D h
  exact lem_free_stop_paper_stop0_nw (b := span χ.D * p) hS hχ hch hper rfl rfl hspan hfc hcd hc
    hj₀ hjp (by omega) (fun i h1 h2 => hfr i h1 (by omega)) hnc0 hncM hsp (by omega) hpE
    (fun j hj hj' i hi => sub_eq_zero.mpr ((hrows j hj hj').1 i hi))
    (sub_ne_zero.mpr (hrows 1 le_rfl (by omega)).2) hnsP hnsM hfreeP hfreeM hreadP hreadT hstop


end SkewRestorationClock.Cell
