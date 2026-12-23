/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2ZeroRow.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopAdmit
import SkewRestorationClock.Cell.FreeStopSignature
import SkewRestorationClock.Operators.UniqueEndSpanBoard

/-!
# The zero-row case at a window: the mate's first rows from the source's

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:include`, `lem:unique-end`): "absent or two unit signatures give the inclusion".

For the board data `D` of `lem:enter` at a window `s`, suppose the bare first rows of the two source
heads (plain and turned) vanish above `0` and agree at `0`.  Then the first rows of the two mate
heads agree (`firstRowZero_of_source`), so `incl_mate_zero_row` gives `Incl` at the window
(`incl_of_source_zero_row`).  The mate enters only through the paired first row (`lem:paired`) and
the terminal value, both supplied by `D`; no count of starts and no `eq:free-first` is used.

* `proj_entry_zero`: for a head whose bare first row vanishes above `0`, the entry `(0, 0)` of the
  projected head is the bare entry, and it is `0` or `1`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Cell

section Entry

variable {m w a : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {C I : Finset (Fin (m + 1))}

/-- **The entry `(0, 0)` of a projected head with a bare first row supported at `0`.** -/
theorem proj_entry_zero (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hw : a + (w + 1) ≤ m + 1) (c1 : IsCut L a)
    (c2 : IsCut L (a + (w + 1)))
    (hrow : ∀ y : Fin (w + 1), 0 < (y : ℕ) → Operators.blk L a a (w + 1) 0 y = 0) :
    Operators.blk (projOp m L jtSeries) a a (w + 1) 0 0 = Operators.blk L a a (w + 1) 0 0 ∧
      (Operators.blk L a a (w + 1) 0 0 = 0 ∨ Operators.blk L a a (w + 1) 0 0 = 1) := by
  have hU : constantCoeff (unitU m L jtSeries) = 1 := unitU_const hL h0
  have hUi : coeff 0 (unitU m L jtSeries)⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hU]; simp
  have hV : coeff 0 (jtSeries * unitU m L jtSeries) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, hU, constantCoeff_jtSeries]; simp
  have hrow0 : ∀ k : Fin (w + 1), k ≠ 0 → Operators.blk L a a (w + 1) 0 k = 0 := fun k hk =>
    hrow k (Nat.pos_of_ne_zero (fun h => hk (Fin.ext h)))
  have h1 : Operators.blk (projOp m L jtSeries) a a (w + 1) 0 0 =
      Operators.blk L a a (w + 1) 0 0 := by
    rw [blk_projOp_head L hw c1 c2, Matrix.mul_apply]
    rw [Finset.sum_eq_single (0 : Fin (w + 1))]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
      · simp [mulMat_apply, hUi, hV]
      · intro i _ hi
        have : mulMat w (unitU m L jtSeries)⁻¹ 0 i = 0 := by
          rw [mulMat_apply]
          have : ¬ ((i : ℕ) ≤ 0) := fun h => hi (Fin.ext (by simpa using Nat.le_zero.mp h))
          simp [this]
        rw [this, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
      · rw [hrow0 k hk, mul_zero, zero_mul]
      · intro i _ hi
        have : mulMat w (unitU m L jtSeries)⁻¹ 0 i = 0 := by
          rw [mulMat_apply]
          have : ¬ ((i : ℕ) ≤ 0) := fun h => hi (Fin.ext (by simpa using Nat.le_zero.mp h))
          simp [this]
        rw [this]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨h1, ?_⟩
  -- the bare entry is a flag indicator
  have hb := isPaddedInverse_blk hL hw c1 c2
  have hfl := hb.flags_right 0
  have hmul : (mulMat w jtSeries * Operators.blk L a a (w + 1)) 0 0 =
      Operators.blk L a a (w + 1) 0 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
    · simp [mulMat_apply, constantCoeff_jtSeries, coeff_zero_eq_constantCoeff_apply]
    · intro k _ hk
      have : ¬ ((k : ℕ) ≤ 0) := fun h => hk (Fin.ext (by simpa using Nat.le_zero.mp h))
      simp [mulMat_apply, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- `(M L)_{00}` is the indicator of the row flag `0`
  change (mulMat w jtSeries * Operators.blk L a a (w + 1)) 0 0 = _ at hfl
  rw [hmul] at hfl
  rw [hfl]
  split_ifs
  · right; rfl
  · left; rfl

end Entry

section Data

variable {m w s : ℕ}

/-- **The first rows of the two mate heads agree when those of the source do.**  The bare first rows
of the source heads (plain, turned) vanish above `0` and agree at `0`. -/
theorem firstRowZero_of_source (D : EnterBoardData m w s)
    {e : D.CH ≃ D.IH}
    (he : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hrS : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0)
    (h00 : (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 0 =
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 0) :
    FirstRowZero D := by
  classical
  have hvar : ∀ k, 1 ≤ k → k ≤ m →
      ∃ Dk : DerL, IsVariation Dk m jtSeries ((X : LambdaField⟦X⟧) ^ k) := fun k hk1 hkm => by
    obtain ⟨Dk, hD⟩ := Ribbon.exists_variation m k hk1 hkm
    exact ⟨Dk, hD⟩
  obtain ⟨hvP, hvM⟩ := mate_row0_vanish he hweak D.hH D.h0H D.hlastH heF hwF D.hF D.h0F D.hlastF
    D.hχ D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0 D.cK0 D.cF0 D.cG0 hvar
    hrS hrT
  have hP : ∀ y : Fin (w + 1), 0 < (y : ℕ) → Operators.blk D.LH s s (w + 1) 0 y = 0 := hvP
  have hM : ∀ y : Fin (w + 1), 0 < (y : ℕ) → Operators.blk (antiT D.LH) s s (w + 1) 0 y = 0 := hvM
  have hS : ∀ y : Fin (w + 1), 0 < (y : ℕ) → Operators.blk D.LF s s (w + 1) 0 y = 0 := hrS
  have hT : ∀ y : Fin (w + 1), 0 < (y : ℕ) → Operators.blk (antiT D.LF) s s (w + 1) 0 y = 0 := hrT
  have hag := firstRowSigAt_agree_of_bare D.LH (d := 0) D.hws D.cH1 D.cH2 D.cK1 D.cK2 hP hM
  obtain ⟨hL', h0', hl'⟩ := board_antiT D.hH D.h0H D.hlastH
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT D.hF D.h0F D.hlastF
  obtain ⟨⟨hPe, hP01⟩⟩ : Nonempty _ := ⟨proj_entry_zero D.hH D.h0H D.hws D.cH1 D.cH2 hP⟩
  obtain ⟨hMe, hM01⟩ := proj_entry_zero hL' h0' D.hws D.cK1 D.cK2 hM
  obtain ⟨hSe, hS01⟩ := proj_entry_zero D.hF D.h0F D.hws D.cF1 D.cF2 hS
  obtain ⟨hTe, hT01⟩ := proj_entry_zero hF' h0F' D.hws D.cG1 D.cG2 hT
  -- the paired first row
  obtain ⟨hf, -⟩ := enter_observed_first D.hF D.hH D.h0F D.h0H D.hlastF D.hlastH D.hχ D.hws D.cF1
    D.cF2 D.cF0 D.cG1 D.cG2 D.cG0 D.cH1 D.cH2 D.cH0 D.cK1 D.cK2 D.cK0 D.hs1 hvar
  have hsum := dDiag_sum_of_first (a := s) (b := 0) (Nat.zero_le w) hf
  simp only [dDiag, Nat.add_zero, Nat.zero_lt_succ, ↓reduceDIte] at hsum
  have hsum0 : Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 0 +
      Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 0 =
      Operators.blk (projOp m D.LF jtSeries) s s (w + 1) 0 0 +
      Operators.blk (projOp m (antiT D.LF) jtSeries) s s (w + 1) 0 0 := hsum
  intro j
  by_cases hj : (j : ℕ) = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0
    rw [hPe, hMe]
    rw [hPe, hMe, hSe, hTe] at hsum0
    have h00' : Operators.blk D.LF s s (w + 1) 0 0 =
        Operators.blk (antiT D.LF) s s (w + 1) 0 0 := h00
    rw [← h00'] at hsum0
    have h2 : (2 : LambdaField) ≠ 0 := two_ne_zero
    rcases hP01 with a | a <;> rcases hM01 with b | b <;> rcases hS01 with c | c <;>
      first | (rw [a, b]; done) | (exfalso; rw [a, b, c] at hsum0; norm_num at hsum0)
  · exact hag j (Nat.pos_of_ne_zero hj)

/-- **`Incl` at the window from the source's zero first rows.** -/
theorem incl_of_source_zero_row (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    {e : D.CH ≃ D.IH}
    (he : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hrS : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0)
    (h00 : (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 0 =
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 0) :
    Incl w s hw0 D.hws D.CH D.IH :=
  incl_mate_zero_row D hw0 (firstRowZero_of_source D he hweak heF hwF hrS hrT h00)

end Data

end SkewRestorationClock.Compensation
