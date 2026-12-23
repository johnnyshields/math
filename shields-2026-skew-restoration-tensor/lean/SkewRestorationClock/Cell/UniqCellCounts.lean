/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqCellCounts.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.UniqAdmOff
import SkewRestorationClock.Cell.UniqSrcCaps
import SkewRestorationClock.Cell.UniqCellIni

/-!
# The counts of `lem:unique-end` for the first head in the cell setting

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "For a top signature occurring once, [...] Thus the owning first head has these `m`
starts and the copy at `c`. Only the total `m + 1` need agree with the owning initial cap at this point.
Neither list contains zero, so the changes off the first row sum to zero."

`gauged_vanishing_of_enter`: the gauged difference of the first head and the initial head vanishes above
the displacement `d` and agrees with the deviation `X` of `lem:enter` off the first row.

`startCountsOff_of_cell`: in the cell setting with the earliest start `k ≥ 2`, for the board data `D` of
the first head and a greatest first-row signature `d` with `0 < d < w` that is the greatest at the first
head in both readings (`LargestOnceAt` at `p`), the counts of starts off the first row
(`StartCountsOff`) hold.  The inputs beyond the setting are

* `hrunY`, the conclusion `[z^c] X_1 e_w = 0` of `lem:free-stop` at the first head, and
* `hlastCol`, the vanishing of the last column of the gauged difference of the first head and the
  terminal head at the rows `0 < x < c` ("this column starts no earlier than `c` by the terminal
  extremes and the displacement bound"); the row `0` follows from the vanishing of the corners of the
  first head (`hnsP`) and of the terminal head, and the hypothesis is empty when `c = 1`.

Derived here: the source caps at the first head and its reflection (`source_caps_of_cuts`), the starts
of the initial heads of the mate (`initial_starts_eq`), the reflection of the terminal head
(`start_terminal_turn`), the matrix form of `eq:free-first`, and the pointwise agreement of the first
head and the initial head at the positions `l ≥ 1` (`startsOff_of_caps`).  No orientation (which reading
owns the terminal occurrence) is assumed.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

set_option maxHeartbeats 800000 in
-- the proof repeats the first-edge algebra of `diag_zero_of_counts_off` on gauged blocks
/-- **The gauged difference of the first head and the initial head** vanishes above the displacement `d`
and agrees with the deviation `X` off the first row. -/
theorem gauged_vanishing_of_enter {w : ℕ} (HP HM H0P : HeadBoard w) (uP vP uM vM : LambdaField⟦X⟧)
    (d : ℕ) (hdw : d < w + 1)
    (hrowP : ∀ y : Fin (w + 1), d < (y : ℕ) → HP.L 0 y = 0)
    (hrowM : ∀ y : Fin (w + 1), d < (y : ℕ) → HM.L 0 y = 0)
    (X : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (hX0 : ∀ j, X 0 j = 0)
    (hp : mulMat w uP * HP.L * mulMat w vP - mulMat w uP * H0P.L * mulMat w vP =
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) ((mulMat w uP * HP.L * mulMat w vP) 0) +
        (1 : LambdaField) • X)
    (hpolar : ∀ u x : LambdaField⟦X⟧,
      2 * Matrix.trace (mulMat w u * X * mulMat w x * X) =
        Matrix.trace ((mulMat w x * mulMat w (act (mulMat w uP * HP.L * mulMat w vP -
              mulMat w uM * HM.L * mulMat w vM) u) +
            mulMat w u * mulMat w (act (mulMat w uP * HP.L * mulMat w vP -
              mulMat w uM * HM.L * mulMat w vM) x)) * X) -
          fapp ((mulMat w uP * HP.L * mulMat w vP) 0 - (mulMat w uM * HM.L * mulMat w vM) 0)
            (x * act X u))
    (hH0 : ∀ j, (mulMat w uP * H0P.L * mulMat w vP) 0 j = 0) :
    (∀ a c : Fin (w + 1), (a : ℕ) + d < (c : ℕ) →
      (mulMat w uP * (HP.L - H0P.L) * mulMat w vP) a c = 0) ∧
    (∀ a c : Fin (w + 1), a ≠ 0 → X a c = (mulMat w uP * (HP.L - H0P.L) * mulMat w vP) a c) := by
  have hrz : ∀ k : Fin (w + 1), d < (k : ℕ) →
      (mulMat w uP * HP.L * mulMat w vP - mulMat w uM * HM.L * mulMat w vM) 0 k = 0 := by
    intro k hk
    rw [Matrix.sub_apply, gauged_row0_zero uP vP HP.L d hrowP k hk,
      gauged_row0_zero uM vM HM.L d hrowM k hk, sub_zero]
  have hup : ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → X a b = 0 :=
    upper_zero_above _ X (by omega) hrz hX0 hpolar
  have hXa : ∀ a c : Fin (w + 1), a ≠ 0 →
      X a c = (mulMat w uP * (HP.L - H0P.L) * mulMat w vP) a c := by
    intro a c ha
    have hv0 : (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        ((mulMat w uP * HP.L * mulMat w vP) 0)) a c = 0 := by
      simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single, ha]
    have h := congrFun (congrFun hp a) c
    rw [Matrix.sub_apply, Matrix.add_apply, hv0, zero_add, Matrix.smul_apply, one_smul] at h
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
    exact h.symm
  refine ⟨fun a c hac => ?_, hXa⟩
  by_cases ha : a = 0
  · subst ha
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply,
      gauged_row0_zero uP vP HP.L d hrowP c (by omega), hH0, sub_zero]
  · rw [← hXa a c ha]; exact hup a c hac

set_option maxHeartbeats 3200000 in
-- the proof assembles the cell setting with the caps of the source and the matrix form of the free head
/-- **`StartCountsOff` in the cell setting.** -/
theorem startCountsOff_of_cell {r kk p w M k d c : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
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
    (hwF : ∀ j, j ≤ w → wordX P₁.cells j = wordX P₂.cells j ∧ wordY P₁.cells j = wordY P₂.cells j)
    (hwL : ∀ j, j ≤ w → wordX P₁.cells (Prof.span P₁ - j) = wordX P₂.cells (Prof.span P₂ - j) ∧
      wordY P₁.cells (Prof.span P₁ - j) = wordY P₂.cells (Prof.span P₂ - j))
    (hcd : c + d = w) (hc : 1 ≤ c) (hd : 0 < d)
    (hlo1 : LargestOnceAt (Prof.properPaddedInverse P₁) (antiT (Prof.properPaddedInverse P₁))
      (1 * p) w d)
    (D : EnterBoardData (Prof.span P₁) w p) (hLF : D.LF = Prof.properPaddedInverse P₁)
    (hLH : D.LH = castBoard P₂ hspan)
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
    (hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0)
    (hnsP : Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (w + 1) 0 (Fin.last w) = 0)
    (hlastCol : ∀ x : Fin (w + 1), 0 < (x : ℕ) → (x : ℕ) + d < w →
      (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (w + 1) -
        Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (M * p) (M * p) (w + 1)) x
        (Fin.last w) = 0)
    (hrunY : ∀ Y, EnterOut (Prof.span P₁) w p D.LH Y →
      (Y *ᵥ mono w w) ⟨c, by omega⟩ = 0) :
    StartCountsOff D heF hwF' d := by
  classical
  obtain ⟨hfc, cbM, hpE, hfreeP, hfreeM⟩ := cellSetting_facts K hS hχ hch hper hwid hM hspan hk2 hkM
    hsK hini hterm hcells hKwin hearlyP hearlyT hattain
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hfr := free_before_start hearlyP hearlyT 1 le_rfl (by omega)
  subst hwid
  subst hM
  have hsp : Prof.span P₁ = span χ.D * p + χ.ω.width :=
    (Prof.span_cells (P := P₁)).symm.trans hspF
  have hsp₂ : Prof.span P₂ = span χ.D * p + χ.ω.width := hspan.trans hsp
  have hw0' : 0 < χ.ω.width := by omega
  have hdw : d < χ.ω.width := by omega
  have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by have := D.hws; omega
  -- the heights of the outer
  have cR : IsCut (castBoard P₂ hspan) (p + (χ.ω.width + 1)) := by
    have := (hfc 1 (by omega) hfr.1).2
    rwa [one_mul] at this
  have cL : IsCut (castBoard P₂ hspan) ((span χ.D - 1) * p) :=
    (hfc (span χ.D - 1) (by omega) hfr.2).1
  obtain ⟨hh1, hh2⟩ := free_heads_heights ⟨hχ, hper⟩ hch P₁ P₂ 0
    (SkewGluing.translate_zero).symm hS hspan cR cL
  have hhM : heightB χ.D (span χ.D - 1) = 1 := heightB_pred hχ.1
  have hjh : heightB χ.D 0 = heightB χ.D 1 := by rw [heightB_zero, hh1]
  have hjhR : heightB χ.D (span χ.D - 1 - 1) = heightB χ.D (span χ.D - 1) := by
    rw [hhM, show span χ.D - 1 - 1 = span χ.D - 2 by omega, hh2]
  -- the cuts of the source at the windows `0, p, (M - 1) p, M p`
  have hfcD : FreeHeadCuts D.LH p χ.ω.width (span χ.D) (CoverHead P₂ p χ.ω.width) := by
    rw [hLH]; exact hfc
  have hnc0 : ¬ CoverHead P₂ p χ.ω.width 0 := not_cover_zero
  have hncM : ¬ CoverHead P₂ p χ.ω.width (span χ.D) := not_cover_top hsp₂
  have hnc1 := hfr.1
  have hncM1 := hfr.2
  obtain ⟨⟨a1, a2, -, a4, a5, -⟩, -⟩ := twelve_cuts_of_free D.hF D.hH D.h0F D.h0H D.hlastF
    D.hlastH D.hχ hsp hfcD (j := 1) (by omega) hnc0 hnc1 hncM1 hncM
  obtain ⟨⟨b1, b2, -, b4, b5, -⟩, -⟩ := twelve_cuts_of_free D.hF D.hH D.h0F D.h0H D.hlastF
    D.hlastH D.hχ hsp hfcD (j := span χ.D - 1) (by omega) hnc0 hncM1
    (by rw [show span χ.D - (span χ.D - 1) = 1 by omega]; exact hnc1) hncM
  obtain ⟨⟨d1, d2, -, d4, d5, -⟩, -⟩ := twelve_cuts_of_free D.hF D.hH D.h0F D.h0H D.hlastF
    D.hlastH D.hχ hsp hfcD (j := span χ.D) le_rfl hnc0 hncM
    (by rw [Nat.sub_self]; exact hnc0) hncM
  have cutsF : ∀ i, i ≤ span χ.D → (i = 0 ∨ i = 1 ∨ i = span χ.D - 1 ∨ i = span χ.D) →
      IsCut (Prof.properPaddedInverse P₁) (i * p) ∧
        IsCut (Prof.properPaddedInverse P₁) (i * p + (χ.ω.width + 1)) := by
    intro i hi hcase
    rw [← hLF]
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨by rw [zero_mul]; exact Strip.isCut_zero' _, by rw [zero_mul, zero_add]; exact D.cF0⟩
    · exact ⟨a1, a2⟩
    · exact ⟨b1, b2⟩
    · exact ⟨d1, d2⟩
  have cutsG : ∀ i, i ≤ span χ.D → (i = 0 ∨ i = 1 ∨ i = span χ.D - 1 ∨ i = span χ.D) →
      IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p) ∧
        IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p + (χ.ω.width + 1)) := by
    intro i hi hcase
    rw [← hLF]
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨by rw [zero_mul]; exact Strip.isCut_zero' _, by rw [zero_mul, zero_add]; exact D.cG0⟩
    · exact ⟨a4, a5⟩
    · exact ⟨b4, b5⟩
    · exact ⟨d4, d5⟩
  -- the plain corners of the source at the heads `1` and `M - 1`
  have hcP : Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0 := by
    have h := hrS (Fin.last χ.ω.width) (by simp; omega)
    rw [one_mul, ← hLF]
    exact h
  have hcM : Operators.blk (Prof.properPaddedInverse P₁) ((span χ.D - 1) * p)
      ((span χ.D - 1) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 := by
    have h := hrT (Fin.last χ.ω.width) (by simp; omega)
    have e1 : (span χ.D - 1) * p + (χ.ω.width + 1) + p = Prof.span P₁ + 1 := by
      have : span χ.D * p = (span χ.D - 1) * p + p := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    have hb := Operators.blk_antiT D.LF e1
    change Operators.blk (antiT D.LF) p p (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 at h
    rw [hb, antiT_apply, Fin.rev_last, Fin.rev_zero] at h
    rw [← hLF]
    exact h
  have hcorner : ∀ t, 1 ≤ t → t < span χ.D → (t = 1 ∨ t = span χ.D - 1) →
      Operators.blk (Prof.properPaddedInverse P₁) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 := by
    intro t ht1 htM hcase
    rcases hcase with rfl | rfl
    · exact hcP
    · exact hcM
  have hmaxP : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse P₁) (1 * p) d' :=
    fun d' h1 h2 => (hlo1.2.2.2.1 d' h1 h2).1
  have hmaxT : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (antiT (Prof.properPaddedInverse P₁)) (1 * p) d' :=
    fun d' h1 h2 => (hlo1.2.2.2.1 d' h1 h2).2
  have hFsrc : IsPaddedInverse (mulMat (Prof.span P₁) jtSeries) (Prof.properPaddedInverse P₁)
      D.CF D.IF := by rw [← hLF]; exact D.hF
  have hHmate : IsPaddedInverse (mulMat (Prof.span P₁) jtSeries) (castBoard P₂ hspan) D.CH D.IH := by
    rw [← hLH]; exact D.hH
  have cF : IsCut (Prof.properPaddedInverse P₁) (χ.ω.width + 1) := by rw [← hLF]; exact D.cF0
  have cFT : IsCut (antiT (Prof.properPaddedInverse P₁)) (χ.ω.width + 1) := by
    rw [← hLF]; exact D.cG0
  have cH : IsCut (castBoard P₂ hspan) (χ.ω.width + 1) := by rw [← hLH]; exact D.cH0
  have cHT : IsCut (antiT (castBoard P₂ hspan)) (χ.ω.width + 1) := by rw [← hLH]; exact D.cK0
  -- the cuts of the mate at the terminal window and at `0`
  have hwT : span χ.D * p + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by omega
  have cb : IsCut D.LH (span χ.D * p) := by rw [hLH]; exact cbM
  have cbw : IsCut D.LH (span χ.D * p + (χ.ω.width + 1)) := by
    rw [show span χ.D * p + (χ.ω.width + 1) = Prof.span P₁ + 1 by omega]; exact isCut_top _
  have hc1 : IsCut D.LH 0 := Strip.isCut_zero' D.LH
  have hc2 : IsCut D.LH (0 + (χ.ω.width + 1)) := by simpa using D.cH0
  have hc1T : IsCut (antiT D.LH) 0 := Strip.isCut_zero' (antiT D.LH)
  have hc2T : IsCut (antiT D.LH) (0 + (χ.ω.width + 1)) := by simpa using D.cK0
  intro e he hweak E hE hsum
  -- the span of the color
  have hstart : p + 0 ∈ startsColor eF E.s ∨ p + 0 ∈ startsColor (turnPair eF) E.s := by
    have c1 := headBoard_start_cases (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2) E.s 0
    have c2 := headBoard_start_cases (HeadBoard.ofWindow (turnPair_mono eF heF)
      (turnPair_weak eF hwF') (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2) E.s 0
    rcases c1 with h | h
    · right
      have h' : (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).start E.s 0 = 1 := by omega
      exact ((ofWindow_start (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2 E.hirr 0).mp h').1
    · left
      exact ((ofWindow_start heF hwF' D.hF D.hws D.cF1 D.cF2 E.hirr 0).mp h).1
  have hCS : ColorSpan E.s d := by
    have h1 : ColorSpan E.s (E.b : ℕ) := hstart.elim
      (fun h => colorSpan_of_pole heF hwF' E h)
      (fun h => colorSpan_of_pole (turnPair_mono eF heF) (turnPair_weak eF hwF') E h)
    rw [hE] at h1
    exact h1
  -- the caps of the source
  obtain ⟨hcaps, hN, hcutM⟩ := Operators.source_caps_of_cuts ⟨hχ, hper⟩ hch P₁ 0
    (SkewGluing.translate_zero).symm hw0' (by omega) hFsrc eF heF hwF' hjh hjhR cutsF cutsG hcorner
    E.hirr.prime hCS hmaxP hmaxT
  -- the initial heads of the mate are those of the source
  have hiniP : ∀ y, y ≤ χ.ω.width → (y ∈ startsColor e E.s ↔ y ∈ startsColor eF E.s) :=
    fun y hy => (initial_starts_eq P₁ P₂ hspan (by omega) cF cFT cH cHT hwF hwL hFsrc hHmate heF
      hwF' he hweak E.s hy).1
  have hiniT : ∀ y, y ≤ χ.ω.width →
      (y ∈ startsColor (turnPair e) E.s ↔ y ∈ startsColor (turnPair eF) E.s) :=
    fun y hy => (initial_starts_eq P₁ P₂ hspan (by omega) cF cFT cH cHT hwF hwL hFsrc hHmate heF
      hwF' he hweak E.s hy).2
  -- the heads of the mate
  obtain ⟨hL', h0', hlast'⟩ := board_antiT D.hH D.h0H D.hlastH
  -- the gauges
  have hU : constantCoeff (unitU (Prof.span P₁) D.LH jtSeries) = 1 :=
    Domino.constantCoeff_unitU D.hH D.h0H
  have hU' : constantCoeff (unitU (Prof.span P₁) (antiT D.LH) jtSeries) = 1 :=
    Domino.constantCoeff_unitU hL' h0'
  have hH0c : constantCoeff (jtSeries : PowerSeries LambdaField) = 1 := constantCoeff_jtSeries
  have hu : constantCoeff ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) = 1 := by
    rw [PowerSeries.constantCoeff_inv, hU]; simp
  have hv : constantCoeff (jtSeries * unitU (Prof.span P₁) D.LH jtSeries) = 1 := by
    rw [map_mul, hH0c, hU]; simp
  have huM : constantCoeff ((unitU (Prof.span P₁) (antiT D.LH) jtSeries)⁻¹) = 1 := by
    rw [PowerSeries.constantCoeff_inv, hU']; simp
  have hvM : constantCoeff (jtSeries * unitU (Prof.span P₁) (antiT D.LH) jtSeries) = 1 := by
    rw [map_mul, hH0c, hU']; simp
  have hBp := blk_projOp_head D.LH D.hws D.cH1 D.cH2
  have hBt := blk_projOp_head D.LH hwT cb cbw
  have hB0 := blk_projOp_head D.LH hw0 hc1 hc2
  have hBm := blk_projOp_head (antiT D.LH) D.hws D.cK1 D.cK2
  -- `eq:free-first` in the matrix form
  have hW := constantCoeff_boardW_ne_zero D.hH D.h0H D.hlastH
  have hfreeP' : ∀ x, rhoRow χ.ω.width (boardW (Prof.span P₁) D.LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (χ.ω.width + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (span χ.D * p) (span χ.D * p)
          (χ.ω.width + 1) *ᵥ x := by
    rw [hLH]; simpa only [one_mul] using hfreeP
  obtain ⟨col, hcol⟩ := matrix_form_of_free hW
    (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (χ.ω.width + 1) -
      Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (span χ.D * p) (span χ.D * p)
        (χ.ω.width + 1))
    (fun x hx => by rw [Matrix.sub_mulVec, hfreeP' x hx, sub_self])
  -- the deviation of `lem:enter` at the first head
  have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span P₁ →
      ∃ Dk : DerL, IsVariation Dk (Prof.span P₁) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    fun k hk1 hkm => by
      obtain ⟨Dk, hD⟩ := Ribbon.exists_variation (Prof.span P₁) k hk1 hkm
      exact ⟨Dk, hD⟩
  obtain ⟨Y, hY⟩ := enter_of_data D
  have hYfull := hY
  obtain ⟨hY0, hp, -, -, hpolar⟩ := hY
  simp only [hBp, hBm, hB0] at hp hpolar
  obtain ⟨hrowP, hrowM⟩ := mate_row0_vanish he hweak D.hH D.h0H D.hlastH heF hwF' D.hF D.h0F
    D.hlastF D.hχ D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0 D.cK0 D.cF0
    D.cG0 hvar hrS hrT
  have hz := proj_blk_first_row_zero D.hH D.h0H hw0 D.cH0
  rw [hB0] at hz
  obtain ⟨hvanA, hXa⟩ := gauged_vanishing_of_enter
    (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2)
    (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' D.hws D.cK1 D.cK2)
    (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2)
    ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) (jtSeries * unitU (Prof.span P₁) D.LH jtSeries)
    ((unitU (Prof.span P₁) (antiT D.LH) jtSeries)⁻¹)
    (jtSeries * unitU (Prof.span P₁) (antiT D.LH) jtSeries) d (by omega) hrowP hrowM Y hY0 hp
    hpolar hz
  have hdiagA : dDiag (mulMat χ.ω.width ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) *
      ((HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).L -
        (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2).L) *
      mulMat χ.ω.width (jtSeries * unitU (Prof.span P₁) D.LH jtSeries)) d c = 0 := by
    unfold dDiag
    rw [dif_pos (by omega)]
    have hc0 : (⟨c, by omega⟩ : Fin (χ.ω.width + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [← hXa ⟨c, by omega⟩ ⟨c + d, by omega⟩ hc0]
    have h := hrunY Y hYfull
    rw [mulVec_mono Y (le_refl _) ⟨c, by omega⟩] at h
    have e : (⟨c + d, by omega⟩ : Fin (χ.ω.width + 1)) = ⟨χ.ω.width, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [e]; exact h
  -- the pointwise agreement off the first row
  have hturn : ∀ x, x ≤ c →
      ((HeadBoard.ofWindow he hweak D.hH hwT cb cbw).start E.s x = 1 ↔
        (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' hw0 hc1T hc2T).start
          E.s (c - x) = 1) := fun x hx =>
    start_terminal_turn he hweak D.hH D.h0H D.hlastH (b := span χ.D * p) (w := χ.ω.width)
      (by omega) hwT cb cbw hw0 hc1T hc2T E.hirr (σ := d) (c := c) hCS (by omega) hx
  have hH0P : ∀ x, (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2).start E.s x = 1 ↔
      (x ∈ startsColor e E.s ∧ x < χ.ω.width + 1) := fun x => by
    have := ofWindow_start he hweak D.hH hw0 hc1 hc2 E.hirr x
    rwa [zero_add] at this
  have hH0M : ∀ x, (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' hw0 hc1T
      hc2T).start E.s x = 1 ↔ (x ∈ startsColor (turnPair e) E.s ∧ x < χ.ω.width + 1) :=
    fun x => by
    have := ofWindow_start (turnPair_mono e he) (turnPair_weak e hweak) hL' hw0 hc1T hc2T E.hirr x
    rwa [zero_add] at this
  have hpoint := startsOff_of_caps (m := Prof.span P₁) (w := χ.ω.width) (p := p)
    (M := span χ.D) (σ := d) (c := c) heF hwF'
    (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2)
    (HeadBoard.ofWindow he hweak D.hH hwT cb cbw)
    (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2)
    (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' hw0 hc1T hc2T)
    ((unitU (Prof.span P₁) D.LH jtSeries)⁻¹) (jtSeries * unitU (Prof.span P₁) D.LH jtSeries) hu hv
    E hE hCS (by omega) hsp (by omega) hW col
    (by
      have h := hcol
      rw [hBp, hBt] at h
      exact h)
    (fun x hx => by
      have h : (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (χ.ω.width + 1) -
          Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (span χ.D * p) (span χ.D * p)
            (χ.ω.width + 1)) x (Fin.last χ.ω.width) = 0 := by
        by_cases hx0 : (x : ℕ) = 0
        · have hx0' : x = 0 := Fin.ext hx0
          subst hx0'
          rw [Matrix.sub_apply, hnsP, terminal_corner_zero D.hH D.hlastH
            (by omega : span χ.D * p + χ.ω.width = Prof.span P₁), sub_zero]
        · exact hlastCol x (by omega) hx
      rw [hBp, hBt] at h
      exact h)
    hturn hvanA hdiagA hH0P hH0M hiniP hiniT hcutM hcaps.1 hcaps.2 hN
  exact Finset.sum_congr rfl fun k' hk' => hpoint (k' + 1) (by omega)

end SkewRestorationClock.Cell
