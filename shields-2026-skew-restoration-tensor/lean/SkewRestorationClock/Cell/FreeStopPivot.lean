/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopPivot.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopEnd
import SkewRestorationClock.Cell.FreeStopAdmit
import SkewRestorationClock.Cell.FreeStopChartSig

/-!
# `eq:pivot` for the end heads of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`, `eq:pivot`): "By `eq:free-first`, `B_1^σ - T_σ` is a column times `ρ`.  Its first row
is zero since the two corners vanish by nonspanning and terminal clipping, and `ρ(e_w) = 1`.  As
`T_σ = A_{-σ}^*`, `D e_w ∈ z^c R` and `[z^c] D e_w = -r`."

* `first_row_eq_of_free`: if `B x = T x` on `ker ρ` and the corners `B_{0,w}`, `T_{0,w}` agree, the first
  rows of `B` and `T` agree.
* `pivot_of_data`: for the board data `D` with terminal window `b`, `eq:free-first` in both reads at the
  window `s`, equal corners, and the first rows of the two reads at `s` agreeing above `d`, the pivot of
  the initial heads: `hpiv0` and `hpivc` of `FirstRowStop`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

variable {m w s : ℕ}

/-- **The first row of `B - T` vanishes when `B = T` on `ker ρ` and the corners agree.** -/
theorem first_row_eq_of_free {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (B T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hker : ∀ x, rhoRow w W ⬝ᵥ x = 0 → B *ᵥ x = T *ᵥ x)
    (hcor : B 0 (Fin.last w) = T 0 (Fin.last w)) : ∀ j, B 0 j = T 0 j := by
  obtain ⟨col, hcol⟩ := matrix_form_of_free hW (B - T) (fun x hx => by
    rw [Matrix.sub_mulVec, hker x hx, sub_self])
  have hρ : rhoRow w W (Fin.last w) = constantCoeff W := by
    simp [rhoRow, coeff_zero_eq_constantCoeff]
  have h0 : col 0 = 0 := by
    have := congrFun (congrFun hcol 0) (Fin.last w)
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, hρ, hcor, sub_self] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hW
  intro j
  have := congrFun (congrFun hcol 0) j
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, h0, zero_mul] at this
  exact sub_eq_zero.mp this

/-- The paired end equality of the mate blocks at `0` and `b`. -/
abbrev PairedEndEq (D : EnterBoardData m w s) (b : ℕ) : Prop :=
  ∀ x, rhoRow w (boardW m D.LH jtSeries) ⬝ᵥ x = 0 →
    InKe w (((Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) -
        Operators.blk (projOp m D.LH jtSeries) b b (w + 1)) -
      adj (gram w (boardW m D.LH jtSeries)) (Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) -
        Operators.blk (projOp m D.LH jtSeries) b b (w + 1))) *ᵥ x)

/-- **`eq:pivot` for the end heads of the mate from the board data.** -/
theorem pivot_of_data (D : EnterBoardData m w s) {b d c : ℕ} (hb : b + w = m) (hcd : c + d = w)
    (cb : IsCut D.LH b) (hp : PairedEndEq D b)
    (hfreeP : ∀ x, rhoRow w (boardW m D.LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp m D.LH jtSeries) s s (w + 1) *ᵥ x =
        Operators.blk (projOp m D.LH jtSeries) b b (w + 1) *ᵥ x)
    (hfreeM : ∀ x, rhoRow w (boardW m D.LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) *ᵥ x =
        Operators.blk (projOp m (antiT D.LH) jtSeries) b b (w + 1) *ᵥ x)
    (hcorP : Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 (Fin.last w) =
      Operators.blk (projOp m D.LH jtSeries) b b (w + 1) 0 (Fin.last w))
    (hcorM : Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 (Fin.last w) =
      Operators.blk (projOp m (antiT D.LH) jtSeries) b b (w + 1) 0 (Fin.last w))
    (hrz : ∀ k : Fin (w + 1), d < (k : ℕ) →
      Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 k -
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 k = 0) :
    Vz ((Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) -
      Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1)) *ᵥ mono w w) c ∧
    ((Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) -
      Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1)) *ᵥ mono w w) ⟨c, by omega⟩ =
      -(Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 ⟨d, by omega⟩ -
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 ⟨d, by omega⟩) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  set E := endHeadsOfData D (b := b) hp with hE
  have hW := constantCoeff_boardW_ne_zero D.hH D.h0H D.hlastH
  have rP := first_row_eq_of_free hW _ _ hfreeP hcorP
  have rM := first_row_eq_of_free hW _ _ hfreeM hcorM
  have hT1 := endHeadsOfData_T_plus D (b := b) hp
  have hTm := endHeadsOfData_T_minus D hb hp
  have hA1 := endHeadsOfData_A_plus D (b := b) hp
  have hAm : E.A (-1) = Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1) := by
    exact endHeadsOfData_A_minus D hb cb hp
  have key := pivot_of_first_rows hW E
    (fun σ => if σ = 1 then Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0
      else Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0)
    (fun σ j => by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simp only [if_true]; rw [← hE] at hT1; rw [hT1]; exact (rP j).symm
      · simp only [hne, if_false]; rw [hTm]; exact (rM j).symm) hcd
    (fun j hj => by simpa [hne] using hrz j hj)
  rw [hA1, hAm] at key
  simp only [if_true, hne, if_false] at key
  exact ⟨key.1, key.2⟩

/-- **`FirstRowStop` for a chart source, from the data of the paper's route.**  The first-row signature of
the first head from the source (`firstRowSigAt_of_data`: the source first rows vanish above `d` and
differ at `d`), the pivot of the initial heads (`pivot_of_data`: `eq:free-first` in both reads, equal
corners), the `d`-diagonal (`uniqueEndDiag_of_source_once`), `lem:free-stop` for the run (`hrun`) and a
stop `k`.  No mirror window and no stationarity of the source blocks enters. -/
theorem firstRowStop_of_data (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1) {b d c : ℕ}
    (hb : b + w = m) (hcd : c + d = w) (hc : 1 ≤ c) (hd : 0 < d) (hdw : d < w + 1)
    (cb : IsCut D.LH b) (hp : PairedEndEq D b)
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
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 ⟨d, hdw⟩)
    (hfreeP : ∀ x, rhoRow w (boardW m D.LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp m D.LH jtSeries) s s (w + 1) *ᵥ x =
        Operators.blk (projOp m D.LH jtSeries) b b (w + 1) *ᵥ x)
    (hfreeM : ∀ x, rhoRow w (boardW m D.LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) *ᵥ x =
        Operators.blk (projOp m (antiT D.LH) jtSeries) b b (w + 1) *ᵥ x)
    (hcorP : Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 (Fin.last w) =
      Operators.blk (projOp m D.LH jtSeries) b b (w + 1) 0 (Fin.last w))
    (hcorM : Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 (Fin.last w) =
      Operators.blk (projOp m (antiT D.LH) jtSeries) b b (w + 1) 0 (Fin.last w))
    (honce : ∀ E : PoleExp, (E.b : ℕ) = d →
      (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).start E.s 0 +
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
          (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).start E.s 0 = 1 →
      ∑ l ∈ Finset.range (w + 1),
          (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s l =
        ∑ l ∈ Finset.range (w + 1), (HeadBoard.ofWindow he hweak D.hH hw0
          (Strip.isCut_zero' D.LH) (by simpa using D.cH0)).start E.s l ∧
        (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s 0 =
          (HeadBoard.ofWindow he hweak D.hH hw0 (Strip.isCut_zero' D.LH)
            (by simpa using D.cH0)).start E.s 0)
    (hrun : ∀ k, 2 ≤ k → StopAt D k → ∀ Y, EnterOut m w s D.LH Y →
      (Y *ᵥ mono w w) ⟨c, by omega⟩ = 0)
    (hk : ∃ k, 1 ≤ k ∧ StopAt D k) : FirstRowStop D := by
  obtain ⟨hr1, hr2⟩ := firstRowSigAt_of_data D hd hdw he hweak heF hwF hrS hrT hne
  have hrz : ∀ k : Fin (w + 1), d < (k : ℕ) →
      Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 k -
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 k = 0 :=
    fun k hk => sub_eq_zero.mpr (hr1 k hk)
  obtain ⟨p0, pc⟩ := pivot_of_data D hb hcd cb hp hfreeP hfreeM hcorP hcorM hrz
  exact ⟨d, c, hcd, hc, hd, hrz, sub_ne_zero.mpr hr2, p0, pc, hrun,
    uniqueEndDiag_of_source_once D hw0 hd hdw he hweak heF hwF hrS hrT honce, hk⟩

end SkewRestorationClock.Cell
