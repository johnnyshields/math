/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2UnitRow
import SkewRestorationClock.Compensation.Comp2UnitBits
import SkewRestorationClock.Compensation.Comp2SumProfiles
import SkewRestorationClock.Compensation.Comp2DiffGen
import SkewRestorationClock.Strip.WordsFree

/-!
# The `0`-diagonal at width one from the paired sum and the unit indicators

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:unique-end`, `d = 0`, `eq:sign-path`: "For units use the same tests with the actual indicator
values in place of residues") at width `w = 1`, where the `0`-diagonal of a deviation of `lem:enter`
is the single entry `Y 1 1`.

* `proj_entry_last_w1`: for a window of width one with the bare corner `L[0, 1]` zero, the entry
  `(1, 1)` of the projected head is the indicator of the row flag `1` of the window.
* `uniqueEndDiag_zero_w1`: if the paired sums of the projected heads of the mate and of the source
  agree at the windows `s` and `0` (`hsum_of_profiles'`), the bare first rows of the source heads
  vanish above `0`, and the source indicators of the row flag `1` of the two readings agree
  (`hsig`), then `UniqueEndDiag D 0`.  When the source indicators differ (`Σ = 1`) the local data
  do not decide `Y 1 1 ∈ {0, r(e_0)}`; that case is the global sign path of the paper.
* `uniqueEndDiag_zero_w1_flags`: if the mate's row flag `1` is the same at the window `s` and at the
  initial window, `UniqueEndDiag D 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Cell

section Entry

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}

/-- **The entry `(1, 1)` of a width-one projected head with zero bare corner** is the indicator of
the row flag `1` of the window. -/
theorem proj_entry_last_w1 (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) {a : ℕ} (hw : a + (1 + 1) ≤ m + 1) (c1 : IsCut L a)
    (c2 : IsCut L (a + (1 + 1))) (hcor : Operators.blk L a a (1 + 1) 0 1 = 0) :
    Operators.blk (projOp m L jtSeries) a a (1 + 1) 1 1 =
      if (1 : Fin (1 + 1)) ∈ winSel a 1 hw I then 1 else 0 := by
  have hU : constantCoeff (unitU m L jtSeries) = 1 := unitU_const hL h0
  have hUi : coeff 0 (unitU m L jtSeries)⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hU]; simp
  have hV : coeff 0 (jtSeries * unitU m L jtSeries) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, hU, constantCoeff_jtSeries]; simp
  -- the bare entry
  have hb := isPaddedInverse_blk hL hw c1 c2
  have hfl := hb.flags_right 1
  have hmul : (mulMat 1 jtSeries * Operators.blk L a a (1 + 1)) 1 1 =
      Operators.blk L a a (1 + 1) 1 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [mulMat_apply, constantCoeff_jtSeries, coeff_zero_eq_constantCoeff_apply, hcor]
  change (mulMat 1 jtSeries * Operators.blk L a a (1 + 1)) 1 1 = _ at hfl
  rw [hmul] at hfl
  rw [blk_projOp_head L hw c1 c2]
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.mul_apply, mulMat_apply]
  simp [hcor, hUi, hV, hfl, winSel]

end Entry

section Diag

theorem ind_arith {K : Type*} [Field K] [CharZero K] (p q p0 q0 s1 s2 : Prop) [Decidable p]
    [Decidable q] [Decidable p0] [Decidable q0] [Decidable s1] [Decidable s2] (z : K)
    (h1 : (if p then (1 : K) else 0) - (if p0 then 1 else 0) = z)
    (h2 : (if q then (1 : K) else 0) - (if q0 then 1 else 0) = -z)
    (h3 : (if p then (1 : K) else 0) + (if q then 1 else 0) =
      (if s1 then 1 else 0) + (if s2 then 1 else 0))
    (hs : s1 ↔ s2) : z = 0 := by
  by_cases a : p <;> by_cases b : q <;> by_cases c : p0 <;> by_cases d : q0 <;>
    by_cases e : s1 <;> have e' : s2 ↔ s1 := hs.symm <;> simp [a, b, c, d, e, e'] at h1 h2 h3 <;>
    first | exact h1.symm | exact h2 | exact h1 | exact h2.symm |
      (exfalso; have h : (2 : K) = 0 := by
        first | linear_combination h1 + h2 | linear_combination -(h1 + h2) |
          linear_combination h2 - h1 | linear_combination h1 - h2
       exact absurd h two_ne_zero) | (exfalso; norm_num at h1 h2 h3)


variable {m s : ℕ}

/-- The bare first row of the initial window is zero. -/
theorem blk_zero_row0 {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C) {w : ℕ}
    (hw : 0 + (w + 1) ≤ m + 1) (k : Fin (w + 1)) : Operators.blk L 0 0 (w + 1) 0 k = 0 := by
  rw [blk_apply_win L hw]
  exact hL.row_eq_zero _ (by simpa [winEmb] using h0) _

/-- **`UniqueEndDiag D 0` at width one.** -/
theorem uniqueEndDiag_zero_w1 (D : EnterBoardData m 1 s) (hw0 : 0 + (1 + 1) ≤ m + 1)
    (hSU : SrcUnit D.LF s 1)
    (hpair : Operators.blk (projOp m D.LH jtSeries) s s (1 + 1) +
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (1 + 1) =
      Operators.blk (projOp m D.LF jtSeries) s s (1 + 1) +
        Operators.blk (projOp m (antiT D.LF) jtSeries) s s (1 + 1))
    (hsig : ((1 : Fin (1 + 1)) ∈ winSel s 1 D.hws D.IF ↔
      (1 : Fin (1 + 1)) ∈ winSel s 1 D.hws (D.CF.map Fin.revPerm.toEmbedding))) :
    UniqueEndDiag D 0 := by
  classical
  intro Y hY i j hij
  obtain ⟨hY0, hp, hm, -⟩ := hY
  obtain ⟨hL', h0', hl'⟩ := board_antiT D.hH D.h0H D.hlastH
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT D.hF D.h0F D.hlastF
  -- the mate's bare corners vanish
  obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq D.hH)
  have hweak := padded_col_le_row D.hH e he
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq D.hF)
  have hwF := padded_col_le_row D.hF eF heF
  have hvar : ∀ k, 1 ≤ k → k ≤ m →
      ∃ Dk : DerL, IsVariation Dk m jtSeries ((X : LambdaField⟦X⟧) ^ k) := fun k hk1 hkm => by
    obtain ⟨Dk, hD⟩ := Ribbon.exists_variation m k hk1 hkm
    exact ⟨Dk, hD⟩
  obtain ⟨hvP, hvM⟩ := mate_row0_vanish (d := 0) he hweak D.hH D.h0H D.hlastH heF hwF D.hF D.h0F
    D.hlastF D.hχ D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0 D.cK0 D.cF0
    D.cG0 hvar hSU.1 hSU.2
  have kP : Operators.blk D.LH s s (1 + 1) 0 1 = 0 := hvP 1 (by norm_num)
  have kM : Operators.blk (antiT D.LH) s s (1 + 1) 0 1 = 0 := hvM 1 (by norm_num)
  have kS : Operators.blk D.LF s s (1 + 1) 0 1 = 0 := hSU.1 1 (by norm_num)
  have kT : Operators.blk (antiT D.LF) s s (1 + 1) 0 1 = 0 := hSU.2 1 (by norm_num)
  have kP0 : Operators.blk D.LH 0 0 (1 + 1) 0 1 = 0 := blk_zero_row0 D.hH D.h0H hw0 1
  have kM0 : Operators.blk (antiT D.LH) 0 0 (1 + 1) 0 1 = 0 := blk_zero_row0 hL' h0' hw0 1
  have c0 : IsCut D.LH 0 := Operators.isCut_zero _
  have c0' : IsCut D.LH (0 + (1 + 1)) := by simpa using D.cH0
  have d0 : IsCut (antiT D.LH) 0 := Operators.isCut_zero _
  have d0' : IsCut (antiT D.LH) (0 + (1 + 1)) := by simpa using D.cK0
  -- the entries `(1, 1)` are row-flag indicators
  have eP := proj_entry_last_w1 D.hH D.h0H D.hws D.cH1 D.cH2 kP
  have eM := proj_entry_last_w1 hL' h0' D.hws D.cK1 D.cK2 kM
  have eS := proj_entry_last_w1 D.hF D.h0F D.hws D.cF1 D.cF2 kS
  have eT := proj_entry_last_w1 hF' h0F' D.hws D.cG1 D.cG2 kT
  have eP0 := proj_entry_last_w1 D.hH D.h0H hw0 c0 c0' kP0
  have eM0 := proj_entry_last_w1 hL' h0' hw0 d0 d0' kM0
  have hsum11 := congrFun (congrFun hpair 1) 1
  simp only [Matrix.add_apply] at hsum11
  have hp11 := congrFun (congrFun hp 1) 1
  have hm11 := congrFun (congrFun hm 1) 1
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
    smul_eq_mul, coeffVec_apply, coeff_one] at hp11 hm11
  have hz : Y 1 1 = 0 := by
    rw [eP, eP0] at hp11
    rw [eM, eM0] at hm11
    rw [eP, eM, eS, eT] at hsum11
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte, zero_mul, one_mul, zero_add,
      neg_mul] at hp11 hm11
    exact ind_arith _ _ _ _ _ _ (Y 1 1) hp11 hm11 hsum11 hsig
  fin_cases i <;> fin_cases j <;> simp_all

/-- **`UniqueEndDiag D 0` at width one when the mate's row flag `1` is the same at the window `s`
and at the initial window.** -/
theorem uniqueEndDiag_zero_w1_flags (D : EnterBoardData m 1 s) (hw0 : 0 + (1 + 1) ≤ m + 1)
    (hSU : SrcUnit D.LF s 1)
    (hflag : ((1 : Fin (1 + 1)) ∈ winSel s 1 D.hws D.IH ↔
      (1 : Fin (1 + 1)) ∈ winSel 0 1 hw0 D.IH)) :
    UniqueEndDiag D 0 := by
  classical
  intro Y hY i j hij
  obtain ⟨hY0, hp, hm, -⟩ := hY
  obtain ⟨hL', h0', hl'⟩ := board_antiT D.hH D.h0H D.hlastH
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT D.hF D.h0F D.hlastF
  -- the mate's bare corners vanish
  obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq D.hH)
  have hweak := padded_col_le_row D.hH e he
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq D.hF)
  have hwF := padded_col_le_row D.hF eF heF
  have hvar : ∀ k, 1 ≤ k → k ≤ m →
      ∃ Dk : DerL, IsVariation Dk m jtSeries ((X : LambdaField⟦X⟧) ^ k) := fun k hk1 hkm => by
    obtain ⟨Dk, hD⟩ := Ribbon.exists_variation m k hk1 hkm
    exact ⟨Dk, hD⟩
  obtain ⟨hvP, hvM⟩ := mate_row0_vanish (d := 0) he hweak D.hH D.h0H D.hlastH heF hwF D.hF D.h0F
    D.hlastF D.hχ D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0 D.cK0 D.cF0
    D.cG0 hvar hSU.1 hSU.2
  have kP : Operators.blk D.LH s s (1 + 1) 0 1 = 0 := hvP 1 (by norm_num)
  have kM : Operators.blk (antiT D.LH) s s (1 + 1) 0 1 = 0 := hvM 1 (by norm_num)
  have kS : Operators.blk D.LF s s (1 + 1) 0 1 = 0 := hSU.1 1 (by norm_num)
  have kT : Operators.blk (antiT D.LF) s s (1 + 1) 0 1 = 0 := hSU.2 1 (by norm_num)
  have kP0 : Operators.blk D.LH 0 0 (1 + 1) 0 1 = 0 := blk_zero_row0 D.hH D.h0H hw0 1
  have kM0 : Operators.blk (antiT D.LH) 0 0 (1 + 1) 0 1 = 0 := blk_zero_row0 hL' h0' hw0 1
  have c0 : IsCut D.LH 0 := Operators.isCut_zero _
  have c0' : IsCut D.LH (0 + (1 + 1)) := by simpa using D.cH0
  have d0 : IsCut (antiT D.LH) 0 := Operators.isCut_zero _
  have d0' : IsCut (antiT D.LH) (0 + (1 + 1)) := by simpa using D.cK0
  -- the entries `(1, 1)` are row-flag indicators
  have eP := proj_entry_last_w1 D.hH D.h0H D.hws D.cH1 D.cH2 kP
  have eM := proj_entry_last_w1 hL' h0' D.hws D.cK1 D.cK2 kM
  have eS := proj_entry_last_w1 D.hF D.h0F D.hws D.cF1 D.cF2 kS
  have eT := proj_entry_last_w1 hF' h0F' D.hws D.cG1 D.cG2 kT
  have eP0 := proj_entry_last_w1 D.hH D.h0H hw0 c0 c0' kP0
  have eM0 := proj_entry_last_w1 hL' h0' hw0 d0 d0' kM0
  have hp11 := congrFun (congrFun hp 1) 1
  have hm11 := congrFun (congrFun hm 1) 1
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
    smul_eq_mul, coeffVec_apply, coeff_one] at hp11 hm11
  have hz : Y 1 1 = 0 := by
    rw [eP, eP0] at hp11
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte, zero_mul, one_mul, zero_add] at hp11
    rw [if_congr hflag rfl rfl, sub_self] at hp11
    exact hp11.symm
  fin_cases i <;> fin_cases j <;> simp_all

theorem srcUnit_antiT {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {s w : ℕ}
    (h : SrcUnit L s w) : SrcUnit (antiT L) s w := by
  refine ⟨h.2, fun y hy => ?_⟩
  rw [Operators.antiT_antiT]; exact h.1 y hy

/-- **`UniqueEndDiag` of the data and of its turn at width one from the stationarity of the mate's
row flag `1` in both readings.** -/
theorem uniqueEndDiag_both_w1_flags (D : EnterBoardData m 1 s) (hw0 : 0 + (1 + 1) ≤ m + 1)
    (hSU : SrcUnit D.LF s 1)
    (hflag : ((1 : Fin (1 + 1)) ∈ winSel s 1 D.hws D.IH ↔
      (1 : Fin (1 + 1)) ∈ winSel 0 1 hw0 D.IH))
    (hflagT : ((1 : Fin (1 + 1)) ∈ winSel s 1 D.hws (D.CH.map Fin.revPerm.toEmbedding) ↔
      (1 : Fin (1 + 1)) ∈ winSel 0 1 hw0 (D.CH.map Fin.revPerm.toEmbedding))) :
    UniqueEndDiag D 0 ∧ UniqueEndDiag D.turn 0 :=
  ⟨uniqueEndDiag_zero_w1_flags D hw0 hSU hflag,
    uniqueEndDiag_zero_w1_flags D.turn hw0 (srcUnit_antiT hSU) hflagT⟩

/-- **`UniqueEndDiag` of the data and of its turn at width one.** -/
theorem uniqueEndDiag_both_w1 (D : EnterBoardData m 1 s) (hw0 : 0 + (1 + 1) ≤ m + 1)
    (hSU : SrcUnit D.LF s 1)
    (hpair : Operators.blk (projOp m D.LH jtSeries) s s (1 + 1) +
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (1 + 1) =
      Operators.blk (projOp m D.LF jtSeries) s s (1 + 1) +
        Operators.blk (projOp m (antiT D.LF) jtSeries) s s (1 + 1))
    (hsig : ((1 : Fin (1 + 1)) ∈ winSel s 1 D.hws D.IF ↔
      (1 : Fin (1 + 1)) ∈ winSel s 1 D.hws (D.CF.map Fin.revPerm.toEmbedding))) :
    UniqueEndDiag D 0 ∧ UniqueEndDiag D.turn 0 := by
  refine ⟨uniqueEndDiag_zero_w1 D hw0 hSU hpair hsig, ?_⟩
  refine uniqueEndDiag_zero_w1 D.turn hw0 (srcUnit_antiT hSU) ?_ ?_
  · show Operators.blk (projOp m (antiT D.LH) jtSeries) s s (1 + 1) +
        Operators.blk (projOp m (antiT (antiT D.LH)) jtSeries) s s (1 + 1) =
      Operators.blk (projOp m (antiT D.LF) jtSeries) s s (1 + 1) +
        Operators.blk (projOp m (antiT (antiT D.LF)) jtSeries) s s (1 + 1)
    rw [Operators.antiT_antiT, Operators.antiT_antiT,
      add_comm (Operators.blk (projOp m (antiT D.LH) jtSeries) s s (1 + 1)),
      add_comm (Operators.blk (projOp m (antiT D.LF) jtSeries) s s (1 + 1))]
    exact hpair
  · show (1 : Fin (1 + 1)) ∈ winSel s 1 D.hws (D.CF.map Fin.revPerm.toEmbedding) ↔
      (1 : Fin (1 + 1)) ∈ winSel s 1 D.hws ((D.IF.map Fin.revPerm.toEmbedding).map
        Fin.revPerm.toEmbedding)
    rw [map_rev_map_rev]; exact hsig.symm

/-- **`UniqueEndDiag` at width one for the board data of a Schur-equal pair of profiles.**  The
paired sum of the projected heads is `hsum_profiles_own`. -/
theorem uniqueEndDiag_w1_of_profiles {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hm : Prof.span PF = Prof.span PH) (hS : PF.schur = PH.schur)
    (D : EnterBoardData (Prof.span PH) 1 s) (hLH : D.LH = Prof.properPaddedInverse PH)
    (hLF : D.LF = castBoard PF hm) (hw0 : 0 + (1 + 1) ≤ Prof.span PH + 1)
    (hSU : SrcUnit D.LF s 1)
    (hsig : ((1 : Fin (1 + 1)) ∈ winSel s 1 D.hws D.IF ↔
      (1 : Fin (1 + 1)) ∈ winSel s 1 D.hws (D.CF.map Fin.revPerm.toEmbedding))) :
    UniqueEndDiag D 0 ∧ UniqueEndDiag D.turn 0 := by
  have hpos : 0 < Prof.span PF := by have := D.hws; omega
  refine uniqueEndDiag_both_w1 D hw0 hSU ?_ hsig
  rw [hLH, hLF, blk_projOp_cast PF hm, blk_projOp_cast_turn PF hm]
  exact (Strip.hsum_profiles_own PF PH hm.symm hS hpos s 1).symm

end Diag

end SkewRestorationClock.Compensation
