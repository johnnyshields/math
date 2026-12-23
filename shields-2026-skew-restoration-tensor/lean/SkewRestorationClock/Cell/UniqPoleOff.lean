/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqPoleOff.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopPole

/-!
# The `d`-diagonal from the counts of starts off the first row

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`): "Write
`z_l = n_{i+1}(l) - n_i(l)` [...] The terminal copy at `c` disappears by `M`, so every change is
nonpositive. No internal first position gains this color. [...] The total count drops by one, from
`m + 1` to `m`, so the only loss is at `c` on the last edge" and «Admitting a mark on a single copy»
(`prop:admission`): "Neither list contains zero, so the changes off the first row sum to zero."

The row-deleted deviation `X` has no first row, so the residue of its `d`-diagonal at the local
position `0` is `0` whatever the start indicators there are.  The residues at the positions `l ≥ 1` are
the changes `z_l` of the start indicators between the first head and the initial head, and the sum of
squares of the residues is controlled by the sum of the changes over the positions `l ≥ 1` alone.

* `diag_zero_of_counts_off` is `diag_zero_of_counts_pole` with the pair `hcount`, `hzero0` (the total
  over the head and the indicator at `0` agree) replaced by the single hypothesis `hoff`: the totals over
  the positions `1, …, w` agree.  The pair implies `hoff`; `hoff` also holds for the reading that does
  not own the terminal occurrence, which gains a start at the local position `0` at the first edge
  (`hzero0` fails there).
* `uniqueEndDiag_of_counts_pole_off` is the form for `EnterBoardData`.
* `uniqueEndDiag_of_source_once_off` is `uniqueEndDiag_of_source_once` with the counts `honce` replaced
  by the counts off the first row at the colors whose source pair starts once at `0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators PowerSeries Matrix
  Finset

variable {m w s : ℕ}

set_option maxHeartbeats 1600000 in
-- the proof assembles the residue calculation with several large gauged-matrix terms
/-- **The `d`-diagonal of `X_1` is zero from the counts of starts off the first row**, required only at
the colors whose start at the local position `0` differs between the two readings. -/
theorem diag_zero_of_counts_off {w : ℕ} (HP HM H0P : HeadBoard w) (uP vP uM vM : LambdaField⟦X⟧)
    (huP : constantCoeff uP = 1) (hvP : constantCoeff vP = 1)
    (huM : constantCoeff uM = 1) (hvM : constantCoeff vM = 1) (d : ℕ) (hd : 0 < d)
    (hdw : d < w + 1)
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
    (hoff : ∀ E : PoleExp, (E.b : ℕ) = d → HP.start E.s 0 ≠ HM.start E.s 0 →
      ∑ k ∈ range w, HP.start E.s (k + 1) = ∑ k ∈ range w, H0P.start E.s (k + 1))
    (hH0 : ∀ j, (mulMat w uP * H0P.L * mulMat w vP) 0 j = 0) :
    ∀ i j : Fin (w + 1), (i : ℕ) + d = (j : ℕ) → X i j = 0 := by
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
  have hvan : ∀ a c : Fin (w + 1), (a : ℕ) + d < (c : ℕ) →
      (mulMat w uP * (HP.L - H0P.L) * mulMat w vP) a c = 0 := by
    intro a c hac
    by_cases ha : a = 0
    · subst ha
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply,
        gauged_row0_zero uP vP HP.L d hrowP c (by omega), hH0, sub_zero]
    · rw [← hXa a c ha]; exact hup a c hac
  have hid := top_square (mulMat w uP * HP.L * mulMat w vP - mulMat w uM * HM.L * mulMat w vM)
    X d hd (by omega) hrz hX0 hup (hpolar _ _)
  have pP := gauge_peel uP vP huP hvP d (HP.L - H0P.L) _ rfl hvan
  have hD : ∀ x, x ≠ 0 → dDiag X d x = dDiag (HP.L - H0P.L) d x := by
    intro x hx
    rw [pP.2 x]
    unfold dDiag
    split_ifs with h
    · exact hXa _ _ (fun h0 => hx (by simpa using congrArg Fin.val h0))
    · rfl
  have hD0 : dDiag X d 0 = 0 := by
    unfold dDiag
    split_ifs with h
    · exact hX0 _
    · rfl
  -- the poles of `r`
  have e1 := gauge_row0 uP vP huP hvP d HP.L hrowP
  have e2 := gauge_row0 uM vM huM hvM d HM.L hrowM
  unfold dDiag at e1 e2
  simp only [Nat.zero_add, hdw, dite_true] at e1 e2
  have e1' : (mulMat w uP * HP.L * mulMat w vP) 0 ⟨d, hdw⟩ = HP.L 0 ⟨d, hdw⟩ := e1
  have e2' : (mulMat w uM * HM.L * mulMat w vM) 0 ⟨d, hdw⟩ = HM.L 0 ⟨d, hdw⟩ := e2
  have hsing : ∀ E : PoleExp,
      ¬ Regular (E.ι ((mulMat w uP * HP.L * mulMat w vP - mulMat w uM * HM.L * mulMat w vM)
        0 ⟨d, hdw⟩)) →
      ∀ l ∈ range (w + 1), Regular (E.ι (dDiag X d l)) := by
    intro E hE l hl
    by_cases hb : (E.b : ℕ) = d
    swap
    · exact absurd (by
        rw [Matrix.sub_apply, e1', e2', map_sub]
        exact (row0_regular HP E d hd hdw hrowP hb).sub (row0_regular HM E d hd hdw hrowM hb)) hE
    have hrpole : SimplePole (E.ι ((mulMat w uP * HP.L * mulMat w vP -
        mulMat w uM * HM.L * mulMat w vM) 0 ⟨d, hdw⟩))
        (((HP.start E.s 0 : ℤ) : KK) - ((HM.start E.s 0 : ℤ) : KK)) := by
      rw [Matrix.sub_apply, e1', e2', map_sub]
      have h1 := simplePole_dDiag HP E.hs E.hirr E.ι E.hι 0
      have h2 := simplePole_dDiag HM E.hs E.hirr E.ι E.hι 0
      subst hb
      have e3 : dDiag HP.L (E.b : ℕ) 0 = HP.L 0 ⟨(E.b : ℕ), hdw⟩ := by
        unfold dDiag; simp [hdw]
      have e4 : dDiag HM.L (E.b : ℕ) 0 = HM.L 0 ⟨(E.b : ℕ), hdw⟩ := by
        unfold dDiag; simp [hdw]
      rw [e3] at h1
      rw [e4] at h2
      exact h1.sub h2
    have hdiff : HP.start E.s 0 ≠ HM.start E.s 0 := fun h => hE (by
      have := hrpole
      rw [h, sub_self] at this
      exact this.regular_of_zero)
    -- the changes of the start indicators off the first row
    set zi : ℕ → ℤ := fun l' => if l' = 0 then 0 else HP.start E.s l' - H0P.start E.s l' with hzi
    have hres : ∀ l' ∈ range (w + 1), SimplePole (E.ι (dDiag X d l')) ((zi l' : ℤ) : KK) := by
      intro l' _
      by_cases hl0 : l' = 0
      · subst hl0
        rw [hD0, map_zero]
        simp only [hzi, if_true, Int.cast_zero]
        exact SimplePole.zero_of_regular ⟨0, by simp⟩
      · simp only [hzi, if_neg hl0]
        rw [hD l' hl0, dDiag_sub, map_sub, Int.cast_sub]
        have := (simplePole_dDiag HP E.hs E.hirr E.ι E.hι l').sub
          (simplePole_dDiag H0P E.hs E.hirr E.ι E.hι l')
        subst hb
        exact this
    have hid' : ∑ x ∈ range (w + 1), (E.ι (dDiag X d x)) ^ 2 =
        E.ι ((mulMat w uP * HP.L * mulMat w vP - mulMat w uM * HM.L * mulMat w vM)
          0 ⟨d, hdw⟩) * ∑ x ∈ range (w + 1), E.ι (dDiag X d x) := by
      have := congrArg E.ι hid
      simp only [map_sum, map_mul, map_pow] at this
      exact this
    have hzsum : ∑ l' ∈ range (w + 1), zi l' = 0 := by
      rw [Finset.sum_range_succ']
      have h0 : zi 0 = 0 := by simp [hzi]
      have h1 : ∀ k ∈ range w, zi (k + 1) = HP.start E.s (k + 1) - H0P.start E.s (k + 1) := by
        intro k _
        simp [hzi]
      rw [h0, add_zero, Finset.sum_congr rfl h1, Finset.sum_sub_distrib,
        hoff E hb hdiff, sub_self]
    have hz : ∑ l' ∈ range (w + 1), ((zi l' : ℤ) : KK) = 0 := by
      rw [← Int.cast_sum, hzsum, Int.cast_zero]
    have hsq := sum_sq_residues (range (w + 1)) (fun x => E.ι (dDiag X d x))
      (fun l' => ((zi l' : ℤ) : KK)) _ _ hres hrpole hid' hz
    have hsq' : ∑ l' ∈ range (w + 1), (zi l') ^ 2 = 0 := by
      have : (((∑ l' ∈ range (w + 1), (zi l') ^ 2 : ℤ)) : KK) = 0 := by
        rw [Int.cast_sum]
        simpa only [Int.cast_pow] using hsq
      exact Int.cast_eq_zero.mp this
    have hl0 : zi l = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsq' l hl
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    have := hres l hl
    rw [hl0, Int.cast_zero] at this
    exact this.regular_of_zero
  have hz := unique_end_diag_zero HP H0P uP vP huP hvP d hd hvan X hXa hX0 _ hid hsing
  intro i j hij
  have := hz i
  unfold dDiag at this
  rw [dif_pos (by have := j.2; omega)] at this
  have hj : (⟨i + d, by have := j.2; omega⟩ : Fin (w + 1)) = j := Fin.ext (by simp; omega)
  rw [hj] at this
  exact this

/-- **`UniqueEndDiag` from the counts of starts off the first row**, at the colors whose start at the
local position `0` differs between the two readings of the first head. -/
theorem uniqueEndDiag_of_counts_pole_off (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    {d : ℕ} (hd : 0 < d) (hdw : d < w + 1)
    {e : D.CH ≃ D.IH}
    (he : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {eM : D.IH.map Fin.revPerm.toEmbedding ≃ D.CH.map Fin.revPerm.toEmbedding}
    (heM : ∀ c d : D.IH.map Fin.revPerm.toEmbedding,
      ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eM c : Fin (m + 1)) : ℕ) < ((eM d : Fin (m + 1)) : ℕ))
    (hweakM : ∀ c : D.IH.map Fin.revPerm.toEmbedding,
      ((c : Fin (m + 1)) : ℕ) ≤ ((eM c : Fin (m + 1)) : ℕ))
    (hrowP : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).L 0 y = 0)
    (hrowM : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heM hweakM (board_antiT D.hH D.h0H D.hlastH).1 D.hws D.cK1 D.cK2).L 0 y
        = 0)
    (hoff : ∀ E : PoleExp, (E.b : ℕ) = d →
      (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s 0 ≠
        (HeadBoard.ofWindow heM hweakM (board_antiT D.hH D.h0H D.hlastH).1 D.hws D.cK1 D.cK2).start
          E.s 0 →
      ∑ k ∈ range w, (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s (k + 1) =
        ∑ k ∈ range w, (HeadBoard.ofWindow he hweak D.hH hw0 (Strip.isCut_zero' D.LH)
          (by simpa using D.cH0)).start E.s (k + 1)) :
    UniqueEndDiag D d := by
  intro Y hY i j hij
  obtain ⟨hY0, hp, hm, hcomm, hpolar⟩ := hY
  obtain ⟨hL', h0', hlast'⟩ := board_antiT D.hH D.h0H D.hlastH
  have hc1 : IsCut D.LH 0 := Strip.isCut_zero' D.LH
  have hc2 : IsCut D.LH (0 + (w + 1)) := by simpa using D.cH0
  have hU : constantCoeff (unitU m D.LH jtSeries) = 1 := Domino.constantCoeff_unitU D.hH D.h0H
  have hU' : constantCoeff (unitU m (antiT D.LH) jtSeries) = 1 :=
    Domino.constantCoeff_unitU hL' h0'
  have hH0 : constantCoeff (jtSeries : PowerSeries LambdaField) = 1 := constantCoeff_jtSeries
  have hBp := blk_projOp_head D.LH D.hws D.cH1 D.cH2
  have hB0 := blk_projOp_head D.LH hw0 hc1 hc2
  have hBm := blk_projOp_head (antiT D.LH) D.hws D.cK1 D.cK2
  simp only [hBp, hBm, hB0] at hp hpolar
  have hz := proj_blk_first_row_zero D.hH D.h0H hw0 D.cH0
  rw [hB0] at hz
  refine diag_zero_of_counts_off (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2)
    (HeadBoard.ofWindow heM hweakM hL' D.hws D.cK1 D.cK2)
    (HeadBoard.ofWindow he hweak D.hH hw0 hc1 hc2) (unitU m D.LH jtSeries)⁻¹
    (jtSeries * unitU m D.LH jtSeries) (unitU m (antiT D.LH) jtSeries)⁻¹
    (jtSeries * unitU m (antiT D.LH) jtSeries)
    (by rw [PowerSeries.constantCoeff_inv, hU]; simp)
    (by rw [map_mul, hH0, hU]; simp)
    (by rw [PowerSeries.constantCoeff_inv, hU']; simp)
    (by rw [map_mul, hH0, hU']; simp) d hd hdw hrowP hrowM Y hY0 hp hpolar hoff hz i j hij

end SkewRestorationClock.Cell
