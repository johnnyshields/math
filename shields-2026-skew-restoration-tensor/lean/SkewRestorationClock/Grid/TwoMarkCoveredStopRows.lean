/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkCoveredStopRows.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.PrivateBandsFormulas
import SkewRestorationClock.Grid.TrialBoardDev
import SkewRestorationClock.Grid.TwoMarkRunGeometry
import SkewRestorationClock.Compensation.TwoMarkRunCovered
import SkewRestorationClock.Cell.NoLaterRowsCell

/-! At a covered start, whole-interval projection comparison transfers the trial's positive-row
bound. It needs only the constant left multiplier in the first head, not the full gridded ratio. -/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Cell
  SkewRestorationClock.Probes SkewRestorationClock.Strip SkewRestorationClock.Compensation
  SkewRestorationClock.Words PowerSeries Matrix

/-- Rows after the first row of the head at `a` see no input after its head window if the trial
has this property, the mate has the after-cut of the whole interval, and the interval projection
satisfies the `lem:private-return` formula with a ratio congruent to one through `w`. -/
theorem noLaterRows_of_covered_start_projection {m a s w : ℕ}
    {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {R : LambdaField⟦X⟧} (hws : w ≤ s) (hwin : a + (s + 1) ≤ m + 1)
    (hafter : IsCut LH (a + (s + 1))) (hR : AgreeBelow (w + 1) R 1)
    (hproj : blk (projOp m LH jtSeries) a a (s + 1) =
      mulMat s R⁻¹ * blk (projOp m LT jtSeries) a a (s + 1) * mulMat s R)
    (ht : NoLaterRows m w a LT) : NoLaterRows m w a LH := by
  obtain ⟨hR0, hRd⟩ := inv_agree_one hR (by omega)
  intro i l hi hiw hl
  have him : i < m + 1 := by omega
  by_cases hlm : l < m + 1
  · by_cases hwhole : l < a + (s + 1)
    · let ii : Fin (s + 1) := ⟨i - a, by omega⟩
      let jj : Fin (s + 1) := ⟨l - a, by omega⟩
      have hii : 1 ≤ (ii : ℕ) := by dsimp [ii]; omega
      have hiiw : (ii : ℕ) ≤ w := by dsimp [ii]; omega
      have hjj : w < (jj : ℕ) := by dsimp [jj]; omega
      have he : Operators.ext (projOp m LH jtSeries) i l =
          blk (projOp m LH jtSeries) a a (s + 1) ii jj := by
        change _ = Operators.ext (projOp m LH jtSeries) (a + (i - a)) (a + (l - a))
        rw [show a + (i - a) = i by omega, show a + (l - a) = l by omega]
      rw [he, hproj, Matrix.mul_assoc, Matrix.mul_apply]
      rw [Finset.sum_eq_single ii]
      · have hdiag : mulMat s R⁻¹ ii ii = 1 := by
          rw [mulMat_apply, if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hR0]
        rw [hdiag, one_mul, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hq : (jj : ℕ) ≤ q
        · have hentry : blk (projOp m LT jtSeries) a a (s + 1) ii q = 0 :=
            ht (a + ii) (a + q) (by omega) (by omega) (by omega)
          rw [hentry, zero_mul]
        · rw [mulMat_apply, if_neg hq, mul_zero]
      · intro q _ hqi
        have hzero : mulMat s R⁻¹ ii q = 0 := by
          rw [mulMat_apply]
          split_ifs with hq
          · apply hRd
            · have : (q : ℕ) ≠ ii := fun e => hqi (Fin.ext e)
              omega
            · omega
          · rfl
        rw [hzero, zero_mul]
      · simp
    · rw [Operators.ext_fin _ ⟨i, him⟩ ⟨l, hlm⟩]
      exact Ribbon.cutAt_projOp_of_isCut LH jtSeries hafter ⟨i, him⟩ ⟨l, hlm⟩
        (by change i < a + (s + 1); omega) (by change a + (s + 1) ≤ l; omega)
  · exact Operators.ext_of_ge_right _ (by omega) i

/-- The first covered head after a doubly free greatest span is a component start in a covered
reading. All intervening pairs are still doubly free, but may include earlier native stops. -/
theorem exists_first_covered_stop_at_greatest {r p w M t a : ℕ} {PH : Profile (r + 1)}
    (hp : 0 < p) (hsp : Prof.span PH = M * p + w) (hL : LargeComp PH p w a t)
    (ht : IsDoublyFree PH p w t) :
    ∃ k, t < k ∧ k < M ∧ (∀ j, t ≤ j → j < k → IsDoublyFree PH p w j) ∧
      ((∃ l, LargeComp PH p w k l) ∨ ∃ l, LargeComp PH.rotate p w k l) := by
  classical
  obtain ⟨k, htK, hkM, hbad, hrun⟩ :=
    exists_first_stop_at_greatest hp hsp hL (Q := IsDoublyFree PH p w) (fun _ h => h) ht
  have hpred := hrun (k - 1) (by omega) (by omega)
  refine ⟨k, htK, hkM, hrun, ?_⟩
  by_cases hP : IsFreeForward PH p w k
  · right
    have hR : ¬ IsFreeForward PH.rotate p w k := fun h => hbad ⟨hP, h⟩
    obtain ⟨b, l, hc, hb, hbl⟩ : ∃ b l, LargeComp PH.rotate p w b l ∧ b ≤ k ∧ k ≤ b + l :=
      Classical.not_not.mp hR
    have he := largeComp_start_of_free_pred (by omega) hpred.2 hc hb hbl
    exact ⟨l, he ▸ hc⟩
  · left
    obtain ⟨b, l, hc, hb, hbl⟩ : ∃ b l, LargeComp PH p w b l ∧ b ≤ k ∧ k ≤ b + l :=
      Classical.not_not.mp hP
    have he := largeComp_start_of_free_pred (by omega) hpred.1 hc hb hbl
    exact ⟨l, he ▸ hc⟩

/-- Positive-row bounds and zero row-deleted deviations of the *selected* trial. Both use
the legal mark of that trial, and neither selects a new layout. -/
theorem trial_stop_positive_rows {p M r m j : ℕ} {ω : MarkedInner}
    (hω : ω.IsLegal) (hper : ω.period = p) (hp : 2 ≤ p) (hM : 2 ≤ M)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (hlay : TrialLayout r M a D)
    (hspan : Prof.span (trialProf ω r M a D) = m) (hj1 : 1 ≤ j) (hjM : j < M) :
    let LT := castBoard (trialProf ω r M a D) hspan
    NoLaterRows m ω.width (j * p) LT ∧ NoLaterRows m ω.width (j * p) (antiT LT) ∧
    Cell.headDev LT p ω.width j = 0 ∧ Cell.headDev (antiT LT) p ω.width j = 0 := by
  subst m
  have hA := trialOuter_connected hlay
  have hAs := trialOuter_span hlay
  have hR := rowOuter_connected (M + 1) (Nat.succ_pos M)
  have hRs := span_rowOuter (M + 1) (Nat.succ_pos M)
  have hRr : ∀ i, 1 ≤ i → i ≤ M + 1 → wordY (rowOuter (M + 1) (Nat.succ_pos M)) i = 0 :=
    fun i hi _ => wordY_rowOuter _ _ i hi
  obtain ⟨_, _, _, h0, h0', hs, hs', _⟩ :=
    lem_strip hω hper hp hA hR hAs hRs (Nat.lt_succ_self M) hRr
  obtain ⟨hrows, hrows'⟩ :=
    composite_noLaterRows hω hper hp hA hR hAs hRs (Nat.le_succ M) hRr h0 h0' hs hs' hjM
  obtain ⟨hdev, hdev'⟩ := trial_dev_zero hω hper hp hlay hM hj1 hjM
  exact ⟨hrows, hrows', hdev, hdev'⟩

/-- In one covered reading, the return formulas for the chosen trial give both pieces of covered
stop data. The opposite reading can use this result or the free-square after-cut. -/
theorem covered_stop_rows_of_private_return {m p w a l : ℕ}
    {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {UH' UT' R R' : LambdaField⟦X⟧} {large : ℕ → ℕ → Prop}
    (hret : PrivateReturn jtSeries (unitU m LH jtSeries) (unitU m LT jtSeries) UH' UT'
      R R' LH LT p w large)
    (hl : large a l) (hwin : a * p + (l * p + w + 1) ≤ m + 1)
    (hc : IsCut LH (a * p + (l * p + w + 1))) (hR : AgreeBelow (w + 1) R 1)
    (hTrows : NoLaterRows m w (a * p) LT) (hTdev : Cell.headDev LT p w a = 0)
    (hTinit : RowEq (pB m LT 0 w) (pB m LH 0 w)) :
    NoLaterRows m w (a * p) LH ∧ RowEq (pB m LH (a * p) w) (pB m LH 0 w) := by
  refine ⟨noLaterRows_of_covered_start_projection (by omega) hwin hc hR
    (hret.projection a l hl hwin) hTrows, ?_⟩
  exact rowEq_of_localRowsAgree (fun i j hi => (hret.firstRows a l hl i j hi).1) hTdev hTinit

end SkewRestorationClock.Grid
