/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkRunJt.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.NoLaterRowsCell
import SkewRestorationClock.Compensation.TwoMarkRunCovered
import SkewRestorationClock.Compensation.TwoMarkRunRef
import SkewRestorationClock.Grid.FreeActionMirrorEnd

/-!
# Board-level run chain and settling `J_t` (`lem:last-column`, two-mark)

Formalizes `shields-2026-skew-restoration-clock.tex`, «Transport of the last column»
(`lem:last-column` and the paragraph right after it):

1. `twoMark_run_head_zero_of_coveredStop`: on a chart source `PF` and Schur mate `PH` with a
   two-mark neutral `HeadSplit` `S` (reference `A = projOpOf L_A jtSeries (unitU m LH jtSeries)`,
   no `SourceMateIni`!), if a run `i ≤ l < i + mr` of unreturned doubly free pairs (`lamP = lamM
   = 0`) starts at a head `i` whose deviation has `EnteringEdgeEntrance S i` (automatic at `i = 1`
   or `i = t` from `entrance_first` + `lem:free-action` + `twoMark_connection_of_freeAction`), and
   ends at a covered stop `i + mr` (`NoLaterRows` + native positive rows in at least one read),
   then `S.X i = 0`. The outgoing comparison uses source before-cuts at the driver and senders.
   It needs only the actual actions of the `J_1` driver on `R_0`, even if `J_1` has no after-cut.
2. `twoMark_run_head_zero_of_nativeStop`: the same when the stop `i + mr` is native (`S.X
   (i + mr) = 0`), with no `NoLaterRows` assumption beyond the cuts at `i + mr`.
3. `twoMark_run_zero_of_entrances`: iterates along any run `i ≤ l < i + mr` whenever every head
   `l` preceded by `S.X (l - 1) = 0` has `EnteringEdgeEntrance S l` (from `entering_edge_of_selected_layout`
   at `l > 1` or `entrance_first` at `l = i`).
4. `twoMark_largeComp_start_after`: if `J_t` is free (not covered by any large component) and a
   maximum component `[a₁ * p, (a₁ + t) * p + w]` exists, then `t < a₁` and `a₁ < M` (providing
   the stop for `J_t`).
5. `twoMark_settle_Jt`: if `S.X t` vanishes on `R_0` and the run of unreturned doubly free pairs
   beginning at `t` has a covered stop, then `S.X t = 0` and both readings have zero `headDev`
   at `t`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Grid SkewRestorationClock.Cell SkewGluing

section RunHead

private theorem run_edge_cuts {m w p l : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (c₁ : IsCut L (1 * p)) (cl : IsCut L (l * p))
    (hnl : NoLaterRows m w ((l + 1) * p) L) :
    Cell.EdgeCutSet3W L w (1 * p) (l * p) := by
  refine ⟨c₁, cl, ?_⟩
  intro a b ha₁ ha₂ hb
  rw [← Nat.add_mul l 1 p] at ha₁ ha₂ hb
  exact hnl a b ha₁ ha₂ hb

/-- Complete the run with zero at the stop, where only the positive output rows are tested. -/
private theorem run_head_zero_of_last_edges {w M i mr : ℕ} {W : LambdaField⟦X⟧}
    (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M) (hmr : 1 ≤ mr)
    (hself : ∀ l, i ≤ l → l < i + mr → ∀ u : LambdaField⟦X⟧, ∃ c : LambdaField,
      selfExpr S l u = c • E0 w W)
    (hout : ∀ l, i ≤ l → l + 1 < i + mr → ∀ u : LambdaField⟦X⟧,
      rhoRow w W ⬝ᵥ coeffVec w u = 0 →
      ModConst w ((S.X (l + 1) * S.U u + S.V u * S.X l +
        (2 : LambdaField) • (S.X (l + 1) * mulMat w u * S.X l)) *ᵥ lastVec w))
    (hlast : CoveredStopLast S (i + mr - 1)) (hreach : FirstRowReach (S.X i))
    (hent : EnteringEdgeEntrance S i) : S.X i = 0 := by
  let Xs := Function.update S.X (i + mr) 0
  have hXs (l : ℕ) (hl : l < i + mr) : Xs l = S.X l :=
    Function.update_of_ne hl.ne _ _
  have hstop : Xs (i + mr) = 0 := Function.update_self _ _ _
  have R : RunData S Xs i mr := by
    refine ⟨?_, ?_, ?_, hstop⟩
    · intro l _ hl
      rw [hXs l hl]
      exact S.corner_X l
    · intro l hli hl u
      rw [hXs l hl]
      exact real_self_exact hW S (S.X l) (S.corner_X l) (hself l hli hl) u
    · intro l hli hl u hu
      rw [hXs l hl]
      by_cases hnext : l + 1 < i + mr
      · rw [hXs (l + 1) hnext]
        exact hout l hli hnext u hu
      · have hnext' : l + 1 = i + mr := by omega
        have hl' : l = i + mr - 1 := by omega
        rw [hnext', hstop]
        simpa only [zero_mul, smul_zero, zero_add, add_zero, hl'] using hlast u hu
  have hi : i < i + mr := by omega
  by_contra hne
  have hne' : Xs i ≠ 0 := by rw [hXs i hi]; exact hne
  have hreach' : FirstRowReach (Xs i) := by rw [hXs i hi]; exact hreach
  refine lem_last_column hW S Xs i mr hmr R hne' hreach' ?_
  intro u x hu hx
  rw [hXs i hi]
  exact hent u x hu hx

set_option maxHeartbeats 800000 in
/-- **Board-level `lem:last-column` for the head `i` of a run ending at a covered stop.**
Given `EnteringEdgeEntrance S i`, the self and outgoing identities force `S.X i = 0`. -/
theorem twoMark_run_head_zero_of_coveredStop {r : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
    {p w M i mr : ℕ} (hχ : χ.IsProperLegal) (hper : χ.period = p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hspan : Prof.span PH = Prof.span PF)
    (hmM : Prof.span PF = M * p + w) (hp : 1 ≤ p) (hwp : w < p)
    (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hi : 1 ≤ i) (hmr : 1 ≤ mr) (hiM : i + mr < M)
    (hcut0 : IsCut (Prof.properPaddedInverse PF) (w + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1) ∧
      IsCut (castBoard PH hspan) (w + 1) ∧ IsCut (antiT (castBoard PH hspan)) (w + 1))
    (cF_1 : IsCut (Prof.properPaddedInverse PF) (1 * p))
    (cG_1 : IsCut (antiT (Prof.properPaddedInverse PF)) (1 * p))
    (cF_run : ∀ l, i ≤ l → l < i + mr →
      IsCut (Prof.properPaddedInverse PF) (l * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (l * p))
    (cH_1 : IsCut (castBoard PH hspan) (1 * p) ∧ IsCut (antiT (castBoard PH hspan)) (1 * p))
    (cH_run : ∀ l, i ≤ l → l < i + mr →
      IsCut (castBoard PH hspan) (l * p) ∧ IsCut (castBoard PH hspan) (l * p + (w + 1)) ∧
      IsCut (antiT (castBoard PH hspan)) (l * p) ∧
      IsCut (antiT (castBoard PH hspan)) (l * p + (w + 1)))
    (rH_stop : NoLaterRows (Prof.span PF) w ((i + mr) * p) (castBoard PH hspan))
    (rK_stop : NoLaterRows (Prof.span PF) w ((i + mr) * p) (antiT (castBoard PH hspan)))
    {L_A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {C_A I_A : Finset (Fin (w + 1))} (hLA : IsPaddedInverse (mulMat w jtSeries) L_A C_A I_A)
    (S : HeadSplit w (bW (Prof.span PF) (castBoard PH hspan)) M)
    (hSA : S.A = projOpOf L_A jtSeries (unitU (Prof.span PF) (castBoard PH hspan) jtSeries))
    (hAp : InitialCap (pB (Prof.span PF) (castBoard PH hspan) 0 w) S.A)
    (hAm : InitialCap (pB (Prof.span PF) (antiT (castBoard PH hspan)) 0 w) S.B)
    (hdriver : FullDriverAgrees (Prof.properPaddedInverse PF) (castBoard PH hspan) p S.A S.B)
    (hBprun : ∀ l, i ≤ l → l < i + mr →
      S.Bp l = pB (Prof.span PF) (castBoard PH hspan) (l * p) w ∧
      S.Bm l = pB (Prof.span PF) (antiT (castBoard PH hspan)) (l * p) w)
    (hlam : ∀ l, i ≤ l → l < i + mr → S.lamP l = 0 ∧ S.lamM l = 0)
    (hX0 : S.X 0 = 0)
    (hent : EnteringEdgeEntrance S i)
    (hcov : Cell.RowEq (pB (Prof.span PF) (castBoard PH hspan) ((i + mr) * p) w)
        (pB (Prof.span PF) (castBoard PH hspan) 0 w) ∨
      Cell.RowEq (pB (Prof.span PF) (antiT (castBoard PH hspan)) ((i + mr) * p) w)
        (pB (Prof.span PF) (antiT (castBoard PH hspan)) 0 w)) :
    S.X i = 0 := by
  classical
  let m := Prof.span PF
  let LF := Prof.properPaddedInverse PF
  let LH := castBoard PH hspan
  obtain ⟨_, _, _, hH, h0H, hlH, _, _⟩ := castBoardPair PH hspan
  have hwm : w < m := by
    change w < Prof.span PF
    have hpM : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hws (l : ℕ) (hl : l < i + mr) : l * p + (w + 1) ≤ m + 1 := by
    change l * p + (w + 1) ≤ Prof.span PF + 1
    have hlM : (l + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.add_mul, one_mul] at hlM
    omega
  have hself (l : ℕ) (hl₁ : i ≤ l) (hl₂ : l < i + mr) :
      ∀ u : LambdaField⟦X⟧, ∃ c : LambdaField, selfExpr S l u = c • E0 w (bW m LH) :=
    twoMark_selfAll_of_neutral (l := l) (s := l * p)
      hwm hH h0H hlH ⟨hcut0.2.2.1, hcut0.2.2.2⟩ (hws l hl₂) (cH_run l hl₁ hl₂)
      hLA S hSA hAp hAm (hBprun l hl₁ hl₂).1 (hBprun l hl₁ hl₂).2
      (hlam l hl₁ hl₂).1 (hlam l hl₁ hl₂).2
  have hdelta (l : ℕ) (hl₁ : i ≤ l) (hl₂ : l < i + mr) : S.delta l = 0 := by
    rw [HeadSplit.delta, (hlam l hl₁ hl₂).1, (hlam l hl₁ hl₂).2, sub_zero]
  have hout (l : ℕ) (hl₁ : i ≤ l) (hn : l + 1 < i + mr) (u : LambdaField⟦X⟧)
      (hu : rhoRow w (bW m LH) ⬝ᵥ coeffVec w u = 0) :
      ModConst w ((S.X (l + 1) * S.U u + S.V u * S.X l +
        (2 : LambdaField) • (S.X (l + 1) * mulMat w u * S.X l)) *ᵥ lastVec w) := by
    have hl₂ : l < i + mr := by omega
    have hnext : i ≤ l + 1 := by omega
    have hnM : l + 1 < M := hn.trans hiM
    have hnlF : NoLaterRows m w ((l + 1) * p) LF ∧
        NoLaterRows m w ((l + 1) * p) (antiT LF) := by
      have hnl := chart_source_noLaterRows ⟨hχ, hper⟩ hch PF 0 (by rw [SkewGluing.translate_zero])
        (j := l + 1) (by rw [hspD]; exact hnM)
      rwa [hwid] at hnl
    obtain ⟨cFl, cGl⟩ := cF_run l hl₁ hl₂
    obtain ⟨cHl, -, cKl, -⟩ := cH_run l hl₁ hl₂
    obtain ⟨-, cHn, -, cKn⟩ := cH_run (l + 1) hnext hn
    have hnlH : NoLaterRows m w ((l + 1) * p) LH := Cell.noLaterRows_of_cut cHn
    have hnlK : NoLaterRows m w ((l + 1) * p) (antiT LH) := Cell.noLaterRows_of_cut cKn
    have hPairRow : Cell.RowEq
        (Cell.edgeGen (S.Bp (l + 1)) (S.Bp l) (S.Bp 0) u +
          Cell.edgeGen (S.Bm (l + 1)) (S.Bm l) (S.Bm 0) u)
        (Cell.edgeGen (S.A + S.lamP (l + 1) • E0 w (bW m LH))
            (S.A + S.lamP l • E0 w (bW m LH)) S.A u +
          Cell.edgeGen (S.B + S.lamM (l + 1) • E0 w (bW m LH))
            (S.B + S.lamM l • E0 w (bW m LH)) S.B u) := by
      have hPairRow0 := twoMark_edge_rowEq_of_full_driver (l := l)
        hχ hper hch hS hspan hmM hp hwid hspD (hi.trans hl₁) hnM hcut0
        (run_edge_cuts cF_1 cFl hnlF.1) (run_edge_cuts cG_1 cGl hnlF.2)
        (run_edge_cuts cH_1.1 cHl hnlH) (run_edge_cuts cH_1.2 cKl hnlK)
        hAp hAm hdriver (castBoard_weight_nonzero PH hspan)
        (S.lamP l) (S.lamM l) (S.lamP (l + 1)) (S.lamM (l + 1)) (bW m LH) u hu
      rw [(hBprun l hl₁ hl₂).1, (hBprun l hl₁ hl₂).2,
        (hBprun (l + 1) hnext hn).1, (hBprun (l + 1) hnext hn).2]
      obtain ⟨hp0, hm0⟩ := twoMark_zero_head_action S hX0 u hu
      unfold Cell.edgeGen at hPairRow0 ⊢
      rw [hp0, hm0]
      exact hPairRow0
    exact twoMark_outgoing_of_rowEq S u hu l 0 (l + 1) hPairRow
      (fun v _ => by rw [hX0, Matrix.zero_mulVec]) (hdelta l hl₁ hl₂) (lastVec w)
  have hlast : CoveredStopLast S (i + mr - 1) := by
    have hli : i ≤ i + mr - 1 := by omega
    have hlr : i + mr - 1 < i + mr := by omega
    have heq : i + mr - 1 + 1 = i + mr := by omega
    obtain ⟨cFl, cGl⟩ := cF_run _ hli hlr
    obtain ⟨cHl, -, cKl, -⟩ := cH_run _ hli hlr
    obtain ⟨hBpl, hBml⟩ := hBprun _ hli hlr
    exact twoMark_coveredStopLast (l := i + mr - 1) hχ hper hch hS hspan hmM hp hwp hwid hspD
      (hi.trans hli) (by rw [heq]; exact hiM) hcut0
      cF_1 cFl cG_1 cGl cH_1.1 cHl cH_1.2 cKl
      (by rw [heq]; exact rH_stop) (by rw [heq]; exact rK_stop)
      S hAp hAm hdriver hBpl hBml hX0 (hdelta _ hli hlr) (by rw [heq]; exact hcov)
  have hreach : FirstRowReach (S.X i) := by
    have hir : i < i + mr := by omega
    have hX : S.X i = pB m LH (i * p) w - S.A := by
      have hplus := S.plus i
      rw [(hlam i le_rfl hir).1, zero_smul, add_zero, (hBprun i le_rfl hir).1] at hplus
      exact eq_sub_iff_add_eq.mpr ((add_comm (S.X i) S.A).trans hplus.symm)
    rw [hX, hSA]
    exact twoMark_firstRowReach (l := i) (p := p) hH h0H (hws i hir)
      (cH_run i le_rfl hir).1 (cH_run i le_rfl hir).2.1 hLA
  exact run_head_zero_of_last_edges (castBoard_weight_nonzero PH hspan) S hmr hself hout hlast hreach hent

set_option maxHeartbeats 800000 in
/-- **Board-level `lem:last-column` for the head `i` of a run ending at a native stop.**
When `S.X (i + mr) = 0`, the native positive rows and cuts supply the covered-stop hypotheses. -/
theorem twoMark_run_head_zero_of_nativeStop {r : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
    {p w M i mr : ℕ} (hχ : χ.IsProperLegal) (hper : χ.period = p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hspan : Prof.span PH = Prof.span PF)
    (hmM : Prof.span PF = M * p + w) (hp : 1 ≤ p) (hwp : w < p)
    (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hi : 1 ≤ i) (hmr : 1 ≤ mr) (hiM : i + mr < M)
    (hcut0 : IsCut (Prof.properPaddedInverse PF) (w + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1) ∧
      IsCut (castBoard PH hspan) (w + 1) ∧ IsCut (antiT (castBoard PH hspan)) (w + 1))
    (cF_1 : IsCut (Prof.properPaddedInverse PF) (1 * p))
    (cG_1 : IsCut (antiT (Prof.properPaddedInverse PF)) (1 * p))
    (cF_run : ∀ l, i ≤ l → l < i + mr →
      IsCut (Prof.properPaddedInverse PF) (l * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (l * p))
    (cH_1 : IsCut (castBoard PH hspan) (1 * p) ∧ IsCut (antiT (castBoard PH hspan)) (1 * p))
    (cH_run : ∀ l, i ≤ l → l ≤ i + mr →
      IsCut (castBoard PH hspan) (l * p) ∧ IsCut (castBoard PH hspan) (l * p + (w + 1)) ∧
      IsCut (antiT (castBoard PH hspan)) (l * p) ∧
      IsCut (antiT (castBoard PH hspan)) (l * p + (w + 1)))
    {L_A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {C_A I_A : Finset (Fin (w + 1))} (hLA : IsPaddedInverse (mulMat w jtSeries) L_A C_A I_A)
    (S : HeadSplit w (bW (Prof.span PF) (castBoard PH hspan)) M)
    (hSA : S.A = projOpOf L_A jtSeries (unitU (Prof.span PF) (castBoard PH hspan) jtSeries))
    (hAp : InitialCap (pB (Prof.span PF) (castBoard PH hspan) 0 w) S.A)
    (hAm : InitialCap (pB (Prof.span PF) (antiT (castBoard PH hspan)) 0 w) S.B)
    (hdriver : FullDriverAgrees (Prof.properPaddedInverse PF) (castBoard PH hspan) p S.A S.B)
    (hBprun : ∀ l, i ≤ l → l ≤ i + mr →
      S.Bp l = pB (Prof.span PF) (castBoard PH hspan) (l * p) w ∧
      S.Bm l = pB (Prof.span PF) (antiT (castBoard PH hspan)) (l * p) w)
    (hlam : ∀ l, i ≤ l → l < i + mr → S.lamP l = 0 ∧ S.lamM l = 0)
    (hX0 : S.X 0 = 0)
    (hent : EnteringEdgeEntrance S i)
    (hstop : S.X (i + mr) = 0) :
    S.X i = 0 := by
  have hstop_cov : Cell.RowEq (pB (Prof.span PF) (castBoard PH hspan) ((i + mr) * p) w)
      (pB (Prof.span PF) (castBoard PH hspan) 0 w) ∨
    Cell.RowEq (pB (Prof.span PF) (antiT (castBoard PH hspan)) ((i + mr) * p) w)
      (pB (Prof.span PF) (antiT (castBoard PH hspan)) 0 w) := by
    left
    have hp_stop := S.plus (i + mr)
    rw [hstop, add_zero, (hBprun (i + mr) (by omega) le_rfl).1] at hp_stop
    intro a ha b
    have ha0 : a ≠ 0 := fun e => ha (by simp [e])
    have hE : (S.lamP (i + mr) • E0 w (bW (Prof.span PF) (castBoard PH hspan))) a b = 0 := by
      simp [E0, Matrix.vecMulVec_apply, e0, ha0]
    rw [hp_stop, Matrix.add_apply, hE, add_zero, hAp a b ha0]
  have cStop := cH_run (i + mr) (by omega) le_rfl
  have rH : NoLaterRows (Prof.span PF) w ((i + mr) * p) (castBoard PH hspan) :=
    Cell.noLaterRows_of_cut cStop.2.1
  have rK : NoLaterRows (Prof.span PF) w ((i + mr) * p) (antiT (castBoard PH hspan)) :=
    Cell.noLaterRows_of_cut cStop.2.2.2
  exact twoMark_run_head_zero_of_coveredStop (i := i) (mr := mr)
    hχ hper hch hS hspan hmM hp hwp hwid hspD hi hmr hiM
    hcut0 cF_1 cG_1 cF_run cH_1 (fun l hl1 hl2 => cH_run l hl1 hl2.le) rH rK hLA S hSA hAp hAm
    hdriver (fun l hl1 hl2 => hBprun l hl1 hl2.le) hlam hX0 hent hstop_cov

set_option maxHeartbeats 800000 in
/-- **Propagate zero along an entire run `i ≤ l < i + mr`** given an entering-edge assumption
whenever the predecessor vanishes (`S.X (l - 1) = 0 → EnteringEdgeEntrance S l`), plus the
initial entrance `EnteringEdgeEntrance S i`. -/
theorem twoMark_run_zero_of_entrances {r : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
    {p w M i mr : ℕ} (hχ : χ.IsProperLegal) (hper : χ.period = p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hspan : Prof.span PH = Prof.span PF)
    (hmM : Prof.span PF = M * p + w) (hp : 1 ≤ p) (hwp : w < p)
    (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hi : 1 ≤ i) (hmr : 1 ≤ mr) (hiM : i + mr < M)
    (hcut0 : IsCut (Prof.properPaddedInverse PF) (w + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1) ∧
      IsCut (castBoard PH hspan) (w + 1) ∧ IsCut (antiT (castBoard PH hspan)) (w + 1))
    (cF_1 : IsCut (Prof.properPaddedInverse PF) (1 * p))
    (cG_1 : IsCut (antiT (Prof.properPaddedInverse PF)) (1 * p))
    (cF_run : ∀ l, i ≤ l → l < i + mr →
      IsCut (Prof.properPaddedInverse PF) (l * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (l * p))
    (cH_1 : IsCut (castBoard PH hspan) (1 * p) ∧ IsCut (antiT (castBoard PH hspan)) (1 * p))
    (cH_run : ∀ l, i ≤ l → l < i + mr →
      IsCut (castBoard PH hspan) (l * p) ∧ IsCut (castBoard PH hspan) (l * p + (w + 1)) ∧
      IsCut (antiT (castBoard PH hspan)) (l * p) ∧
      IsCut (antiT (castBoard PH hspan)) (l * p + (w + 1)))
    (rH_stop : NoLaterRows (Prof.span PF) w ((i + mr) * p) (castBoard PH hspan))
    (rK_stop : NoLaterRows (Prof.span PF) w ((i + mr) * p) (antiT (castBoard PH hspan)))
    {L_A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {C_A I_A : Finset (Fin (w + 1))} (hLA : IsPaddedInverse (mulMat w jtSeries) L_A C_A I_A)
    (S : HeadSplit w (bW (Prof.span PF) (castBoard PH hspan)) M)
    (hSA : S.A = projOpOf L_A jtSeries (unitU (Prof.span PF) (castBoard PH hspan) jtSeries))
    (hAp : InitialCap (pB (Prof.span PF) (castBoard PH hspan) 0 w) S.A)
    (hAm : InitialCap (pB (Prof.span PF) (antiT (castBoard PH hspan)) 0 w) S.B)
    (hdriver : FullDriverAgrees (Prof.properPaddedInverse PF) (castBoard PH hspan) p S.A S.B)
    (hBprun : ∀ l, i ≤ l → l < i + mr →
      S.Bp l = pB (Prof.span PF) (castBoard PH hspan) (l * p) w ∧
      S.Bm l = pB (Prof.span PF) (antiT (castBoard PH hspan)) (l * p) w)
    (hlam : ∀ l, i ≤ l → l < i + mr → S.lamP l = 0 ∧ S.lamM l = 0)
    (hX0 : S.X 0 = 0)
    (henti : EnteringEdgeEntrance S i)
    (hent_step : ∀ l, i < l → l < i + mr → S.X (l - 1) = 0 → EnteringEdgeEntrance S l)
    (hcov : Cell.RowEq (pB (Prof.span PF) (castBoard PH hspan) ((i + mr) * p) w)
        (pB (Prof.span PF) (castBoard PH hspan) 0 w) ∨
      Cell.RowEq (pB (Prof.span PF) (antiT (castBoard PH hspan)) ((i + mr) * p) w)
        (pB (Prof.span PF) (antiT (castBoard PH hspan)) 0 w)) :
    ∀ l, i ≤ l → l < i + mr → S.X l = 0 := by
  have key : ∀ n, ∀ l, l = i + n → l < i + mr → S.X l = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hl hlt
      have hent_l : EnteringEdgeEntrance S l := by
        by_cases hn : n = 0
        · subst hn; rw [show l = i by omega]; exact henti
        · have hprev : S.X (l - 1) = 0 := ih (n - 1) (by omega) (l - 1) (by omega) (by omega)
          exact hent_step l (by omega) hlt hprev
      have hi' : 1 ≤ l := by omega
      have hmr' : 1 ≤ i + mr - l := by omega
      have hiM' : l + (i + mr - l) < M := by omega
      have heq : l + (i + mr - l) = i + mr := by omega
      exact twoMark_run_head_zero_of_coveredStop (i := l) (mr := i + mr - l)
        hχ hper hch hS hspan hmM hp hwp hwid hspD
        hi' hmr' hiM' hcut0 cF_1 cG_1
        (fun l' h1 h2 => cF_run l' (by omega) (by omega))
        cH_1 (fun l' h1 h2 => cH_run l' (by omega) (by omega))
        (by rw [heq]; exact rH_stop) (by rw [heq]; exact rK_stop) hLA S hSA hAp hAm hdriver
        (fun l' h1 h2 => hBprun l' (by omega) (by omega))
        (fun l' h1 h2 => hlam l' (by omega) (by omega))
        hX0 hent_l (by rw [heq]; exact hcov)
  intro l hl1 hl2
  exact key (l - i) l (by omega) hl2

end RunHead

section SettleJt

/-- A maximum large component starts strictly after a free `J_t`, giving a stop for
`lem:last-column`. -/
theorem twoMark_largeComp_start_after {n p w M a₁ t : ℕ} (P : Profile n) (hp : 0 < p)
    (hsp : Prof.span P = M * p + w)
    (hmax : LargeComp P p w a₁ t)
    (hfree : ∀ a₀ l, LargeComp P p w a₀ l → ¬ (a₀ ≤ t ∧ t ≤ a₀ + l)) :
    t < a₁ ∧ a₁ < M := by
  have ht := hfree a₁ t hmax
  have ha1 : ¬ (a₁ ≤ t) := fun h => ht ⟨h, by omega⟩
  have hlt := largeComp_end_lt hp hsp hmax
  omega

private theorem headDev_castBoard_eq {r : ℕ} (PH : Profile (r + 1)) {m' : ℕ}
    (h : Prof.span PH = m') (p w j : ℕ) :
    Cell.headDev (castBoard PH h) p w j = Cell.headDev (Prof.properPaddedInverse PH) p w j := by
  unfold castBoard; subst h; rfl

private theorem headDev_antiT_castBoard_eq {r : ℕ} (PH : Profile (r + 1)) {m' : ℕ}
    (h : Prof.span PH = m') (p w j : ℕ) :
    Cell.headDev (antiT (castBoard PH h)) p w j =
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j := by
  unfold castBoard; subst h; rfl

set_option maxHeartbeats 1500000 in
/-- **Settling `J_t` (`lem:last-column`)** on the two-mark `HeadSplit`: when the run starting at `t`
ends at a covered stop and `X_t` vanishes on `R_0`, the deviation vanishes and the head is native in
both readings. -/
theorem twoMark_settle_Jt {r : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
    {p w M t mr : ℕ} (hχ : χ.IsProperLegal) (hper : χ.period = p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hspan : Prof.span PH = Prof.span PF)
    (hmM : Prof.span PF = M * p + w) (hp : 1 ≤ p) (hwp : w < p)
    (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (ht : 1 ≤ t) (hmr : 1 ≤ mr) (htM : t + mr < M)
    (hcut0 : IsCut (Prof.properPaddedInverse PF) (w + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1) ∧
      IsCut (castBoard PH hspan) (w + 1) ∧ IsCut (antiT (castBoard PH hspan)) (w + 1))
    (cF_1 : IsCut (Prof.properPaddedInverse PF) (1 * p))
    (cG_1 : IsCut (antiT (Prof.properPaddedInverse PF)) (1 * p))
    (cF_run : ∀ l, t ≤ l → l < t + mr →
      IsCut (Prof.properPaddedInverse PF) (l * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (l * p))
    (cH_1 : IsCut (castBoard PH hspan) (1 * p) ∧ IsCut (antiT (castBoard PH hspan)) (1 * p))
    (cH_run : ∀ l, t ≤ l → l < t + mr →
      IsCut (castBoard PH hspan) (l * p) ∧ IsCut (castBoard PH hspan) (l * p + (w + 1)) ∧
      IsCut (antiT (castBoard PH hspan)) (l * p) ∧
      IsCut (antiT (castBoard PH hspan)) (l * p + (w + 1)))
    (rH_stop : NoLaterRows (Prof.span PF) w ((t + mr) * p) (castBoard PH hspan))
    (rK_stop : NoLaterRows (Prof.span PF) w ((t + mr) * p) (antiT (castBoard PH hspan)))
    {L_A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {C_A I_A : Finset (Fin (w + 1))} (hLA : IsPaddedInverse (mulMat w jtSeries) L_A C_A I_A)
    (S : HeadSplit w (bW (Prof.span PF) (castBoard PH hspan)) M)
    (hSA : S.A = projOpOf L_A jtSeries (unitU (Prof.span PF) (castBoard PH hspan) jtSeries))
    (hAp : InitialCap (pB (Prof.span PF) (castBoard PH hspan) 0 w) S.A)
    (hAm : InitialCap (pB (Prof.span PF) (antiT (castBoard PH hspan)) 0 w) S.B)
    (hdriver : FullDriverAgrees (Prof.properPaddedInverse PF) (castBoard PH hspan) p S.A S.B)
    (hBprun : ∀ l, t ≤ l → l < t + mr →
      S.Bp l = pB (Prof.span PF) (castBoard PH hspan) (l * p) w ∧
      S.Bm l = pB (Prof.span PF) (antiT (castBoard PH hspan)) (l * p) w)
    (hlam : ∀ l, t ≤ l → l < t + mr → S.lamP l = 0 ∧ S.lamM l = 0)
    (hX0 : S.X 0 = 0)
    (hXt : ∀ v : Fin (w + 1) → LambdaField,
      rhoRow w (bW (Prof.span PF) (castBoard PH hspan)) ⬝ᵥ v = 0 → S.X t *ᵥ v = 0)
    (hcov : Cell.RowEq (pB (Prof.span PF) (castBoard PH hspan) ((t + mr) * p) w)
        (pB (Prof.span PF) (castBoard PH hspan) 0 w) ∨
      Cell.RowEq (pB (Prof.span PF) (antiT (castBoard PH hspan)) ((t + mr) * p) w)
        (pB (Prof.span PF) (antiT (castBoard PH hspan)) 0 w)) :
    S.X t = 0 ∧
      Cell.headDev (Prof.properPaddedInverse PH) p w t = 0 ∧
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w t = 0 := by
  have hent : EnteringEdgeEntrance S t := entrance_first (castBoard_weight_nonzero PH hspan) S t hXt
  have hXt0 : S.X t = 0 := twoMark_run_head_zero_of_coveredStop (i := t) (mr := mr)
    hχ hper hch hS hspan hmM hp hwp hwid
    hspD ht hmr htM hcut0 cF_1 cG_1 cF_run cH_1 cH_run rH_stop rK_stop hLA S hSA hAp hAm
    hdriver hBprun hlam hX0 hent hcov
  have hdevP : Cell.headDev (Prof.properPaddedInverse PH) p w t = 0 := by
    have hp_t := S.plus t
    rw [hXt0, (hlam t le_rfl (by omega)).1, zero_smul, add_zero, add_zero,
      (hBprun t le_rfl (by omega)).1] at hp_t
    obtain ⟨rP, hrP⟩ := firstRow_diff_of_initialCap hAp
    have hr' : pB (Prof.span PF) (castBoard PH hspan) (t * p) w -
        pB (Prof.span PF) (castBoard PH hspan) 0 w = Matrix.vecMulVec (e0 w) rP := by
      rw [hp_t]; exact hrP
    have h1 := headDev_of_firstRow (castBoard PH hspan) p w t rP hr'
    rwa [headDev_castBoard_eq PH hspan p w t] at h1
  have hdevM : Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w t = 0 := by
    have hm_t := S.minus t
    rw [hXt0, (hlam t le_rfl (by omega)).2, zero_smul, add_zero, sub_zero,
      (hBprun t le_rfl (by omega)).2] at hm_t
    obtain ⟨rM, hrM⟩ := firstRow_diff_of_initialCap hAm
    have hr' : pB (Prof.span PF) (antiT (castBoard PH hspan)) (t * p) w -
        pB (Prof.span PF) (antiT (castBoard PH hspan)) 0 w = Matrix.vecMulVec (e0 w) rM := by
      rw [hm_t]; exact hrM
    have h1 := headDev_of_firstRow (antiT (castBoard PH hspan)) p w t rM hr'
    rwa [headDev_antiT_castBoard_eq PH hspan p w t] at h1
  exact ⟨hXt0, hdevP, hdevM⟩

end SettleJt

end SkewRestorationClock.Compensation
