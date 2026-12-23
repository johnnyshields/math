/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkRunCovered.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.TwoMarkRunFullMotion
import SkewRestorationClock.Compensation.TwoMarkRunSelf
import SkewRestorationClock.Grid.PrivateReturn
import SkewRestorationClock.Cell.NoLaterRowsSource

/-!
# The covered stop on boards (`lem:private-return` + `eq:outgoing`)

Formalizes `shields-2026-skew-restoration-clock.tex`, «Transport of the last column»
(`eq:outgoing`: "where the target deviation is set to zero on the tested rows if the pair is
native or a covered stop. ... A covered receiver after a free sender must be a start, so its
positive rows are native already by `lem:private-return`.  A free opposite member then has the
native positive rows by subtraction.")

Main results:

* `covered_stop_positive_rows_plus`: if `LocalRowsAgree` holds at the start `a₁ * p` of a large
  component against a trial board `LT` whose head `a₁` has native positive rows (`headDev = 0`)
  and whose initial block equals `Ip` in rows `1, …, w` (`RowEq`), then the plus head `pB m LH
  (a₁ * p) w` agrees on rows `1, …, w` (`Cell.RowEq`) with `A + λ⁺ E₀` for any `A` satisfying
  `InitialCap Ip A`.
* `covered_stop_positive_rows_both`: when one reading's positive rows at `a₁ * p` agree with its
  reference on rows `1, …, w` (from `lem:private-return` at a covered start `a₁`), and the
  paired sum at `a₁ * p` and `0` agrees with source (`hsum_of_profiles'`) whose positive rows at
  `a₁ * p` are initial (`source_headDev_zero`), subtraction in the paired sum gives the same
  agreement on rows `1, …, w` for the opposite reading!
* `twoMark_coveredStopLast`: on boards, at an edge `l → l + 1` where `l + 1 = a₁` is a covered
  stop with no-later-input positive rows on `LH` and `antiT LH` (`NoLaterRows`), and `l` has
  both corners zero (`S.delta l = 0`), we obtain `CoveredStopLast S l` (`ModConst w ((S.V u *
  S.X l) *ᵥ lastVec w)` for all `u ∈ R₀`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Grid SkewRestorationClock.Cell SkewGluing

section PositiveRows

/-- **`Cell.RowEq` from `LocalRowsAgree` against a trial whose positive rows are initial.** -/
theorem rowEq_of_localRowsAgree {m w p a₁ : ℕ}
    {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLRA : ∀ i j : Fin (w + 1), 1 ≤ (i : ℕ) →
      Operators.blk (projOp m LH jtSeries) (a₁ * p) (a₁ * p) (w + 1) i j =
        Operators.blk (projOp m LT jtSeries) (a₁ * p) (a₁ * p) (w + 1) i j)
    (hTdev : Cell.headDev LT p w a₁ = 0)
    (hTini : Cell.RowEq (pB m LT 0 w) (pB m LH 0 w)) :
    Cell.RowEq (pB m LH (a₁ * p) w) (pB m LH 0 w) := by
  intro i hi j
  have hi1 : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero hi
  have h1 := hLRA i j hi1
  have hT := (headDev_zero_iff_rows LT p w a₁).mp hTdev i (fun e => hi (congrArg Fin.val e)) j
  have hT' : pB m LT (a₁ * p) w i j = pB m LT 0 w i j :=
    sub_eq_zero.mp (by simpa [Matrix.sub_apply] using hT)
  have h2 := hTini i hi j
  exact h1.trans (hT'.trans h2)

/-- **If `P_k` agrees with `Ip` in rows `1, …, w`, then it agrees with `A + lam * E_0` in rows
`1, …, w`** whenever `InitialCap Ip A`. -/
theorem rowEq_ref_of_rowEq_init {w : ℕ} {W : LambdaField⟦X⟧}
    {Pk Ip A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} (lam : LambdaField)
    (hPk : Cell.RowEq Pk Ip) (hA : InitialCap Ip A) :
    Cell.RowEq Pk (A + lam • E0 w W) := by
  intro i hi j
  have hi0 : i ≠ 0 := fun e => hi (by simp [e])
  have hE : (lam • E0 w W) i j = 0 := by
    simp [E0, Matrix.vecMulVec_apply, e0, Pi.single_apply, hi0]
  rw [Matrix.add_apply, hE, add_zero, hPk i hi j, hA i j hi0]

/-- **Subtraction in the paired sum gives native positive rows for the opposite reading.**
Suppose the source `PF` and mate `PH` have equal Schur function and span, `A, B` satisfy
`InitialCap` against the mate's initial blocks `Ip_H, Im_H`, and ONE reading (either plus or
minus) at head `k` (`1 ≤ k < M`) agrees with its mate initial block in rows `1, …, w`.  Then BOTH
readings at `k` agree with `A + lamP * E_0`, `B + lamM * E_0` in rows `1, …, w` (for arbitrary
`lamP, lamM`, since `E_0` is supported on row `0`). -/
theorem covered_stop_positive_rows_both {r : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
    {p w M k : ℕ} (hχ : χ.IsProperLegal) (hper : χ.period = p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hspan : Prof.span PH = Prof.span PF)
    (hmM : Prof.span PF = M * p + w) (hp : 1 ≤ p) (hM : 1 ≤ M)
    (hwid : χ.ω.width = w) (hspD : span χ.D = M) (hk1 : 1 ≤ k) (hkM : k < M)
    {A B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hAp : InitialCap (pB (Prof.span PF) (castBoard PH hspan) 0 w) A)
    (hAm : InitialCap (pB (Prof.span PF) (antiT (castBoard PH hspan)) 0 w) B)
    (hone : Cell.RowEq (pB (Prof.span PF) (castBoard PH hspan) (k * p) w)
        (pB (Prof.span PF) (castBoard PH hspan) 0 w) ∨
      Cell.RowEq (pB (Prof.span PF) (antiT (castBoard PH hspan)) (k * p) w)
        (pB (Prof.span PF) (antiT (castBoard PH hspan)) 0 w))
    (W : LambdaField⟦X⟧) (lamP lamM : LambdaField) :
    Cell.RowEq (pB (Prof.span PF) (castBoard PH hspan) (k * p) w) (A + lamP • E0 w W) ∧
      Cell.RowEq (pB (Prof.span PF) (antiT (castBoard PH hspan)) (k * p) w) (B + lamM • E0 w W) := by
  set m := Prof.span PF
  set LF := Prof.properPaddedInverse PF
  set LH := castBoard PH hspan
  have hw0 : 0 < m := by
    have : 1 ≤ M * p := Nat.mul_pos hM hp
    omega
  have hs0 := pairedSumAt_of_profiles hS hspan hw0 p w 0
  have hsk := pairedSumAt_of_profiles hS hspan hw0 p w k
  obtain ⟨e1, e2⟩ := blk_projOp_cast hspan (Prof.properPaddedInverse PH) (0 * p) (w + 1)
  obtain ⟨f1, f2⟩ := blk_projOp_cast hspan (Prof.properPaddedInverse PH) (k * p) (w + 1)
  have h0sum : pB m LH 0 w + pB m (antiT LH) 0 w = pB m LF 0 w + pB m (antiT LF) 0 w := by
    dsimp only [pB, LH, LF, castBoard]
    unfold PairedSumAt at hs0
    have hs0' : Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          0 0 (w + 1) +
        Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          0 0 (w + 1) =
      Operators.blk (projOp m (Prof.properPaddedInverse PF) jtSeries) 0 0 (w + 1) +
        Operators.blk (projOp m (antiT (Prof.properPaddedInverse PF)) jtSeries) 0 0 (w + 1) := by
      simpa only [zero_mul] using hs0
    have e1' : Operators.blk (projOp m (hspan ▸ Prof.properPaddedInverse PH) jtSeries) 0 0 (w + 1) =
        Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          0 0 (w + 1) := by
      simpa only [zero_mul] using e1
    have e2' : Operators.blk (projOp m (antiT (hspan ▸ Prof.properPaddedInverse PH)) jtSeries)
          0 0 (w + 1) =
        Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          0 0 (w + 1) := by
      simpa only [zero_mul] using e2
    rw [e1', e2', hs0']
  have hksum : pB m LH (k * p) w + pB m (antiT LH) (k * p) w =
      pB m LF (k * p) w + pB m (antiT LF) (k * p) w := by
    dsimp only [pB, LH, LF, castBoard]
    unfold PairedSumAt at hsk
    rw [f1, f2, hsk]
  have hsd := source_headDev_zero hχ hper hch hk1 (by rw [hspD]; exact hkM)
  rw [hwid] at hsd
  have hFp : Cell.RowEq (pB m LF (k * p) w) (pB m LF 0 w) := by
    have h := (headDev_zero_iff_rows LF p w k).mp hsd.1
    intro i hi j
    exact sub_eq_zero.mp (by simpa [Matrix.sub_apply] using h i (fun e => hi (congrArg Fin.val e)) j)
  have hFm : Cell.RowEq (pB m (antiT LF) (k * p) w) (pB m (antiT LF) 0 w) := by
    have h := (headDev_zero_iff_rows (antiT LF) p w k).mp hsd.2
    intro i hi j
    exact sub_eq_zero.mp (by simpa [Matrix.sub_apply] using h i (fun e => hi (congrArg Fin.val e)) j)
  have hpair_rows : ∀ i : Fin (w + 1), (i : ℕ) ≠ 0 → ∀ j,
      (pB m LH (k * p) w i j - pB m LH 0 w i j) +
        (pB m (antiT LH) (k * p) w i j - pB m (antiT LH) 0 w i j) = 0 := by
    intro i hi j
    have a := congrFun (congrFun hksum i) j
    have b := congrFun (congrFun h0sum i) j
    have c := hFp i hi j
    have d := hFm i hi j
    simp only [Matrix.add_apply] at a b
    rw [c, d] at a
    linear_combination a - b
  have hboth : Cell.RowEq (pB m LH (k * p) w) (pB m LH 0 w) ∧
      Cell.RowEq (pB m (antiT LH) (k * p) w) (pB m (antiT LH) 0 w) := by
    rcases hone with hp_row | hm_row
    · refine ⟨hp_row, fun i hi j => ?_⟩
      have h1 := hp_row i hi j
      have h2 := hpair_rows i hi j
      linear_combination h2 - h1
    · refine ⟨fun i hi j => ?_, hm_row⟩
      have h1 := hm_row i hi j
      have h2 := hpair_rows i hi j
      linear_combination h2 - h1
  exact ⟨rowEq_ref_of_rowEq_init lamP hboth.1 hAp, rowEq_ref_of_rowEq_init lamM hboth.2 hAm⟩

end PositiveRows

section CoveredStop

/-- If the deviation at zero vanishes, both split heads there have the reference action on
the nonpivot inputs. -/
theorem twoMark_zero_head_action {K : Type*} [Field K] {w M : ℕ} {W : K⟦X⟧}
    (S : HeadSplit w W M) (hX0 : S.X 0 = 0) (u : K⟦X⟧)
    (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) :
    act (S.Bp 0) u = act S.A u ∧ act (S.Bm 0) u = act S.B u := by
  simp only [S.plus 0, S.minus 0, hX0, add_zero, sub_zero, act_add,
    act_E0_smul_zero _ u hu, HeadSplit.B, and_self]

set_option maxHeartbeats 800000 in
/-- **The covered stop on boards (`CoveredStopLast`).**  At an edge `l → l + 1` where `l` has
both corners zero (`S.delta l = 0`), `l + 1 = a₁` is a covered start with `NoLaterRows` on the
mate (`LH` and `antiT LH`), `1` and `l` are cut before in both readings on `LH`, `p` is cut before
on `PF`, `NoLaterRows` holds on `PF` at `(l + 1) * p` (automatic from `chart_source_noLaterRows`!),
and at least one reading of `LH` has native positive rows at `(l + 1) * p` (from
`lem:private-return` at the covered start `a₁`), `CoveredStopLast S l` holds. -/
theorem twoMark_coveredStopLast {r : ℕ} {PF PH : Profile (r + 1)} {χ : Chart} {p w M l : ℕ}
    (hχ : χ.IsProperLegal) (hper : χ.period = p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hspan : Prof.span PH = Prof.span PF)
    (hmM : Prof.span PF = M * p + w) (hp : 1 ≤ p) (hwp : w < p)
    (hwid : χ.ω.width = w) (hspD : span χ.D = M) (hl1 : 1 ≤ l) (hl2 : l + 1 < M)
    (hcut0 : IsCut (Prof.properPaddedInverse PF) (w + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1) ∧
      IsCut (castBoard PH hspan) (w + 1) ∧ IsCut (antiT (castBoard PH hspan)) (w + 1))
    -- Cuts for EdgeCutSet3W on PF (only before-cuts at p and l*p; NoLaterRows at (l+1)*p comes from chart_source_noLaterRows!)
    (cF_1 : IsCut (Prof.properPaddedInverse PF) (1 * p))
    (cF_l : IsCut (Prof.properPaddedInverse PF) (l * p))
    (cG_1 : IsCut (antiT (Prof.properPaddedInverse PF)) (1 * p))
    (cG_l : IsCut (antiT (Prof.properPaddedInverse PF)) (l * p))
    -- Cuts and NoLaterRows for EdgeCutSet3W on LH
    (cH_1 : IsCut (castBoard PH hspan) (1 * p))
    (cH_l : IsCut (castBoard PH hspan) (l * p))
    (cK_1 : IsCut (antiT (castBoard PH hspan)) (1 * p))
    (cK_l : IsCut (antiT (castBoard PH hspan)) (l * p))
    (rH : NoLaterRows (Prof.span PF) w ((l + 1) * p) (castBoard PH hspan))
    (rK : NoLaterRows (Prof.span PF) w ((l + 1) * p) (antiT (castBoard PH hspan)))
    -- HeadSplit and driver/sender/receiver conditions
    (S : HeadSplit w (bW (Prof.span PF) (castBoard PH hspan)) M)
    (hAp : InitialCap (pB (Prof.span PF) (castBoard PH hspan) 0 w) S.A)
    (hAm : InitialCap (pB (Prof.span PF) (antiT (castBoard PH hspan)) 0 w) S.B)
    (hdriver : FullDriverAgrees (Prof.properPaddedInverse PF) (castBoard PH hspan) p S.A S.B)
    (hBpl : S.Bp l = pB (Prof.span PF) (castBoard PH hspan) (l * p) w)
    (hBml : S.Bm l = pB (Prof.span PF) (antiT (castBoard PH hspan)) (l * p) w)
    (hX0 : S.X 0 = 0)
    (hδl : S.delta l = 0)
    (hcov : Cell.RowEq (pB (Prof.span PF) (castBoard PH hspan) ((l + 1) * p) w)
        (pB (Prof.span PF) (castBoard PH hspan) 0 w) ∨
      Cell.RowEq (pB (Prof.span PF) (antiT (castBoard PH hspan)) ((l + 1) * p) w)
        (pB (Prof.span PF) (antiT (castBoard PH hspan)) 0 w)) :
    CoveredStopLast S l := by
  classical
  have hM : 1 ≤ M := by omega
  have hnlF : NoLaterRows (Prof.span PF) w ((l + 1) * p) (Prof.properPaddedInverse PF) ∧
      NoLaterRows (Prof.span PF) w ((l + 1) * p) (antiT (Prof.properPaddedInverse PF)) := by
    have h := chart_source_noLaterRows ⟨hχ, hper⟩ hch PF 0 (by rw [SkewGluing.translate_zero])
      (j := l + 1) (by rw [hspD]; exact hl2)
    rwa [hwid] at h
  have e_lp : l * p + 1 * p = (l + 1) * p := by ring
  have cF3W : Cell.EdgeCutSet3W (Prof.properPaddedInverse PF) w (1 * p) (l * p) :=
    ⟨cF_1, cF_l, fun i k h1 h2 h3 => by rw [e_lp] at h1 h2 h3; exact hnlF.1 i k h1 h2 h3⟩
  have cG3W : Cell.EdgeCutSet3W (antiT (Prof.properPaddedInverse PF)) w (1 * p) (l * p) :=
    ⟨cG_1, cG_l, fun i k h1 h2 h3 => by rw [e_lp] at h1 h2 h3; exact hnlF.2 i k h1 h2 h3⟩
  have cH3W : Cell.EdgeCutSet3W (castBoard PH hspan) w (1 * p) (l * p) :=
    ⟨cH_1, cH_l, fun i k h1 h2 h3 => by rw [e_lp] at h1 h2 h3; exact rH i k h1 h2 h3⟩
  have cK3W : Cell.EdgeCutSet3W (antiT (castBoard PH hspan)) w (1 * p) (l * p) :=
    ⟨cK_1, cK_l, fun i k h1 h2 h3 => by rw [e_lp] at h1 h2 h3; exact rK i k h1 h2 h3⟩
  obtain ⟨hcovP, hcovM⟩ := covered_stop_positive_rows_both hχ hper hch hS hspan hmM hp hM hwid
    hspD (by omega : 1 ≤ l + 1) hl2 hAp hAm hcov (bW (Prof.span PF) (castBoard PH hspan)) 0 0
  have hcovP' : Cell.RowEq (pB (Prof.span PF) (castBoard PH hspan) ((l + 1) * p) w)
      (S.A + (0 : LambdaField) • E0 w (bW (Prof.span PF) (castBoard PH hspan))) := hcovP
  have hcovM' : Cell.RowEq (pB (Prof.span PF) (antiT (castBoard PH hspan)) ((l + 1) * p) w)
      (S.B + (0 : LambdaField) • E0 w (bW (Prof.span PF) (castBoard PH hspan))) := hcovM
  intro u hu
  have hPairRow0 := twoMark_edge_rowEq_of_full_driver hχ hper hch hS hspan hmM hp hwid hspD hl1 hl2
    hcut0 cF3W cG3W cH3W cK3W hAp hAm hdriver (castBoard_weight_nonzero PH hspan)
    (S.lamP l) (S.lamM l) 0 0 (bW (Prof.span PF) (castBoard PH hspan)) u hu
  have hPairRow : Cell.RowEq
      (Cell.edgeGen (pB (Prof.span PF) (castBoard PH hspan) ((l + 1) * p) w)
          (S.Bp l) (S.Bp 0) u +
        Cell.edgeGen (pB (Prof.span PF) (antiT (castBoard PH hspan)) ((l + 1) * p) w)
          (S.Bm l) (S.Bm 0) u)
      (Cell.edgeGen (S.A + (0 : LambdaField) • E0 w (bW (Prof.span PF) (castBoard PH hspan)))
          (S.A + S.lamP l • E0 w (bW (Prof.span PF) (castBoard PH hspan))) S.A u +
        Cell.edgeGen (S.B + (0 : LambdaField) • E0 w (bW (Prof.span PF) (castBoard PH hspan)))
          (S.B + S.lamM l • E0 w (bW (Prof.span PF) (castBoard PH hspan))) S.B u) := by
    rw [hBpl, hBml]
    obtain ⟨hp0, hm0⟩ := twoMark_zero_head_action S hX0 u hu
    unfold Cell.edgeGen at hPairRow0 ⊢
    rw [hp0, hm0]
    exact hPairRow0
  exact twoMark_outgoing_covered_of_rowEq S u hu l 0
    (pB (Prof.span PF) (castBoard PH hspan) ((l + 1) * p) w)
    (pB (Prof.span PF) (antiT (castBoard PH hspan)) ((l + 1) * p) w) 0 0
    hcovP' hcovM' hPairRow (fun v _ => by rw [hX0, Matrix.zero_mulVec]) hδl (lastVec w)

end CoveredStop

end SkewRestorationClock.Compensation
