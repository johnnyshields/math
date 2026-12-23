/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairChartStop.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairChartFinal
import SkewRestorationClock.Compensation.Comp2PairInd

/-!
# The stops of a run from `NativePairResidueInd`

`stopFormsB_of_nprInd`: at a head `k` of a mate of a chart source (the board `castBoard PH`) with the cuts
and a nonzero corner, `NativePairResidueInd` gives `StopFormsB`: the plus block at `k` and the minus block at
`M - k` are first-row-only against the initial blocks.  These are the stop fields of `RunStructural` for a
nonzero-corner stop.  The induction hypothesis `∀ m < F.card, ThmPitchAt m` is a hypothesis of the lemma, as in
`freeHeadDevFree_of_cases_ind`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewGluing
  SkewRestorationClock.Words SkewRestorationClock.Probes SkewRestorationClock.Windows
  SkewRestorationClock.Grid SkewRestorationClock.Cell

theorem stopFormsB_of_nprInd (hN : NativePairResidueInd) {n : ℕ}
    (ih : ∀ m < n, Ribbon.ThmPitchAt m) {F : Diagram} {χ : Chart} {p : ℕ}
    (hχp : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hn : F.card = n) (hD : ¬ IsRibbon χ.D)
    {H : Diagram} (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) {r : ℕ}
    (PH : Profile (r + 1)) {v : ℤ × ℤ} (hHv : H = translate v PH.cells)
    {M' : ℕ} (hspM : Prof.span PH = (M' + 1) * p + χ.ω.width) (hwp : χ.ω.width < p)
    (hM' : span χ.D = M' + 1) (k : ℕ) (hk1 : 1 ≤ k) (hkM : k < M' + 1)
    (cuts : IsCut (Prof.properPaddedInverse PH) (k * p) ∧
      IsCut (Prof.properPaddedInverse PH) (k * p + (χ.ω.width + 1)))
    (hcor : blk (Prof.properPaddedInverse PH) (k * p) (k * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) ≠ 0)
    {PF : Profile (r + 1)} (hsp : Prof.span PH = Prof.span PF) :
    StopFormsB (Prof.span PF) (M' + 1) p χ.ω.width (castBoard PH hsp) k := by
  obtain ⟨t1, t2⟩ := antiT_cuts_of_free_cuts PH hspM (show k ≤ M' + 1 by omega) cuts.1 cuts.2
  have hw1 : k * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by
    have := Nat.mul_le_mul_right p (show k + 1 ≤ M' + 1 by omega)
    rw [Nat.add_mul] at this
    omega
  have hcorP : blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (k * p) (k * p)
      (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 := by
    rw [corner_projOp_blk (properBoardPair PH).hL (properBoardPair PH).h0 hw1 cuts.1 cuts.2]
    exact hcor
  obtain ⟨h1, h2⟩ := hN n ih F χ p hχp hF hn hD H hH hS PH v hHv hM' k hk1 hkM
    ⟨cuts.1, cuts.2, t1, t2⟩ (Or.inl hcorP)
  obtain ⟨r1, hr1⟩ := firstRow_of_headDev _ p _ k h1
  obtain ⟨r2, hr2⟩ := firstRow_of_headDev _ p _ _ h2
  refine ⟨⟨r1, ?_⟩, ⟨r2, ?_⟩⟩
  · obtain ⟨e1, -⟩ := blk_projOp_cast hsp (Prof.properPaddedInverse PH) (k * p) (χ.ω.width + 1)
    obtain ⟨e0', -⟩ := blk_projOp_cast hsp (Prof.properPaddedInverse PH) 0 (χ.ω.width + 1)
    have a1 : pB (Prof.span PF) (castBoard PH hsp) (k * p) χ.ω.width =
        blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (k * p) (k * p)
          (χ.ω.width + 1) := e1
    have a0 : pB (Prof.span PF) (castBoard PH hsp) 0 χ.ω.width =
        blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) 0 0
          (χ.ω.width + 1) := e0'
    rw [a1, a0]; exact hr1
  · obtain ⟨-, e1⟩ := blk_projOp_cast hsp (Prof.properPaddedInverse PH) ((M' + 1 - k) * p)
      (χ.ω.width + 1)
    obtain ⟨-, e0'⟩ := blk_projOp_cast hsp (Prof.properPaddedInverse PH) 0 (χ.ω.width + 1)
    have a1 : pB (Prof.span PF) (antiT (castBoard PH hsp)) ((M' + 1 - k) * p) χ.ω.width =
        blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - k) * p) ((M' + 1 - k) * p) (χ.ω.width + 1) := e1
    have a0 : pB (Prof.span PF) (antiT (castBoard PH hsp)) 0 χ.ω.width =
        blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries) 0 0
          (χ.ω.width + 1) := e0'
    rw [a1, a0]; exact hr2

end SkewRestorationClock.Compensation
