/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairChartRun.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairRunGen
import SkewRestorationClock.Compensation.Comp2PairBothZero
import SkewRestorationClock.Compensation.Comp2PairWAgree
import SkewRestorationClock.Compensation.Comp2PairProfile
import SkewRestorationClock.Grid.FreeActionSourceDev
import SkewRestorationClock.Grid.FreeActionPairedAuto
import SkewRestorationClock.Domino.ThinBranchA
import SkewRestorationClock.Grid.EndCutsLt

/-!
# `DoublyFreeBothZeroDev` from the run theorem, on a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The entering edge» and «Transport of the last
column».

Everything the run theorem `run_native_on_boards_gen` needs of a chart source and a Schur mate with the
windows of the inner is derived: the padded inverses, `chi`, the end cuts, the source inclusions
(`chart_hsrcIncl`), the equal initial blocks and Gram matrices, the source heads first-row-only
(`source_headDev_zero`), and the paired sums (`pairedSumAt_of_profiles`).  What is not derived is collected
in `RunStructuralInputs`:

* a run of doubly free zero-corner heads through `j` (or through `M - j`: the mirror image has the same
  deviation up to the adjoint) that starts at a head `i ≥ 1` and ends before the head `M`, with the stops
  (first-row forms of a native head: a nonzero-corner head by `stop_forms_of_npr`, a covered head) at the
  neighbors, and the cuts of both boards at the run and at its neighbors (the cuts of the source at the run
  heads are not implied by the cuts of the mate);
* `hXd`: the plus block at the head `1` acts on `R_0` as the reference block (`lem:free-action`);
* `hreach`: the row test for the deviations of the run (a theorem when the reference corner is zero,
  `hreach_of_corner_zero`).

A run through `j` that fills every internal head is not covered (it needs the edge identity at the terminal
head).  No run with a nonzero deviation is known.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewGluing
  SkewRestorationClock.Words SkewRestorationClock.Probes SkewRestorationClock.Windows
  SkewRestorationClock.Grid SkewRestorationClock.Cell

/-- The four cuts of a board at the head `l` and at its mirror head `M - l`. -/
def Cuts2 (m M p w : ℕ) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (l : ℕ) : Prop :=
  IsCut L (l * p) ∧ IsCut L (l * p + (w + 1)) ∧ IsCut L ((M - l) * p) ∧
    IsCut L ((M - l) * p + (w + 1))

/-- Both boards have the cuts at the head `l` and at its mirror. -/
def JCuts (m M p w : ℕ) (LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (l : ℕ) : Prop :=
  Cuts2 m M p w LF l ∧ Cuts2 m M p w LH l

/-- The first-row forms of the plus block at `k` and of the minus block at `M - k` against the initial
blocks (a native head). -/
def StopFormsB (m M p w : ℕ) (LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (k : ℕ) : Prop :=
  (∃ r : Fin (w + 1) → LambdaField,
    pB m LH (k * p) w - pB m LH 0 w = Matrix.vecMulVec (e0 w) r) ∧
  (∃ r : Fin (w + 1) → LambdaField,
    pB m (antiT LH) ((M - k) * p) w - pB m (antiT LH) 0 w = Matrix.vecMulVec (e0 w) r)

/-- The inputs of the run theorem that are not derived from the chart source (see the module
docstring). -/
structure RunStructural (m M p w : ℕ)
    (LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (i mr s₀ : ℕ) : Prop where
  hs : 1 ≤ s₀ ∧ s₀ < M ∧ JCuts m M p w LF LH s₀
  hCD : StopFormsB m M p w LH s₀
  hJrun : ∀ l, 1 ≤ l → i - 1 ≤ l → l ≤ i + mr → JCuts m M p w LF LH l
  hJ1 : JCuts m M p w LF LH 1
  hcorner : ∀ l, i ≤ l → l < i + mr →
    blk LH (l * p) (l * p) (w + 1) 0 (Fin.last w) = 0 ∧
    blk LH ((M - l) * p) ((M - l) * p) (w + 1) 0 (Fin.last w) = 0
  hstop : ∀ j, ((2 ≤ i ∧ j = i - 1) ∨ j = i + mr) →
    StopFormsB m M p w LH j ∨ StopFormsB m M p w LH (M - j)
  hXd : ∀ v : Fin (w + 1) → LambdaField, rhoRow w (bW m LH) ⬝ᵥ v = 0 →
    (pB m LH (1 * p) w - pB m LH (s₀ * p) w) *ᵥ v = 0
  hreach : ∀ l, i ≤ l → l < i + mr →
    FirstRowReach (pB m LH (l * p) w - pB m LH (s₀ * p) w +
      (corner (pB m LH (s₀ * p) w) / constantCoeff (bW m LH)) • E0 w (bW m LH))

theorem castBoardPair {n : ℕ} (P : Profile n) {m' : ℕ} (h : Prof.span P = m') :
    ∃ (C I : Finset (Fin (m' + 1))) (e : C ≃ I),
      IsPaddedInverse (mulMat m' jtSeries) (castBoard P h) C I ∧ (0 : Fin (m' + 1)) ∉ C ∧
      Fin.last m' ∉ I ∧
      (∀ c d : C, ((c : Fin (m' + 1)) : ℕ) < (d : Fin (m' + 1)) →
        ((e c : Fin (m' + 1)) : ℕ) < ((e d : Fin (m' + 1)) : ℕ)) ∧
      (∀ c : C, ((c : Fin (m' + 1)) : ℕ) ≤ ((e c : Fin (m' + 1)) : ℕ)) := by
  subst h
  exact ⟨_, _, (properBoardPair P).e, (properBoardPair P).hL, (properBoardPair P).h0,
    (properBoardPair P).hlast, (properBoardPair P).he, (properBoardPair P).hweak⟩

theorem projCorners_of_board {m w M p l : ℕ} (hmM : m = M * p + w) (hwp : w < p) (hl : l < M)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (cuts : Cuts2 m M p w L l)
    (hz : blk L (l * p) (l * p) (w + 1) 0 (Fin.last w) = 0)
    (hm : blk L ((M - l) * p) ((M - l) * p) (w + 1) 0 (Fin.last w) = 0) :
    corner (pB m L (l * p) w) = 0 ∧ corner (pB m (antiT L) (l * p) w) = 0 := by
  obtain ⟨c1, c2, m1, m2⟩ := cuts
  have hmwa : l * p + (w + 1) + (M - l) * p = m + 1 := by
    have : (M - l) * p + l * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    omega
  obtain ⟨hL', h0', -⟩ := board_antiT hL h0 hlast
  have hw1 : l * p + (w + 1) ≤ m + 1 := by omega
  have k1 : IsCut (antiT L) (l * p) := by
    refine Ribbon.isCut_antiT_of _ (by omega) ?_
    rw [show m + 1 - l * p = (M - l) * p + (w + 1) by omega]; exact m2
  have k2 : IsCut (antiT L) (l * p + (w + 1)) := by
    refine Ribbon.isCut_antiT_of _ (by omega) ?_
    rw [show m + 1 - (l * p + (w + 1)) = (M - l) * p by omega]; exact m1
  refine ⟨?_, ?_⟩
  · change (blk (projOp m L jtSeries) (l * p) (l * p) (w + 1)) 0 (Fin.last w) = 0
    rw [corner_projOp_blk hL h0 hw1 c1 c2]; exact hz
  · change (blk (projOp m (antiT L) jtSeries) (l * p) (l * p) (w + 1)) 0 (Fin.last w) = 0
    rw [corner_projOp_blk hL' h0' hw1 k1 k2,
      corner_blk_antiT (a := (M - l) * p) (a' := l * p) (by omega)]; exact hm

end SkewRestorationClock.Compensation
