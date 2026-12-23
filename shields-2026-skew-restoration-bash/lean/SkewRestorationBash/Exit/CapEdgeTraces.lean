/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CapEdgeEnergy
import SkewRestorationBash.Exit.SymmetricHedge

/-!
# The traces of the cap-to-first-marked edge

For two paired reading families (mate `H` and source `F`) with the paired equality of the whole
normalized inverses, the entering derivative at the raw `h_{p+d}` between the cap window and the
first marked window, traced against `T_d`, and the same-index self traces at the two windows, agree
between mate and source.  These are the hypotheses `hE`, `hS1`, `hS0` of `cap_edge_energy`: the
paper's "exact E4-style mixed polarization comparing \(h_{p+q}\) traced against \(T_v\) with
\(h_{p+v}\) traced against \(T_q\)" and "the same-index low traces from their true local
identities" (`subsec:private-suffix-e31`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {N w p : ℕ}

/-- The entering trace of one reading. -/
theorem enter_trace (R : NoTailRead N) {d : ℕ} (hp : 0 < p) (hdw : d ≤ w)
    (ha : p + (w + 1) ≤ N + 1) (cp : HasPhysicalSquareCutBefore R.diagram p)
    (c1 : HasPhysicalSquareCutBefore R.diagram (p + (w + 1))) :
    Matrix.trace (ordinaryStrideShift CohField (w + 1) d *
        (matrixDerivative (rawLetterDerivation (p + d)) R.Q).submatrix
          (strideWindow (by omega : 0 + p + (w + 1) ≤ N + 1))
          (strideWindow (by omega : 0 + (w + 1) ≤ N + 1))) =
      Matrix.trace (ordinaryStrideShift CohField (w + 1) d * noTailWindow R p (w + 1) *
          ordinaryStrideShift CohField (w + 1) d * noTailWindow R 0 (w + 1)) +
        Matrix.trace (ordinaryStrideShift CohField (w + 1) d *
          (noTailWindow R p (w + 1) - noTailWindow R 0 (w + 1)) *
          lowerToeplitz w (colFn (noTailWindow R p (w + 1)) ⟨d, by omega⟩)) := by
  have e1 := marked_edge R (a := 0) hp hdw (by omega) (by omega) (by
    intro i; exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩)
    (by simpa using c1) cp
  rw [e1]
  have hc : Commute (ordinaryStrideShift CohField (w + 1) d)
      (Shields.toeplitzLower (noTailConnection R p d) (w + 1)) :=
    no_tail_shift_commute d (noTailConnection R p d)
  rw [trace_pathEdge _ _ _ _ _ hc, connection_eq_colFn R hdw ha]
  simp only [Nat.zero_add]
  rfl

/-- **The traces of the cap-to-first-marked edge are paired.** -/
theorem cap_edge_traces (H F : Bool → NoTailRead N)
    (hEq : (H false).Q + (H true).Q = (F false).Q + (F true).Q) {d : ℕ} (hp : 0 < p)
    (hd0 : 0 < d) (hdw : d ≤ w) (ha : p + (w + 1) ≤ N + 1)
    (hcuts : ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) ∧
        HasPhysicalSquareCutBefore D.diagram (w + 1)) :
    let T := ordinaryStrideShift CohField (w + 1) d
    let Z (D : NoTailRead N) := noTailWindow D p (w + 1)
    let I (D : NoTailRead N) := noTailWindow D 0 (w + 1)
    let E (D : NoTailRead N) := Matrix.trace (T * Z D * T * I D) +
      Matrix.trace (T * (Z D - I D) * lowerToeplitz w (colFn (Z D) ⟨d, by omega⟩))
    E (H false) + E (H true) = E (F false) + E (F true) ∧
    Matrix.trace (T * Z (H false) * T * Z (H false)) + Matrix.trace (T * Z (H true) * T *
      Z (H true)) =
      Matrix.trace (T * Z (F false) * T * Z (F false)) +
        Matrix.trace (T * Z (F true) * T * Z (F true)) ∧
    Matrix.trace (T * I (H false) * T * I (H false)) + Matrix.trace (T * I (H true) * T *
      I (H true)) =
      Matrix.trace (T * I (F false) * T * I (F false)) +
        Matrix.trace (T * I (F true) * T * I (F true)) := by
  intro T Z I E
  have hN : 1 < N + 1 := by omega
  have hfit0 : 0 + (w + 1) ≤ N + 1 := by omega
  have cut0 : ∀ D : NoTailRead N, HasPhysicalSquareCutBefore D.diagram 0 := fun D i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  refine ⟨?_, ?_, ?_⟩
  · have h1 := no_tail_differentiate_pair H F hEq (p + d)
      (strideWindow hfit0) (strideWindow (by omega : 0 + p + (w + 1) ≤ N + 1))
    have h2 := congrArg (fun X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField => Matrix.trace (T *
      X)) h1
    simp only [mul_add, Matrix.trace_add] at h2
    rw [enter_trace (H false) hp hdw ha (hcuts _ (by simp)).1 (hcuts _ (by simp)).2.1,
      enter_trace (H true) hp hdw ha (hcuts _ (by simp)).1 (hcuts _ (by simp)).2.1,
      enter_trace (F false) hp hdw ha (hcuts _ (by simp)).1 (hcuts _ (by simp)).2.1,
      enter_trace (F true) hp hdw ha (hcuts _ (by simp)).1 (hcuts _ (by simp)).2.1] at h2
    simp only [E, Z, I]
    linear_combination h2
  · have h := no_tail_self_of_original_pair H F hEq (a := p) (d := w + 1) ha hN
      (fun D hD => (hcuts D hD).1) (fun D hD => (hcuts D hD).2.1) (q := d) (by omega)
    simpa only [tracePair, Z, noTailWindow, dif_pos ha] using h
  · have h := no_tail_self_of_original_pair H F hEq (a := 0) (d := w + 1) hfit0 hN
      (fun D _ => cut0 D) (fun D hD => by simpa using (hcuts D hD).2.2) (q := d) (by omega)
    simpa only [tracePair, I, noTailWindow, dif_pos hfit0] using h

end SkewRestorationBash
