/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CapEdgeTraces

/-!
# The mixed entering trace of the cap-to-first-marked edge

The entering derivative at the raw `h_{p+q}` between the cap window and the first marked window,
tested against an arbitrary shift `T_r`, is the mixed trace of the two windows plus the moving
term.  For `r = q` this is `enter_trace`; the paper's compensated trace takes `r = v` and `q = d`
and then `r = q = v` (`rs:two-cap-traces`).  The two readings of the mate and of the source have
equal sums.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {N w p : ℕ}

/-- **The entering trace of one reading against an arbitrary shift.** -/
theorem enter_trace_mixed (R : NoTailRead N) {r q : ℕ} (hp : 0 < p) (hqw : q ≤ w)
    (ha : p + (w + 1) ≤ N + 1) (cp : HasPhysicalSquareCutBefore R.diagram p)
    (c1 : HasPhysicalSquareCutBefore R.diagram (p + (w + 1))) :
    Matrix.trace (ordinaryStrideShift CohField (w + 1) r *
        (matrixDerivative (rawLetterDerivation (p + q)) R.Q).submatrix
          (strideWindow (by omega : 0 + p + (w + 1) ≤ N + 1))
          (strideWindow (by omega : 0 + (w + 1) ≤ N + 1))) =
      Matrix.trace (ordinaryStrideShift CohField (w + 1) r * noTailWindow R p (w + 1) *
          ordinaryStrideShift CohField (w + 1) q * noTailWindow R 0 (w + 1)) +
        Matrix.trace (ordinaryStrideShift CohField (w + 1) r *
          (noTailWindow R p (w + 1) - noTailWindow R 0 (w + 1)) *
          lowerToeplitz w (colFn (noTailWindow R p (w + 1)) ⟨q, by omega⟩)) := by
  have e1 := marked_edge R (a := 0) hp hqw (by omega) (by omega) (by
    intro i; exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩)
    (by simpa using c1) cp
  rw [e1]
  have hc : Commute (ordinaryStrideShift CohField (w + 1) r)
      (Shields.toeplitzLower (noTailConnection R p q) (w + 1)) :=
    no_tail_shift_commute r (noTailConnection R p q)
  rw [trace_pathEdge _ _ _ _ _ hc, connection_eq_colFn R hqw ha]
  simp only [Nat.zero_add]
  rfl

/-- **The mixed entering traces of the two readings of the mate and of the source have equal
sums.** -/
theorem cap_edge_traces_mixed (H F : Bool → NoTailRead N)
    (hEq : (H false).Q + (H true).Q = (F false).Q + (F true).Q) {r q : ℕ} (hp : 0 < p)
    (hqw : q ≤ w) (ha : p + (w + 1) ≤ N + 1)
    (hcuts : ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1))) :
    let T := ordinaryStrideShift CohField (w + 1) r
    let S := ordinaryStrideShift CohField (w + 1) q
    let Z (D : NoTailRead N) := noTailWindow D p (w + 1)
    let I (D : NoTailRead N) := noTailWindow D 0 (w + 1)
    let E (D : NoTailRead N) := Matrix.trace (T * Z D * S * I D) +
      Matrix.trace (T * (Z D - I D) * lowerToeplitz w (colFn (Z D) ⟨q, by omega⟩))
    E (H false) + E (H true) = E (F false) + E (F true) := by
  intro T S Z I E
  have hfit0 : 0 + (w + 1) ≤ N + 1 := by omega
  have h1 := no_tail_differentiate_pair H F hEq (p + q)
    (strideWindow hfit0) (strideWindow (by omega : 0 + p + (w + 1) ≤ N + 1))
  have h2 := congrArg (fun X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField => Matrix.trace (T *
    X)) h1
  simp only [mul_add, Matrix.trace_add] at h2
  rw [enter_trace_mixed (H false) hp hqw ha (hcuts _ (by simp)).1 (hcuts _ (by simp)).2,
    enter_trace_mixed (H true) hp hqw ha (hcuts _ (by simp)).1 (hcuts _ (by simp)).2,
    enter_trace_mixed (F false) hp hqw ha (hcuts _ (by simp)).1 (hcuts _ (by simp)).2,
    enter_trace_mixed (F true) hp hqw ha (hcuts _ (by simp)).1 (hcuts _ (by simp)).2] at h2
  simp only [E, Z, I]
  linear_combination h2

end SkewRestorationBash
