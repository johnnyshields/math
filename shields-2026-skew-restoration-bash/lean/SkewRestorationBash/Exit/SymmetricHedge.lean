/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SymmetricEdges
import SkewRestorationBash.Exit.MarkedEdges

/-!
# The paired edge-difference equality of the symmetric identity

For each reading `R`, the entering derivative at the raw `h_{p+q}` between the cap window `I` (the
window at `0`) and the first marked window `Z` (the window at `p`) is
`Z T_q I + Z M_{Z e_q} - M_{Z e_q} I`, and the same-index derivative of `Z` at the low raw `h_q` is
`Z T_q Z + Z M_{I e_q} - M_{I e_q} Z`.  Their difference is
`[Z, M_{X e_q}] - (Z T_q - M_{Z e_q}) X` with `X = Z - I`.  Differentiating the paired equality of
the whole normalized inverses at both raws, the sum of this difference over the two readings of the
mate equals that of the source: the hypothesis `hedge` of `symmetric_identity`.

The paper (`rs:symmetric-pivot`): "In one reading their exact difference is
\[
    [Z_\sigma,M_{X_\sigma e_q}]
        -(Z_\sigma T_q-M_{Z_\sigma e_q})X_\sigma .
\]
...  Their paired source--mate equality therefore gives ...".  It holds for every `q` with
`0 < q ≤ w`; the homogeneous fixed-unit derivative at `q = 0` is not used.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {N w p : ℕ}

/-- The Toeplitz of the low connection is the Toeplitz of a column of the cap window. -/
theorem lowConnection_eq_colFn (D : NoTailRead N) {q : ℕ} (hq : q ≤ w) (ha : 0 + (w + 1) ≤ N + 1)
    (u : Fin (N + 1)) (hu : u.val = q) :
    Shields.toeplitzLower (fun r => columnCoefficients (D.Q *ᵥ Pi.single u 1) (0 + r)) (w + 1) =
      lowerToeplitz w (colFn (noTailWindow D 0 (w + 1)) ⟨q, by omega⟩) := by
  obtain ⟨uv, hlt⟩ := u
  simp only at hu
  subst hu
  rw [lowerToeplitz_eq]
  ext i j
  simp only [Shields.toeplitzLower_apply]
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    have hr : i.val - j.val < w + 1 := by have := i.isLt; omega
    have hip : 0 + (i.val - j.val) < N + 1 := by omega
    rw [show columnCoefficients (D.Q *ᵥ Pi.single (⟨uv, hlt⟩ : Fin (N + 1)) 1)
          (0 + (i.val - j.val)) =
        (D.Q *ᵥ Pi.single (⟨uv, hlt⟩ : Fin (N + 1)) 1) ⟨0 + (i.val - j.val), hip⟩ from
          dite_eq_left hip,
      Matrix.mulVec_single_one]
    simp only [colFn, hr, ↓reduceDIte]
    rw [noTailWindow, dif_pos ha]
    simp only [Matrix.submatrix_apply, strideWindow]
    change D.Q ⟨0 + (i.val - j.val), hip⟩ ⟨uv, hlt⟩ = _
    exact congrArg (D.Q _) (Fin.ext (Nat.zero_add uv).symm)
  · simp [hji]

/-- The entering minus same-index expression of one reading. -/
noncomputable def symEdge (R : NoTailRead N) (p w : ℕ) (q : Fin (w + 1)) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  toepComm (noTailWindow R p (w + 1))
      (noTailWindow R p (w + 1) - noTailWindow R 0 (w + 1)) q -
    edgeOp (noTailWindow R p (w + 1)) q *
      (noTailWindow R p (w + 1) - noTailWindow R 0 (w + 1))

private theorem cut_zero' {D : Diagram} : HasPhysicalSquareCutBefore D 0 := fun i =>
  ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩

/-- The entering minus same-index derivative of one reading, as a matrix identity. -/
theorem enter_sub_same (R : NoTailRead N) (hp : 0 < p) (q : Fin (w + 1)) (hq0 : 0 < q.val)
    (ha : p + (w + 1) ≤ N + 1) (cp : HasPhysicalSquareCutBefore R.diagram p)
    (c1 : HasPhysicalSquareCutBefore R.diagram (p + (w + 1))) :
    (matrixDerivative (rawLetterDerivation (p + q.val)) R.Q).submatrix
          (strideWindow (by omega : 0 + p + (w + 1) ≤ N + 1))
          (strideWindow (by omega : 0 + (w + 1) ≤ N + 1)) -
      (matrixDerivative (rawLetterDerivation q.val) R.Q).submatrix
          (strideWindow ha) (strideWindow ha) = symEdge R p w q := by
  have hqw : q.val ≤ w := by have := q.isLt; omega
  have e1 := marked_edge R (a := 0) hp hqw (by omega) (by omega) cut_zero'
    (by simpa using c1) cp
  rw [e1]
  have hqN : q.val < N + 1 := by omega
  have e2 := ordinary_no_tail_projected_physical R.diagram R.top (ell := 0) (d := w + 1)
    (a := p) (q := q.val) ha (by simpa only [Nat.add_zero] using ha) ⟨q.val, hqN⟩
    (by change q.val = 0 + q.val; omega) hq0 cp (by simpa only [Nat.add_zero] using c1) cut_zero'
  have e3 := lowConnection_eq_colFn R hqw (by omega) ⟨q.val, hqN⟩ rfl
  have e4 := connection_eq_colFn R hqw ha
  have hZ : noTailWindow R (0 + p) (w + 1) = R.Q.submatrix (strideWindow ha) (strideWindow ha) := by
    rw [Nat.zero_add, noTailWindow, dif_pos ha]
  have hZ' : noTailWindow R p (w + 1) = R.Q.submatrix (strideWindow ha) (strideWindow ha) := by
    rw [noTailWindow, dif_pos ha]
  have e2' : (matrixDerivative (rawLetterDerivation q.val) R.Q).submatrix (strideWindow ha)
      (strideWindow ha) =
      pathEdge (ordinaryStrideShift CohField (w + 1) q.val)
        (Shields.toeplitzLower (fun r => columnCoefficients
          (R.Q *ᵥ Pi.single (⟨q.val, hqN⟩ : Fin (N + 1)) 1) (0 + r)) (w + 1))
        (R.Q.submatrix (strideWindow ha) (strideWindow ha))
        (R.Q.submatrix (strideWindow ha) (strideWindow ha)) := e2
  rw [e2', e3, hZ, e4, ← hZ']
  have e5 : (⟨q.val, by omega⟩ : Fin (w + 1)) = q := Fin.ext rfl
  rw [e5]
  unfold symEdge toepComm edgeOp pathEdge
  rw [colFn_sub, lowerToeplitz_sub]
  noncomm_ring

/-- **The paired edge-difference equality.**  Summed over the two readings of the mate and of the
source, the entering minus same-index expression agrees, for every `0 < q ≤ w`: the hypothesis
`hedge` of `symmetric_identity`. -/
theorem symmetric_hedge (H F : Bool → NoTailRead N)
    (hEq : (H false).Q + (H true).Q = (F false).Q + (F true).Q) (hp : 0 < p) (q : Fin (w + 1))
    (hq0 : 0 < q.val) (ha : p + (w + 1) ≤ N + 1)
    (hcuts : ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1))) :
    symEdge (H false) p w q + symEdge (H true) p w q =
      symEdge (F false) p w q + symEdge (F true) p w q := by
  have hmem : ∀ D, D ∈ ({H false, H true, F false, F true} : Set (NoTailRead N)) →
      symEdge D p w q = (matrixDerivative (rawLetterDerivation (p + q.val)) D.Q).submatrix
          (strideWindow (by omega : 0 + p + (w + 1) ≤ N + 1))
          (strideWindow (by omega : 0 + (w + 1) ≤ N + 1)) -
        (matrixDerivative (rawLetterDerivation q.val) D.Q).submatrix
          (strideWindow ha) (strideWindow ha) :=
    fun D hD => (enter_sub_same D hp q hq0 ha (hcuts D hD).1 (hcuts D hD).2).symm
  rw [hmem _ (by simp), hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)]
  have h1 := no_tail_differentiate_pair H F hEq (p + q.val)
    (strideWindow (by omega : 0 + (w + 1) ≤ N + 1))
    (strideWindow (by omega : 0 + p + (w + 1) ≤ N + 1))
  have h2 := no_tail_differentiate_pair H F hEq q.val (strideWindow ha) (strideWindow ha)
  simp only at h1 h2
  rw [sub_add_sub_comm, sub_add_sub_comm, h1, h2]

end SkewRestorationBash
