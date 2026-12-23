/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MarkedStationary

/-!
# The projected edge between two marked windows

The derivative of the whole at the raw `h_{p+q}`, restricted to the rows of the window at `a + p` and
the columns of the window at `a`, is the projected edge `B T_q A + B W - W A` of the two windows,
with the connection `W` the Toeplitz matrix of the stride-`p` connection of the read.  For `a = 0`
this is the cap-to-first-internal edge and for `a = p` an internal-to-internal edge.  The paper:
"the \(q\)-th physical stride-one derivative on an internal-to-internal edge has actual value
\(Z_\sigma T_qZ_\sigma+[Z_\sigma,M_{Z_\sigma e_q}]\), whereas on the true cap-to-first-internal
edge its value is \(Z_\sigma T_qI_\sigma+Z_\sigma M_{Z_\sigma e_q}-M_{Z_\sigma e_q}I_\sigma\). The
two full projections are exact by the actual square cuts in the inclusive original"
(`rs:interior-cap-separation`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The projected edge between the marked windows at `a` and `a + p`.** -/
theorem marked_edge {N : ℕ} (D : NoTailRead N) {a p w q : ℕ} (hp : 0 < p) (hq : q ≤ w)
    (ha : a + (w + 1) ≤ N + 1) (hb : a + p + (w + 1) ≤ N + 1)
    (cL : HasPhysicalSquareCutBefore D.diagram a)
    (cR : HasPhysicalSquareCutBefore D.diagram (a + p + (w + 1)))
    (cU : HasPhysicalSquareCutBefore D.diagram p) :
    (matrixDerivative (rawLetterDerivation (p + q)) D.Q).submatrix (strideWindow hb)
        (strideWindow ha) =
      pathEdge (ordinaryStrideShift CohField (w + 1) q)
        (Shields.toeplitzLower (noTailConnection D p q) (w + 1))
        (noTailWindow D a (w + 1)) (noTailWindow D (a + p) (w + 1)) := by
  have hue : p + q < N + 1 := by omega
  let u : Fin (N + 1) := ⟨p + q, hue⟩
  have hproj := ordinary_no_tail_projected_physical D.diagram D.top (d := w + 1) (a := a)
    (ell := p) (q := q) ha hb u rfl (by change 0 < p + q; omega) cL cR cU
  have hco : noTailConnection D p q =
      fun r => columnCoefficients (D.Q *ᵥ Pi.single u 1) (p + r) := by
    funext k
    exact dite_eq_left hue
  rw [noTailWindow, noTailWindow, dif_pos ha, dif_pos (by omega : a + p + (w + 1) ≤ N + 1), hco]
  have hwin : strideWindow (by omega : a + p + (w + 1) ≤ N + 1) = strideWindow hb := rfl
  rw [hwin]
  exact hproj

/-- The matrix with its first row removed. -/
noncomputable def dropFirstRow {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) CohField :=
  Matrix.of fun i j => if i = 0 then 0 else A i j

/-- **The algebra of the interior edge equation.**  Let `T` be a shift, and for the two readings of
the mate and of the source let `Z`, `I`, `W` be the interior window, the cap window and the connection.
If the summed edge differences of the mate and of the source agree, the source difference vanishes
(`A = Z - I` supported in row zero and `(Z T - W) e₀ = 0`), and the paired sums of `A` agree, then
`((Z_f - Z_t) T - (W_f - W_t)) E_f = 0` where `E_f` is `A_f` without its first row.  This is
\eqref{eq:interior-cap-separation-ETO}: "\((DT_q-M_{De_q})E_-=0\)". -/
theorem eto_of_edges {n : ℕ} (T Zf If Wf Zt It Wt Zfs Ifs Wfs Zts Its Wts :
    Matrix (Fin (n + 1)) (Fin (n + 1)) CohField)
    (hedge : (Zf * T - Wf) * (Zf - If) + (Zt * T - Wt) * (Zt - It) =
      (Zfs * T - Wfs) * (Zfs - Ifs) + (Zts * T - Wts) * (Zts - Its))
    (hW0 : ∀ i, (Zf * T - Wf) i 0 = 0 ∧ (Zt * T - Wt) i 0 = 0 ∧
      (Zfs * T - Wfs) i 0 = 0 ∧ (Zts * T - Wts) i 0 = 0)
    (hsrc : ∀ i j, i ≠ 0 → (Zfs - Ifs) i j = 0 ∧ (Zts - Its) i j = 0)
    (hpair : (Zf - If) + (Zt - It) = (Zfs - Ifs) + (Zts - Its)) :
    ((Zf - Zt) * T - (Wf - Wt)) * dropFirstRow (Zf - If) = 0 := by
  classical
  -- a matrix with vanishing first column kills the first row of anything on the right
  have key : ∀ (X A : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField), (∀ i, X i 0 = 0) →
      (∀ i j, i ≠ 0 → A i j = 0) → X * A = 0 := by
    intro X A hX hA
    ext i j
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = 0
    · subst hk; rw [hX i, zero_mul]
    · rw [hA k j hk, mul_zero]
  have split : ∀ (X A : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField), (∀ i, X i 0 = 0) →
      X * A = X * dropFirstRow A := by
    intro X A hX
    have : X * (A - dropFirstRow A) = 0 := by
      apply key X _ hX
      intro i j hi
      simp [dropFirstRow, hi]
    rw [mul_sub, sub_eq_zero] at this
    exact this
  have hs0 : (Zfs * T - Wfs) * (Zfs - Ifs) + (Zts * T - Wts) * (Zts - Its) = 0 := by
    rw [key _ _ (fun i => (hW0 i).2.2.1) (fun i j hi => (hsrc i j hi).1),
      key _ _ (fun i => (hW0 i).2.2.2) (fun i j hi => (hsrc i j hi).2), add_zero]
  have hE0 : (Zf * T - Wf) * dropFirstRow (Zf - If) + (Zt * T - Wt) * dropFirstRow (Zt - It) = 0 := by
    rw [← split _ _ (fun i => (hW0 i).1), ← split _ _ (fun i => (hW0 i).2.1), hedge, hs0]
  have hEE : dropFirstRow (Zt - It) = -dropFirstRow (Zf - If) := by
    ext i j
    have h := congrFun (congrFun hpair i) j
    by_cases hi : i = 0
    · simp [dropFirstRow, hi, Matrix.of_apply]
    · have h1 := (hsrc i j hi).1
      have h2 := (hsrc i j hi).2
      simp only [Matrix.add_apply] at h
      rw [h1, h2] at h
      simp only [dropFirstRow, Matrix.of_apply, hi, ↓reduceIte, Matrix.neg_apply]
      linear_combination h
  rw [hEE, mul_neg, ← sub_eq_add_neg] at hE0
  have hD : (Zf - Zt) * T - (Wf - Wt) = (Zf * T - Wf) - (Zt * T - Wt) := by
    rw [sub_mul]; abel
  rw [hD, sub_mul]
  exact hE0

end SkewRestorationBash
