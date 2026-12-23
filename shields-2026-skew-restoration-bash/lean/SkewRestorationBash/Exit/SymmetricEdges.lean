/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SymmetricPivot

/-!
# The symmetric identity from the paired edge differences

For `M = 2` the entering edge and the same-index derivative differ, in one reading, by
`[Z_σ, M_{X_σ e_q}] - (Z_σ T_q - M_{Z_σ e_q}) X_σ`.  The paired source and mate readings of this
difference are equal, the source difference vanishes, and the pair sum of `X_σ` is the source sum,
which gives `(D T_q - M_{D e_q}) E = [D, M_{E e_q}]` for `E` the non-first rows of `X_-`
(`rs:symmetric-pivot`): "In one reading their exact difference is
\[
    [Z_\sigma,M_{X_\sigma e_q}]
        -(Z_\sigma T_q-M_{Z_\sigma e_q})X_\sigma .
\]
On the source \(X_\sigma=e_0 r_\sigma\), both terms are zero (a scalar Toeplitz multiplier commutes,
and the second operator kills \(e_0\)).  Their paired source--mate equality therefore gives
\[
 [D,M_{E e_q}]e_j=[D,M_{E e_j}]e_q
                          \qquad(0\le j,q\le w).
\]"

The two inputs that the tree does not derive are named in the hypotheses of `symmetric_identity`:
the paired edge-difference equality `hedge`, which is the entering derivative at `h_{p+q}` minus
the same-index derivative at `h_q` summed over the two readings, and the source first-output-row
shape `hsrc`.  Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}

/-- The edge operator `Z T_q - M_{Z e_q}` kills the first basis vector. -/
theorem edge_op_first_column (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (q : Fin (w + 1))
    (i : Fin (w + 1)) :
    (Z * ordinaryStrideShift CohField (w + 1) q.val - lowerToeplitz w (colFn Z q)) i 0 = 0 := by
  rw [Matrix.sub_apply, sub_eq_zero, Matrix.mul_apply, Finset.sum_eq_single q]
  · simp [ordinaryStrideShift, lowerToeplitz, colFn_apply]
  · intro b _ hb
    have : b.val ≠ q.val := fun h => hb (Fin.ext h)
    simp [ordinaryStrideShift, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The Toeplitz of a column is that of the column without its first row, plus a scalar. -/
theorem lowerToeplitz_colFn_drop (X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (q : Fin (w + 1)) :
    lowerToeplitz w (colFn X q) =
      lowerToeplitz w (colFn (dropFirstRow X) q) +
        X 0 q • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) := by
  ext i j
  simp only [lowerToeplitz, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte, colFn, dropFirstRow, Matrix.of_apply]
    have hlt : i.val - j.val < w + 1 := by have := i.isLt; omega
    simp only [hlt, ↓reduceDIte]
    by_cases h0 : i.val - j.val = 0
    · have hij : i = j := Fin.ext (by omega)
      have hz : (⟨i.val - j.val, hlt⟩ : Fin (w + 1)) = 0 := Fin.ext h0
      simp [hij]
    · have hz : (⟨i.val - j.val, hlt⟩ : Fin (w + 1)) ≠ 0 := fun h =>
        h0 (by simpa using congrArg Fin.val h)
      have hij : i ≠ j := fun h => h0 (by subst h; simp)
      simp [hz, hij]
  · have hij : i ≠ j := fun h => hji (by rw [h])
    simp [hji, hij]

/-- Removing the first row of the right factor does not change the product with an edge operator. -/
theorem edge_op_mul_drop (Z X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (q : Fin (w + 1)) :
    (Z * ordinaryStrideShift CohField (w + 1) q.val - lowerToeplitz w (colFn Z q)) * X =
      (Z * ordinaryStrideShift CohField (w + 1) q.val - lowerToeplitz w (colFn Z q)) *
        dropFirstRow X := by
  have h : (Z * ordinaryStrideShift CohField (w + 1) q.val - lowerToeplitz w (colFn Z q)) *
      (X - dropFirstRow X) = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = 0
    · subst hk; rw [edge_op_first_column Z q i, zero_mul]
    · simp [dropFirstRow, hk]
  rw [mul_sub, sub_eq_zero] at h
  exact h

/-- The commutator with the column of `X` ignores the first row of `X`. -/
theorem toepComm_drop (Z X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (q : Fin (w + 1)) :
    toepComm Z X q = toepComm Z (dropFirstRow X) q := by
  unfold toepComm
  rw [lowerToeplitz_colFn_drop X q]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  abel

/-- The edge operator `Z T_q - M_{Z e_q}`. -/
noncomputable def edgeOp (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (q : Fin (w + 1)) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  Z * ordinaryStrideShift CohField (w + 1) q.val - lowerToeplitz w (colFn Z q)

theorem edgeOp_sub (Z Z' : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (q : Fin (w + 1)) :
    edgeOp (Z - Z') q = edgeOp Z q - edgeOp Z' q := by
  unfold edgeOp
  rw [colFn_sub, lowerToeplitz_sub, sub_mul]
  abel

theorem toepComm_zero (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (q : Fin (w + 1)) :
    toepComm Z 0 q = 0 := by
  have h0 : colFn (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) q = 0 := by
    funext n
    simp [colFn]
  have h1 : lowerToeplitz w (0 : ℕ → CohField) = 0 := by
    ext i j
    simp [lowerToeplitz]
  simp [toepComm, h0, h1]

theorem toepComm_neg (Z X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (q : Fin (w + 1)) :
    toepComm Z (-X) q = -toepComm Z X q := by
  have h0 : colFn (-X) q = -colFn X q := by
    funext n
    simp only [colFn, Matrix.neg_apply, Pi.neg_apply]
    split_ifs <;> simp
  have h1 : lowerToeplitz w (-colFn X q) = -lowerToeplitz w (colFn X q) := by
    ext i j
    simp only [lowerToeplitz, Matrix.of_apply, Matrix.neg_apply, Pi.neg_apply]
    split_ifs <;> simp
  unfold toepComm
  rw [h0, h1]
  simp only [mul_neg, neg_mul]
  abel

theorem toepComm_sub_left (Z Z' X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (q : Fin (w + 1)) :
    toepComm (Z - Z') X q = toepComm Z X q - toepComm Z' X q := by
  unfold toepComm
  simp only [sub_mul, mul_sub]
  abel

/-- **The symmetric identity.**  Let `Z_f, Z_t` be the two mate readings with caps `I_f, I_t`, and
`Z_fs, Z_ts` the two source readings with caps `I_fs, I_ts`.  If the summed difference
`[Z, M_{X e_q}] - (Z T_q - M_{Z e_q}) X`, `X = Z - I`, agrees between mate and source, the source
`X` have only a first row, and the pair sums of `X` agree, then for the non-first rows
`E = dropFirstRow (Z_f - I_f)` and `D = Z_f - Z_t` one has `(D T_q - M_{D e_q}) E = [D, M_{E e_q}]`.
The identity, with the pair sums as hypotheses, is the paper's symmetric identity; the tree does not
derive `hedge` from the entering derivative and the same-index derivative. -/
theorem symmetric_identity (q : Fin (w + 1))
    (Zf If Zt It Zfs Ifs Zts Its : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hedge : (toepComm Zf (Zf - If) q - edgeOp Zf q * (Zf - If)) +
        (toepComm Zt (Zt - It) q - edgeOp Zt q * (Zt - It)) =
      (toepComm Zfs (Zfs - Ifs) q - edgeOp Zfs q * (Zfs - Ifs)) +
        (toepComm Zts (Zts - Its) q - edgeOp Zts q * (Zts - Its)))
    (hsrc : ∀ i j, i ≠ 0 → (Zfs - Ifs) i j = 0 ∧ (Zts - Its) i j = 0)
    (hpair : (Zf - If) + (Zt - It) = (Zfs - Ifs) + (Zts - Its)) :
    edgeOp (Zf - Zt) q * dropFirstRow (Zf - If) =
      toepComm (Zf - Zt) (dropFirstRow (Zf - If)) q := by
  have hdrop0 : ∀ X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField, (∀ i j, i ≠ 0 → X i j = 0) →
      dropFirstRow X = 0 := by
    intro X hX
    ext i j
    by_cases hi : i = 0
    · simp [dropFirstRow, hi]
    · simp [dropFirstRow, hi, hX i j hi]
  have hterm : ∀ (Z X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField),
      toepComm Z X q - edgeOp Z q * X =
        toepComm Z (dropFirstRow X) q - edgeOp Z q * dropFirstRow X := by
    intro Z X
    rw [toepComm_drop Z X q]
    unfold edgeOp
    rw [edge_op_mul_drop Z X q]
  have hs0 : (toepComm Zfs (Zfs - Ifs) q - edgeOp Zfs q * (Zfs - Ifs)) +
      (toepComm Zts (Zts - Its) q - edgeOp Zts q * (Zts - Its)) = 0 := by
    rw [hterm Zfs, hterm Zts, hdrop0 _ (fun i j hi => (hsrc i j hi).1),
      hdrop0 _ (fun i j hi => (hsrc i j hi).2), toepComm_zero, toepComm_zero]
    simp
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
  have h1 := hedge
  rw [hs0, hterm Zf, hterm Zt, hEE, toepComm_neg, mul_neg] at h1
  rw [edgeOp_sub, toepComm_sub_left, sub_mul]
  generalize toepComm Zf (dropFirstRow (Zf - If)) q = P at h1 ⊢
  generalize toepComm Zt (dropFirstRow (Zf - If)) q = Q at h1 ⊢
  generalize edgeOp Zf q * dropFirstRow (Zf - If) = R at h1 ⊢
  generalize edgeOp Zt q * dropFirstRow (Zf - If) = S at h1 ⊢
  have h2 : R - S - (P - Q) = -(P - R + (-Q - -S)) := by abel
  rw [← sub_eq_zero, h2, h1, neg_zero]

/-- **The symmetric defect vanishes.**  With the paired edge-difference equalities at every
`q ≥ c`, the source first-output-row shape and pair sums, the upper ceiling `d - 1` of
`E = dropFirstRow (Z_f - I_f)`, and the two real pivots of `D = Z_f - Z_t`, the non-first rows of
`Z_f - I_f` vanish.  The pair sums, the edge-difference equalities, the ceiling and the pivots are
hypotheses (`rs:symmetric-pivot`: "Two real pivots kill the symmetric defect."); the conclusion is
conditional on them. -/
theorem symmetric_E_zero {c d : ℕ} (hcd : c + d = w) (hcle : c ≤ d)
    (Zf If Zt It Zfs Ifs Zts Its : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hedge : ∀ q : Fin (w + 1), c ≤ q.val →
      (toepComm Zf (Zf - If) q - edgeOp Zf q * (Zf - If)) +
        (toepComm Zt (Zt - It) q - edgeOp Zt q * (Zt - It)) =
      (toepComm Zfs (Zfs - Ifs) q - edgeOp Zfs q * (Zfs - Ifs)) +
        (toepComm Zts (Zts - Its) q - edgeOp Zts q * (Zts - Its)))
    (hsrc : ∀ i j, i ≠ 0 → (Zfs - Ifs) i j = 0 ∧ (Zts - Its) i j = 0)
    (hpair : (Zf - If) + (Zt - It) = (Zfs - Ifs) + (Zts - Its))
    (hceil : ∀ i j : Fin (w + 1), i.val + d ≤ j.val → dropFirstRow (Zf - If) i j = 0)
    (hD0d : ∀ a b : Fin (w + 1), a.val = 0 → b.val = d → (Zf - Zt) a b ≠ 0)
    (hDcw : ∀ a b : Fin (w + 1), a.val = c → b.val = w → (Zf - Zt) a b ≠ 0)
    (hDw : ∀ a b : Fin (w + 1), a.val < c → b.val = w → (Zf - Zt) a b = 0) :
    dropFirstRow (Zf - If) = 0 :=
  symmetric_pivot (Zf - Zt) (dropFirstRow (Zf - If)) hcd hcle (fun j => by simp [dropFirstRow])
    hceil hD0d hDcw hDw fun q hq =>
      symmetric_identity q Zf If Zt It Zfs Ifs Zts Its (hedge q hq) hsrc hpair

/-- The hypotheses of `symmetric_E_zero` are jointly satisfiable at `w = 2`, `c = d = 1` with
`E = 0`; the conclusion forces `E = 0`, so the instance shows consistency of the pivots and the
pairings, not a nonzero defect.  The edge-difference hypotheses are instantiated with all caps equal
to their heads, so the differences vanish. -/
example : dropFirstRow ((!![1, 1, 0; 0, 1, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) CohField) -
    !![1, 1, 0; 0, 1, 1; 0, 0, 1]) = 0 := by
  let D : Matrix (Fin 3) (Fin 3) CohField := !![1, 1, 0; 0, 1, 1; 0, 0, 1]
  have hz : dropFirstRow (D - D) = 0 := by
    ext i j
    simp [dropFirstRow]
  refine (symmetric_E_zero (w := 2) (c := 1) (d := 1) rfl le_rfl D D 0 0 0 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_
    ?_)
  · intro q _
    simp [toepComm_zero]
  · intro i j _
    simp
  · simp
  · intro i j _
    simp [dropFirstRow]
  · intro a b ha hb
    have ha' : a = 0 := Fin.ext (by simpa using ha)
    have hb' : b = 1 := Fin.ext hb
    subst ha' hb'
    simp [D]
  · intro a b ha hb
    have ha' : a = 1 := Fin.ext ha
    have hb' : b = 2 := Fin.ext hb
    subst ha' hb'
    simp [D]
  · intro a b ha hb
    have ha' : a = 0 := Fin.ext (by have : a.val = 0 := by omega
                                    simpa using this)
    have hb' : b = 2 := Fin.ext hb
    subst ha' hb'
    simp [D]

end SkewRestorationBash
