/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailEntrance
import SkewRestorationBash.OrdinaryNoTails
import SkewRestorationBash.Exit.OneTailSourceBoundary

/-!
# The sum of the two outer stride connections is twice a fixed row difference

For the mate with the marked bands `Z - e • U ± X` at the interior pins and a defect `X` that
vanishes on and above the diagonal, the first-row connection difference of the two readings at the
strides `1` and `M - 1` sums to twice the first-row difference of the two zero references, at every
offset `q ≤ w`, and to zero beyond `w`, where the marked square cut after the window makes the
first row vanish.  This is the identity `c_{1,q} + c_{M-1,q} = 2 d_q` of `rs:active-cap-span`, with
`d_q = (Z - Z')_{0,q}` the first-row difference of the zero references.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

section Bias

variable {N : ℕ}

/-- The connection scalar at the stride `e` and offset `q` is the first-row entry of the actual
read. -/
theorem noTailConnection_eq_Q (D : NoTailRead N) {e q : ℕ} (hq : e + q < N + 1) :
    noTailConnection D e q 0 = D.Q ⟨e, by omega⟩ ⟨e + q, hq⟩ := by
  unfold noTailConnection
  rw [dif_pos hq]
  have he : e < N + 1 := by omega
  have h0 : columnCoefficients (D.Q *ᵥ Pi.single (⟨e + q, hq⟩ : Fin (N + 1)) 1) (e + 0) =
      (D.Q *ᵥ Pi.single (⟨e + q, hq⟩ : Fin (N + 1)) 1) ⟨e, he⟩ := dite_eq_left he
  rw [h0, Matrix.mulVec_single_one]
  rfl

/-- Beyond the marked window the first-row connection vanishes, by the square cut after it. -/
theorem noTailConnection_zero_of_cut (D : NoTailRead N) {e q w : ℕ} (hw : w < q)
    (hc : HasPhysicalSquareCutBefore D.diagram (e + w + 1)) :
    noTailConnection D e q 0 = 0 := by
  by_cases hq : e + q < N + 1
  · rw [noTailConnection_eq_Q D hq]
    exact no_tail_normalized_cut D.diagram D.top hc ⟨e, by omega⟩ ⟨e + q, hq⟩
      (by change e < e + w + 1; omega) (by change e + w + 1 ≤ e + q; omega)
  · unfold noTailConnection
    rw [dif_neg hq]

/-- **The single-stride connection.**  At every interior grid the first-row difference of the two
connections is the first-row difference `(Z - Z')_{0,q}` of the zero references, for `q ≤ w`, and zero
beyond. -/
theorem connection_stride_of_bands {p w M : ℕ} (D D' : NoTailRead N)
    (Z Z' Ucor : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (e : ℕ → CohField)
    (hfit : ∀ k, 0 < k → k < M → k * p + (w + 1) ≤ N + 1)
    (hcut : ∀ k, 0 < k → k < M →
      HasPhysicalSquareCutBefore D.diagram (k * p + w + 1) ∧
        HasPhysicalSquareCutBefore D'.diagram (k * p + w + 1))
    (hband : ∀ k, 0 < k → k < M →
      oneTailBand D p w k = Z - e k • Ucor + X k ∧ oneTailBand D' p w k = Z' - e k • Ucor - X k)
    (hup : ∀ j ≤ M, ∀ x y : Fin (w + 1), x ≤ y → X j x y = 0) (k : ℕ) (hk : 0 < k)
    (hkM : k < M) (q : ℕ) :
    noTailConnection D (k * p) q 0 - noTailConnection D' (k * p) q 0 =
      (if hq : q ≤ w then (Z - Z') 0 ⟨q, by omega⟩ else 0) := by
  by_cases hq : q ≤ w
  · rw [dif_pos hq]
    have hf := hfit k hk hkM
    have hqk : k * p + q < N + 1 := by omega
    rw [noTailConnection_eq_Q D hqk, noTailConnection_eq_Q D' hqk]
    have e1 := congrFun (congrFun (oneTailBand_eq_window D k hf) 0) ⟨q, by omega⟩
    have e2 := congrFun (congrFun (oneTailBand_eq_window D' k hf) 0) ⟨q, by omega⟩
    rw [(hband k hk hkM).1] at e1
    rw [(hband k hk hkM).2] at e2
    have hx : X k 0 ⟨q, by omega⟩ = 0 := hup k hkM.le 0 ⟨q, by omega⟩ (Fin.zero_le _)
    simp only [Matrix.submatrix_apply, strideWindow] at e1 e2
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, hx] at e1 e2
    have e1' : D.Q ⟨k * p, by omega⟩ ⟨k * p + q, hqk⟩ =
        Z 0 ⟨q, by omega⟩ - e k * Ucor 0 ⟨q, by omega⟩ := by
      simpa using e1.symm
    have e2' : D'.Q ⟨k * p, by omega⟩ ⟨k * p + q, hqk⟩ =
        Z' 0 ⟨q, by omega⟩ - e k * Ucor 0 ⟨q, by omega⟩ := by
      simpa using e2.symm
    rw [e1', e2', Matrix.sub_apply]
    ring
  · rw [dif_neg hq]
    have hw : w < q := by omega
    rw [noTailConnection_zero_of_cut D hw (hcut k hk hkM).1,
      noTailConnection_zero_of_cut D' hw (hcut k hk hkM).2, sub_zero]

/-- **The connection bias.**  The two outer strides sum to twice the first-row difference of the
zero references. -/
theorem connection_bias_of_bands {p w M : ℕ} (hM : 2 ≤ M) (D D' : NoTailRead N)
    (Z Z' Ucor : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (e : ℕ → CohField)
    (hfit : ∀ k, 0 < k → k < M → k * p + (w + 1) ≤ N + 1)
    (hcut : ∀ k, 0 < k → k < M →
      HasPhysicalSquareCutBefore D.diagram (k * p + w + 1) ∧
        HasPhysicalSquareCutBefore D'.diagram (k * p + w + 1))
    (hband : ∀ k, 0 < k → k < M →
      oneTailBand D p w k = Z - e k • Ucor + X k ∧ oneTailBand D' p w k = Z' - e k • Ucor - X k)
    (hup : ∀ j ≤ M, ∀ x y : Fin (w + 1), x ≤ y → X j x y = 0) (q : ℕ) :
    (noTailConnection D (1 * p) q 0 - noTailConnection D' (1 * p) q 0) +
      (noTailConnection D ((M - 1) * p) q 0 - noTailConnection D' ((M - 1) * p) q 0) =
    2 * (if hq : q ≤ w then (Z - Z') 0 ⟨q, by omega⟩ else 0) := by
  rw [connection_stride_of_bands D D' Z Z' Ucor X e hfit hcut hband hup 1 (by omega) (by omega) q,
    connection_stride_of_bands D D' Z Z' Ucor X e hfit hcut hband hup (M - 1) (by omega)
      (by omega) q]
  ring

end Bias

end SkewRestorationBash
