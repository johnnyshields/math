/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSelf.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.LowDerivative
import Mathlib.Tactic.NoncommRing

/-!
# The self identity at a doubly nonspanning pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:self`): "Subtract the paired reference self derivatives from the
actual ones at a doubly nonspanning pair to get `X_i U_u + V_u X_i + 2 X_i T X_i ≡ 0`".

Readings.  A doubly nonspanning pair at `i` has `λ_i^+ = λ_i^- = 0` (both corners zero), so
`B_i^+ + B_i^- = A + B` (`HeadSplit.Bp_add_Bm`).  The self derivatives are the low derivatives
`∂_u L ≡ L T (1 - L) + [M_{A^± u}, L]` modulo `K E_0` of the actual heads and of the references
`A`, `B` (hypotheses `hlowP`, `hlowM`, `hrefP`, `hrefM`; `low_derivative` produces them from
`eq:motion`).  `D u` differs from `(A⁺ - A⁻) u` by a constant (`hDu`): the references differ from the
initial projections in the first row.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- **`eq:self`**. -/
theorem self_identity {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (D : Derivation ℤ K K) (u : K⟦X⟧)
    (Ap Am : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i : ℕ)
    (hP0 : S.lamP i = 0) (hM0 : S.lamM i = 0)
    (hlowP : ∃ c : K, matD D (S.Bp i) = S.Bp i * mulMat w u * (1 - S.Bp i) +
      (mulMat w (act Ap u) * S.Bp i - S.Bp i * mulMat w (act Ap u)) + c • E0 w W)
    (hlowM : ∃ c : K, matD D (S.Bm i) = S.Bm i * mulMat w u * (1 - S.Bm i) +
      (mulMat w (act Am u) * S.Bm i - S.Bm i * mulMat w (act Am u)) + c • E0 w W)
    (hrefP : ∃ c : K, matD D S.A = S.A * mulMat w u * (1 - S.A) +
      (mulMat w (act Ap u) * S.A - S.A * mulMat w (act Ap u)) + c • E0 w W)
    (hrefM : ∃ c : K, matD D S.B = S.B * mulMat w u * (1 - S.B) +
      (mulMat w (act Am u) * S.B - S.B * mulMat w (act Am u)) + c • E0 w W)
    (hDu : ∃ s : K, act S.D u = act Ap u - act Am u + s • (1 : K⟦X⟧)) :
    ∃ c : K, S.X i * S.U u + S.V u * S.X i + (2 : K) • (S.X i * mulMat w u * S.X i) =
      c • E0 w W := by
  obtain ⟨cP, hP⟩ := hlowP
  obtain ⟨cM, hM⟩ := hlowM
  obtain ⟨cA, hA⟩ := hrefP
  obtain ⟨cB, hB⟩ := hrefM
  obtain ⟨s, hs⟩ := hDu
  have hsum : S.Bp i + S.Bm i = S.A + S.B := by
    rw [S.Bp_add_Bm, hP0, hM0]; simp
  have hd : matD D (S.Bp i) + matD D (S.Bm i) = matD D S.A + matD D S.B := by
    rw [← matD_add, ← matD_add, hsum]
  have hBp : S.Bp i = S.A + S.X i := by rw [S.plus, hP0]; simp
  have hBm : S.Bm i = S.B - S.X i := by rw [S.minus, hM0]; simp [HeadSplit.B]
  have hMD : mulMat w (act S.D u) = mulMat w (act Ap u) - mulMat w (act Am u) +
      s • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) := by
    rw [hs, mulMat_add, mulMat_sub]
    congr 1
    ext a b
    simp only [mulMat_apply, Matrix.smul_apply, Matrix.one_apply, coeff_smul, coeff_one,
      smul_eq_mul]
    by_cases h : a = b
    · subst h; simp
    · have h1 : ¬ ((a : ℕ) - b = 0 ∧ (b : ℕ) ≤ a) := fun ⟨h2, h3⟩ => h (Fin.ext (by omega))
      split_ifs <;> simp_all
  refine ⟨cP + cM - cA - cB, ?_⟩
  rw [hP, hM, hA, hB] at hd
  simp only [HeadSplit.U, HeadSplit.V] 
  rw [hMD]
  simp only [HeadSplit.D, hBp, hBm] at hd ⊢
  simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    one_mul, sub_smul, add_smul, two_smul] at hd ⊢
  generalize cP • E0 w W = eP at *
  generalize cM • E0 w W = eM at *
  generalize cA • E0 w W = eA at *
  generalize cB • E0 w W = eB at *
  rw [← sub_eq_zero] at hd ⊢
  rw [← neg_eq_zero]
  convert hd using 1
  noncomm_ring

end SkewRestorationClock.Operators
