-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ResponseCoface2Deriv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ResponseCoface2Deriv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ResponseCoface2Deriv.lean (dependency closure of the cell admission)
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The kernel of a partial derivative on a polynomial ring

Formalizes the polynomial half of the passage, used by the response-to-coface links of
`shields-2026-skew-ribbon-recognition.tex` (`ph:zero-matrix`, `ph:ordinary-zero`), from a response
entry that is independent of an outside coordinate in the sense of a vanishing partial derivative to
a statement about the variables the entry involves.  Mathlib carries the converse
(`MvPolynomial.pderiv_eq_zero_of_notMem_vars`).

* `notMem_vars_of_pderiv_eq_zero`: over a field of characteristic zero, a polynomial killed by
  `∂/∂x_i` does not involve `x_i`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial

/-- Over a field of characteristic zero, `∂/∂x_i p = 0` implies that `x_i` does not occur in `p`. -/
theorem notMem_vars_of_pderiv_eq_zero {σ K : Type*} [Field K] [CharZero K] {i : σ}
    {p : MvPolynomial σ K} (h : pderiv i p = 0) : i ∉ p.vars := by
  classical
  intro hi
  rw [MvPolynomial.mem_vars_iff_mem_support] at hi
  obtain ⟨m, hm, hmi⟩ := hi
  have hmi' : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmi)
  set m' : σ →₀ ℕ := m - Finsupp.single i 1 with hm'
  have hmm : m' + Finsupp.single i 1 = m := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [hm']; omega
    · simp [hm', Ne.symm hj]
  have hc : (pderiv i p).coeff m' = 0 := by rw [h]; rfl
  rw [MvPolynomial.coeff_pderiv, hmm] at hc
  have hne : ((m' i : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m' i)
  have : p.coeff m = 0 := by
    rcases mul_eq_zero.mp hc with h0 | h0
    · exact h0
    · exact absurd h0 hne
  exact (MvPolynomial.mem_support_iff.mp hm) this

end SkewRibbonRecognition
