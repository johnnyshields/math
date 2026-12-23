/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersOcc.lean (border matching and window readout)
import SkewRestorationClock.Windows.BordersMates

/-!
# The proper part of an occurrence is the corner coefficient of `f`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): the eliminated squares include the selected proper parts, whose determinants are the
coefficient of the top letter of the occurrence.

If the occurrence block, the window `W × W'` bordered by the row `e` and the column `a`, has the
determinant `u f` with `u` free of the letter `h_{e-a}`, then the minor of `W × W'` satisfies
`(-1)^n det(W, W') = u ∂_{h_{e-a}} f` (`corner_coeff`).  Hence `det(W, W') · f` equals
`±(∂ f) · (u f)`: the proper parts of all occurrences of `f` are `± ∂f` up to the scalar `u`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing MvPolynomial

/-- **The corner coefficient.** -/
theorem corner_coeff {W W' : Finset ℕ} {n : ℕ} (hW : W.card = n) (hW' : W'.card = n) {e a : ℕ}
    (he : ∀ w ∈ W, w < e) (ha : ∀ w ∈ W', a < w) (hae : a < e) (ℓ : ℕ+) (hℓ : (ℓ : ℕ) = e - a)
    {f u : Lambda} (hu : ℓ ∉ u.vars)
    (hocc : bd toep (insert e W) (insert a W') = u * f) :
    (-1) ^ n * bd toep W W' = u * pderiv ℓ f := by
  obtain ⟨R, hR, hmin, hdec⟩ := toep_border_decomp hW hW' he ha hae ℓ hℓ
  have hfree : ∀ {p : Lambda}, p ∈ supported ℚ (LeSet (((e - a : ℕ) : ℤ) - 1)) → ℓ ∉ p.vars := by
    intro p hp hv
    have := (mem_supported.1 hp) (Finset.mem_coe.2 hv)
    simp only [LeSet, Set.mem_ofPred_eq] at this
    omega
  have hA : ℓ ∉ ((-1 : Lambda) ^ n * bd toep W W').vars :=
    free_mul (by
      obtain ⟨v, hv⟩ := Sg.neg_one_pow (n := n)
      rw [← hv]; exact free_unit ℓ v) (hfree hmin)
  have h1 : pderiv ℓ (bd toep (insert e W) (insert a W')) = (-1) ^ n * bd toep W W' := by
    rw [hdec, map_add, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (hfree hR), pderiv_eq_zero_of_notMem_vars hA]
    simp
  rw [← h1, hocc, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars hu]
  simp

end SkewRestorationClock.Windows
