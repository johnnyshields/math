/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ColorOrder.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.Dominance
import SkewRestorationClock.Operators.PoleSupport

/-!
# Blocks of another color are regular at the pole

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): "full nonselected components, regular and
invertible on the normal by irreducibility."

`evalAt_ne_zero_of_irreducible`: let `s = a h_b + r` be irreducible (`a`, `r` free of `h_b`,
`a ≠ 0`) and `c = r / a` the expansion point.  An irreducible polynomial `p` that is not an
associate of `s` has nonzero value at the pole: `evalAt b c p ≠ 0`.  (If it vanished, `s ∣ p` by
`dvd_of_coeff_zero`, so `s` and `p` would be associates.)

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing

theorem evalAt_ne_zero_of_irreducible (b : ℕ+) (a₀ r₀ : MvPolynomial (Others b) ℚ) (ha₀ : a₀ ≠ 0)
    (hs : Irreducible (MvPolynomial.rename (Subtype.val : Others b → ℕ+) a₀ * MvPolynomial.X b +
      MvPolynomial.rename (Subtype.val : Others b → ℕ+) r₀))
    (p : Lambda) (hp : Irreducible p)
    (hna : ¬ Associated (MvPolynomial.rename (Subtype.val : Others b → ℕ+) a₀ * MvPolynomial.X b +
      MvPolynomial.rename (Subtype.val : Others b → ℕ+) r₀) p) :
    evalAt b (othersHom b r₀ / othersHom b a₀) p ≠ 0 := by
  intro h0
  rw [← coeff_expandHom_zero'] at h0
  exact hna (hs.associated_of_dvd hp (dvd_of_coeff_zero b a₀ r₀ ha₀ hs p h0))

/-- A polynomial free of the pole letter and nonzero has nonzero value at the pole. -/
theorem evalAt_ne_zero_of_free (b : ℕ+) (c : KK) (p : Lambda) (hp : b ∉ p.vars) (hp0 : p ≠ 0) :
    evalAt b c p ≠ 0 := by
  rw [← coeff_expandHom_zero', expandHom_free b c p hp]
  intro h
  have h1 : toLexHom (letterHom p) = 0 := by simpa using h
  have h2 : letterHom p = 0 := toLexHom_injective (by simpa using h1)
  exact hp0 (letterHom_injective (by simpa using h2))

/-- **The proper part of a color block has nonzero value at the pole.**  If every entry of a fiber of
a block triangular square is free of the pole letter and its determinant is nonzero, the determinant
has nonzero value at the pole. -/
theorem evalAt_det_fiber_free {E : Type*} [Fintype E] [DecidableEq E] (b : ℕ+) (c : KK)
    (A : Matrix E E Lambda) (β' : E → ℕᵒᵈ) (a : ℕᵒᵈ)
    (hfree : ∀ x y, β' x = a → β' y = a → b ∉ (A x y).vars)
    (hne : (A.toSquareBlock β' a).det ≠ 0) :
    evalAt b c (A.toSquareBlock β' a).det ≠ 0 := by
  refine evalAt_ne_zero_of_free b c _ ?_ hne
  have hS : (A.toSquareBlock β' a).det ∈ MvPolynomial.supported ℚ {k : ℕ+ | k ≠ b} := by
    refine SkewRestorationClock.Operators.det_mem_subalgebra' _ _ fun x y => ?_
    refine MvPolynomial.mem_supported.mpr fun k hk => ?_
    intro hkb
    have : k ∈ (A x.1 y.1).vars := hk
    exact hfree x.1 y.1 x.2 y.2 (hkb ▸ this)
  exact notMem_vars_of_mem_supported hS

end SkewRestorationClock.Ribbon
