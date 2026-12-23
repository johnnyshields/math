/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulCross

/-!
# A prime does not divide a connected whole of different top raw

Associated polynomials over `ℚ` have the same degree in every variable, so a prime `g` of degree
`0` in a raw `ζ` does not divide an irreducible `s` of positive degree in `ζ`: `s` is not an
associate of `g`.  Applied to the spans `L > d`, this gives `g ∤ s_P` and `g ∤ s_Q` for the
spliced connected diagrams `P = U ⋆ Y` and `Q = Y ⋆ W`.
-/

namespace SkewRestorationBash

namespace Faithful

open MvPolynomial

variable {σ : Type*}

/-- Associates have the same degree in every variable. -/
theorem degreeOf_eq_of_associated {a b : MvPolynomial σ ℚ} (ζ : σ) (hab : Associated a b)
    (ha : a ≠ 0) : a.degreeOf ζ = b.degreeOf ζ := by
  obtain ⟨u, rfl⟩ := hab
  have hu : (u : MvPolynomial σ ℚ) ≠ 0 := u.ne_zero
  have hinv : (↑u⁻¹ : MvPolynomial σ ℚ) ≠ 0 := u⁻¹.ne_zero
  have h1 : (u : MvPolynomial σ ℚ).degreeOf ζ + (↑u⁻¹ : MvPolynomial σ ℚ).degreeOf ζ = 0 := by
    rw [← degreeOf_mul_eq hu hinv]
    simp
  rw [degreeOf_mul_eq ha hu]
  omega

/-- A polynomial with nonzero derivative in a variable has positive degree in it. -/
theorem one_le_degreeOf_of_pderiv_ne_zero [DecidableEq σ] {s : MvPolynomial σ ℚ} (ζ : σ)
    (h : pderiv ζ s ≠ 0) : 1 ≤ s.degreeOf ζ := by
  by_contra hlt
  have h0 : s.degreeOf ζ = 0 := by omega
  have : ζ ∉ s.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero]
    simpa using h0
  exact h (pderiv_eq_zero_of_notMem_vars this)

/-- A prime `g` of degree `0` in `ζ` does not divide an irreducible `s` of positive degree in
`ζ`. -/
theorem not_dvd_of_degreeOf {g s : MvPolynomial σ ℚ} (hg : Prime g) (hs : Irreducible s)
    (ζ : σ) (hgζ : g.degreeOf ζ = 0) (hsζ : 1 ≤ s.degreeOf ζ) : ¬ g ∣ s := by
  intro hd
  have hassoc := hg.irreducible.associated_of_dvd hs hd
  have := degreeOf_eq_of_associated ζ hassoc hg.ne_zero
  omega

end Faithful

end SkewRestorationBash
