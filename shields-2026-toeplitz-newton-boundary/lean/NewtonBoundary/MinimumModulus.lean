/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.PhiEntire

/-!
# Minimum modulus for a canonical product with positive real zeros

Formalizes the input that Hadamard's constancy step needs in `thm:ML-spectrum`, and shows that
for the products this paper meets it is **elementary**.

`EntireDivision` reduces `eq:Phi-product` to the constancy of the entire quotient
`g = Φ_m/∏(1-λ/w_j)`, and constancy is a growth comparison: it needs `‖Φ_m‖` from above —
`MittagLefflerOrder.norm_Phi_le`, already proved — and `‖∏(1-λ/w_j)‖ from **below**.  The general
tool for the latter is the minimum-modulus theorem, whose proof runs through Cartan's lemma on
covering the small-modulus set by discs of controlled total radius.  Mathlib has neither at
`8e45b05`.

For a product whose zeros are **positive reals** neither is needed on the closed left half-plane:
there `‖1 - λ/w‖ ≥ 1` factor by factor, because `w > 0` and `\Re λ ≤ 0` put `1 - λ/w` at real part
at least `1`.  `Shields.norm_canonicalProduct_eq_exp_tsum` turns that into
`‖∏(1-λ/w_j)‖ ≥ 1` — `one_le_norm_canonicalProduct_of_re_nonpos` — with no exceptional set, no
counting function and no clustering argument.  Combining with the order bound gives
`norm_entireQuot_le_of_re_nonpos`: the quotient satisfies `‖g(λ)‖ ≤ Γ(m)\exp(‖λ‖^{1/m})` on the
whole left half-plane.

**What this leaves, sharpened.**  The remaining half of the constancy step is a bound for `g` on
the right half-plane, where the zeros sit.  Cartan's lemma is one route; for zeros on a ray it is
not the only one, since the factors split by size — `‖1-λ/w_j‖ ≥ 1` when `w_j ≤ ‖λ‖/2`,
`≥ 1 - ‖λ‖/w_j` when `w_j ≥ 2‖λ‖`, and in the middle band `≥ \mathrm{dist}(λ, w_j)/w_j`, the band
holding at most `n(2‖λ‖)` indices, which the growth `w_j ≳ j^m` bounds by `C‖λ‖^{1/m}`.  That
gives the bound off small discs about the zeros rather than off a sector, and the maximum
principle on those discs then removes the exception.  None of it is built here; what is built is
the half-plane, which needs nothing.

Sorry-free.
-/

open Complex Metric Filter Topology

namespace NewtonBoundary

/-- **The elementary factor bound.**  For a positive real zero `w` and `\Re λ ≤ 0`, the factor
`1 - λ/w` has real part at least `1`, hence modulus at least `1`. -/
theorem one_le_norm_one_sub_div_of_re_nonpos {w : ℝ} (hw : 0 < w) {lam : ℂ}
    (hre : lam.re ≤ 0) : 1 ≤ ‖1 - lam / ((w : ℝ) : ℂ)‖ := by
  have hre' : 1 ≤ (1 - lam / ((w : ℝ) : ℂ)).re := by
    rw [Complex.sub_re, Complex.one_re, Complex.div_ofReal_re]
    have : lam.re / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg hre hw.le
    linarith
  calc (1 : ℝ) ≤ (1 - lam / ((w : ℝ) : ℂ)).re := hre'
    _ ≤ ‖1 - lam / ((w : ℝ) : ℂ)‖ := Complex.re_le_norm _

/-- **Minimum modulus on the left half-plane.**  A canonical product over positive reals has
modulus at least `1` wherever `\Re λ ≤ 0` — every factor does, and the modulus is the exponential
of the sum of their logarithms.  No exceptional set and no counting function enter. -/
theorem one_le_norm_canonicalProduct_of_re_nonpos {w : ℕ → ℝ} (hpos : ∀ j, 0 < w j)
    (hsum : Summable fun j => ‖((w j : ℝ) : ℂ)‖⁻¹) {lam : ℂ} (hre : lam.re ≤ 0) :
    1 ≤ ‖Shields.canonicalProduct (fun j => ((w j : ℝ) : ℂ)) lam‖ := by
  have hne : ∀ j, ((w j : ℝ) : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.mpr (hpos j).ne'
  have hzne : ∀ j, ((w j : ℝ) : ℂ) ≠ lam := by
    intro j hj
    have : (0 : ℝ) < lam.re := by rw [← hj, Complex.ofReal_re]; exact hpos j
    linarith
  rw [Shields.norm_canonicalProduct_eq_exp_tsum hne hsum hzne]
  have hlogsum : Summable fun j => Real.log ‖1 - lam / ((w j : ℝ) : ℂ)‖ :=
    Shields.summable_log_norm_factor hsum lam
  have hnonneg : ∀ j, 0 ≤ Real.log ‖1 - lam / ((w j : ℝ) : ℂ)‖ := fun j =>
    Real.log_nonneg (one_le_norm_one_sub_div_of_re_nonpos (hpos j) hre)
  calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp (∑' j, Real.log ‖1 - lam / ((w j : ℝ) : ℂ)‖) := by
        exact Real.exp_le_exp.mpr (tsum_nonneg hnonneg)

/-- **The quotient is of order `1/m` on the left half-plane.**  Combining the minimum modulus
with `MittagLefflerOrder.norm_Phi_le`: on `\Re λ ≤ 0` with `‖λ‖ ≥ 1`, the entire quotient
`Φ_m/∏(1-λ/w_j)` is bounded by `Γ(m)\exp(‖λ‖^{1/m})`, the same bound `Φ_m` itself obeys.  This is
half of what the constancy step of Hadamard's theorem consumes. -/
theorem norm_entireQuot_le_of_re_nonpos {m : ℕ} (hm : 1 ≤ m) {w : ℕ → ℝ} (hpos : ∀ j, 0 < w j)
    (hsum : Summable fun j => ‖((w j : ℝ) : ℂ)‖⁻¹) {lam : ℂ} (hre : lam.re ≤ 0)
    (hlam : 1 ≤ ‖lam‖) :
    ‖entireQuot (Phi m) (Shields.canonicalProduct fun j => ((w j : ℝ) : ℂ)) lam‖
      ≤ (Nat.factorial (m - 1) : ℝ) * Real.exp (‖lam‖ ^ ((m : ℝ)⁻¹)) := by
  have hne : ∀ j, ((w j : ℝ) : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.mpr (hpos j).ne'
  have hPge : 1 ≤ ‖Shields.canonicalProduct (fun j => ((w j : ℝ) : ℂ)) lam‖ :=
    one_le_norm_canonicalProduct_of_re_nonpos hpos hsum hre
  have hPne : Shields.canonicalProduct (fun j => ((w j : ℝ) : ℂ)) lam ≠ 0 := by
    intro h
    rw [h, norm_zero] at hPge
    linarith
  rw [entireQuot_of_ne hPne, norm_div]
  have hnum := norm_Phi_le hm hlam
  calc ‖Phi m lam‖ / ‖Shields.canonicalProduct (fun j => ((w j : ℝ) : ℂ)) lam‖
      ≤ ‖Phi m lam‖ / 1 := by
        refine div_le_div_of_nonneg_left (norm_nonneg _) one_pos hPge
    _ = ‖Phi m lam‖ := div_one _
    _ ≤ (Nat.factorial (m - 1) : ℝ) * Real.exp (‖lam‖ ^ ((m : ℝ)⁻¹)) := hnum

end NewtonBoundary
