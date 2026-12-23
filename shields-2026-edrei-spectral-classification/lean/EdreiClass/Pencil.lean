import EdreiClass.Staircase
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The pencil coefficients are divisible by `p` in positive degree

Formalizes `shields-2026-edrei-spectral-classification.tex`, §2
«Schoenberg–Edrei symbols, pencils, and principal results» (`sec:setup-main`) —
the *analytic* half of the exactness clause of `eq:Pnk`:

> `B_m` is divisible by `p` for `m ≥ 1` because `f(0) = 1` makes
> `F_p = 1/(1 - p(1 - f))` a power series in `p(1 - f)` with `1 - f` vanishing
> at the origin.

`Staircase.lean` proved the combinatorial half and isolated this one as the
hypothesis `PDivisible`.  Deriving it here discharges that hypothesis, so
`pencilDual_det_dvd_of_pencil` below states the exactness of the division by
`p ^ k` with no assumption at all beyond the defining relation of the pencil.

Sorry-free.
-/

namespace EdreiClass

open PowerSeries Finset

variable {R : Type*} [CommRing R]

/-- If `F * (1 - g) = 1` and `g` has zero constant coefficient with every
coefficient divisible by `p`, then every positive-degree coefficient of `F` is
divisible by `p`.

In the paper `g = p(1 - f)` with `f(0) = 1`, so `g` has zero constant
coefficient and every coefficient carries the factor `p` — exactly the two
hypotheses here.  Stated through the relation `F * (1 - g) = 1` rather than
through `PowerSeries.invOfUnit`, which is both closer to the paper's own
argument and free of invertibility side conditions. -/
theorem coeff_dvd_of_inv_one_sub {p : R} {g F : R⟦X⟧}
    (hg0 : constantCoeff g = 0) (hgp : ∀ m, p ∣ coeff m g)
    (hF : F * (1 - g) = 1) :
    ∀ n, 1 ≤ n → p ∣ coeff n F := by
  -- From `F * (1 - g) = 1`: for `n ≥ 1`, `coeff n F = ∑_{i<n} coeff i F * coeff (n-i) g`.
  have key : ∀ n, 1 ≤ n →
      coeff n F = ∑ q ∈ antidiagonal n, coeff q.1 F * coeff q.2 g := by
    intro n hn
    have h := congrArg (coeff n) hF
    rw [coeff_one, ite_eq_right (by omega), mul_sub, map_sub, mul_one, sub_eq_zero] at h
    exact h.symm ▸ (coeff_mul n F g)
  intro n hn
  rw [key n hn]
  refine Finset.dvd_sum fun q hq => ?_
  rcases Nat.eq_zero_or_pos q.2 with h2 | h2
  · -- the `q.2 = 0` term vanishes, `g` having zero constant coefficient
    have : coeff q.2 g = 0 := by
      rw [h2, coeff_zero_eq_constantCoeff_apply, hg0]
    simp [this]
  · exact Dvd.dvd.mul_left (hgp q.2) _

/-- The paper's pencil: `F_p = 1/(1 - p(1 - f))` with `f(0) = 1`.  Its
coefficients are `p`-divisible in positive degree, which is exactly
`PDivisible`. -/
theorem pdivisible_of_pencil {p : R} {f F : R⟦X⟧}
    (hf : constantCoeff f = 1)
    (hF : F * (1 - C p * (1 - f)) = 1) :
    PDivisible p (fun n => coeff n F) := by
  refine coeff_dvd_of_inv_one_sub (g := C p * (1 - f)) ?_ ?_ hF
  · simp [hf]
  · intro m
    rw [coeff_mul]
    refine Finset.dvd_sum fun q hq => ?_
    rcases Nat.eq_zero_or_pos q.1 with h1 | h1
    · rw [h1]
      exact Dvd.dvd.mul_right (by simp) _
    · have : coeff q.1 (C p) = 0 := by
        rw [coeff_C]; exact ite_eq_right (by omega)
      simp [this]

/-- The exactness of the division by `p ^ k`, with no hypothesis beyond the
defining relation of the pencil: if `f(0) = 1` and `F` is the inverse of
`1 - p(1 - f)`, then `p ^ k` divides the dual staircase determinant
`eq:dualJT-main` for every `n ≥ k`.

This is `pencilDual_det_dvd` with its `PDivisible` hypothesis discharged, so
`P_{n,k} = 𝒟_{n,k} / p^k` of `eq:Pnk` is defined on every stratum — the
identically vanishing ones included — unconditionally. -/
theorem pencilDual_det_dvd_of_pencil {p : R} {f F : R⟦X⟧}
    (hf : constantCoeff f = 1)
    (hF : F * (1 - C p * (1 - f)) = 1) (n k : ℕ) (hnk : k ≤ n) :
    p ^ k ∣ (pencilDual (fun m => coeff m F) n k).det :=
  pencilDual_det_dvd (pdivisible_of_pencil hf hF) n k hnk

end EdreiClass
