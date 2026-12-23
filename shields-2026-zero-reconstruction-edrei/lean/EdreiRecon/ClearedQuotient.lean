/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.DualJacobiTrudi
import EdreiRecon.ReversedPolynomial

/-!
# The two cleared forms of `eq:Pnk`, over any commutative ring

Formalizes the identification `Π^μ_{n,k} = P_{n,k}` of `eq:Pi-mu` against `eq:Pnk` with no
hypothesis on the spectral parameter and none on the coefficient ring.

`DualJacobiTrudi.pencilQuotient_eq_normP` proves it wherever `p` is cancellable, by canceling
the `p^k` that both sides are the determinant divided by.  That is every use in this
development, but it is not the identity itself, and the gap is real: canceling `p^k` from
`p^k A = p^k B` needs `p` regular, which `ℤ/4` at `p = 2` does not give.

Two steps close it.

* `pencilQuotient_eq_normP_of_isLeftRegular` weakens `[NoZeroDivisors R]` together with
  `p ≠ 0` to the one thing the cancellation actually consumes: `IsLeftRegular p`.  This is
  already strictly more general, and it is what makes the second step possible.
* **`X` is regular in `R[X]` for every commutative ring `R`** (`isLeftRegular_X`), whether or
  not `R` has zero divisors — if `X · a = X · b` then `a` and `b` agree in every coefficient.
  So the identity holds over `R[X]` at `p = X`, and specializing by `Polynomial.eval p` carries
  it to an arbitrary `p` in an arbitrary `R`.

Specialization needs both sides to commute with a ring hom, which they do for different
reasons.  `pencilQuotient` is a determinant of entries read off the coefficient sequence, so
`RingHom.map_det` does it.  `normP` is a determinant of `redB` values, and `redB` is defined
through the *inverse* of the pencil denominator, which no `map` lemma covers directly; what
carries it is `Reflection.redB_eq_sum`, which rewrites `redB` as the honest finite sum
`Σ_{ℓ<n} p^ℓ [t^n]h^{ℓ+1}`.  Nothing is inverted in that expression, so it maps termwise.

Sorry-free.
-/

open PowerSeries

namespace EdreiRecon

/-! ## `X` is regular in `R[X]` -/

section Regular

variable {R : Type*} [CommRing R]

/-- **`X` is a nonzerodivisor in `R[X]` over any commutative ring**, zero divisors in `R`
notwithstanding: `coeff (n+1) (X * a) = coeff n a` reads `a` off `X * a`. -/
theorem isLeftRegular_X : IsLeftRegular (Polynomial.X : Polynomial R) := by
  intro a b hab
  refine Polynomial.ext fun n => ?_
  have h := congrArg (fun q : Polynomial R => q.coeff (n + 1)) hab
  simpa only [Polynomial.coeff_X_mul] using h

end Regular

/-! ## Both sides commute with a ring hom -/

section Specialize

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

theorem extendZ_map (a : ℕ → R) (m : ℤ) : extendZ (fun j => f (a j)) m = f (extendZ a m) := by
  rw [extendZ, extendZ]
  by_cases h : m < 0
  · rw [ite_eq_left h, ite_eq_left h, map_zero]
  · rw [ite_eq_right h, ite_eq_right h]

theorem hSeries_map (a : ℕ → R) : hSeries (fun j => f (a j)) = PowerSeries.map f (hSeries a) := by
  refine PowerSeries.ext fun j => ?_
  rw [coeff_hSeries, PowerSeries.coeff_map, coeff_hSeries]
  by_cases h : j = 0
  · rw [ite_eq_left h, ite_eq_left h, map_zero]
  · rw [ite_eq_right h, ite_eq_right h, map_mul, map_pow, map_neg, map_one]

/-- `redB` commutes with a ring hom.  `redB` is a coefficient of `h·F_p` with `F_p` an
inverse, so this is not a `map` lemma about inverses: `Reflection.redB_eq_sum` replaces the
inverse by the finite sum `Σ_{ℓ<n} p^ℓ [t^n]h^{ℓ+1}`, which maps termwise. -/
theorem redB_map {h : PowerSeries R} (hh : PowerSeries.constantCoeff h = 0) (p : R) (n : ℕ) :
    redB (PowerSeries.map f h) (f p) n = f (redB h p n) := by
  have hc : PowerSeries.constantCoeff (PowerSeries.map f h) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hh, map_zero]
  rw [redB_eq_sum hc (f p) n, redB_eq_sum hh p n, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hpow : PowerSeries.coeff n ((PowerSeries.map f h) ^ (l + 1))
      = f (PowerSeries.coeff n (h ^ (l + 1))) := by
    rw [← RingHom.map_pow (PowerSeries.map f) h (l + 1), PowerSeries.coeff_map]
  rw [hpow, map_mul, map_pow f p l]

theorem normP_map {h : PowerSeries R} (hh : PowerSeries.constantCoeff h = 0) (p : R) (n k : ℕ) :
    normP (PowerSeries.map f h) (f p) n k = f (normP h p n k) := by
  rw [normP, normP, f.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    redB_map f hh p]

theorem pencilQuotient_map (a : ℕ → R) (n k : ℕ) (p : R) :
    pencilQuotient (extendZ fun j => f (a j)) n k (f p)
      = f (pencilQuotient (extendZ a) n k p) := by
  rw [pencilQuotient, pencilQuotient, f.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, pencilReduced_apply, pencilReduced_apply]
  by_cases hj : (j : ℕ) + k < n
  · rw [ite_eq_left hj, ite_eq_left hj, pencil_apply, pencil_apply, map_add, map_mul, map_mul,
      map_sub, map_one, extendZ_map]
    by_cases hij : (i : ℕ) = (j : ℕ) + k
    · rw [ite_eq_left hij, ite_eq_left hij, map_one]
    · rw [ite_eq_right hij, ite_eq_right hij, map_zero]
  · rw [ite_eq_right hj, ite_eq_right hj, momentToeplitz_apply, momentToeplitz_apply, extendZ_map]

end Specialize

/-! ## The identity -/

section Identity

variable {R : Type*} [CommRing R]

/-- **`Π^μ_{n,k} = P_{n,k}` wherever the spectral parameter is regular.**  This is
`DualJacobiTrudi.pencilQuotient_eq_normP` with `[NoZeroDivisors R]` and `p ≠ 0` weakened to
the one fact the cancellation consumes. -/
theorem pencilQuotient_eq_normP_of_isLeftRegular {p : R} (hp : IsLeftRegular p) (d : ℕ → R)
    {k n : ℕ} (hd0 : d 0 = 1) (hkn : k ≤ n) :
    pencilQuotient (extendZ d) n k p = normP (hSeries d) p n k := by
  refine hp.pow k (show p ^ k * _ = p ^ k * _ from ?_)
  rw [← det_pencil (extendZ d) hkn p, det_pencil_eq_staircaseMinor p d hd0,
    staircaseMinor_eq_staircase p d hkn, staircase_eq_normP (constantCoeff_hSeries d) p hkn]

/-- **`Π^μ_{n,k} = P_{n,k}` over any commutative ring, at any spectral parameter.**

The two cleared forms of `eq:Pnk` — `MomentToeplitz.pencilReduced`, which rescales the last
`k` columns, and `Reflection.normP`, which rebuilds the `k × k` determinant from `B_m/p` — are
the same element with no hypothesis at all.

Proved by universal coefficients rather than by canceling `p^k`: the identity holds over
`R[X]` at `p = X` because `X` is regular there whatever `R` is (`isLeftRegular_X`), and
`Polynomial.eval p` carries it down, both sides commuting with the evaluation hom
(`pencilQuotient_map`, `normP_map`). -/
theorem pencilQuotient_eq_normP' (p : R) (d : ℕ → R) {k n : ℕ} (hd0 : d 0 = 1) (hkn : k ≤ n) :
    pencilQuotient (extendZ d) n k p = normP (hSeries d) p n k := by
  -- the identity over `R[X]` at `p = X`, where `X` is regular for free
  have hgen : pencilQuotient (extendZ fun j => Polynomial.C (d j)) n k (Polynomial.X : Polynomial R)
      = normP (hSeries fun j => Polynomial.C (d j)) (Polynomial.X : Polynomial R) n k :=
    pencilQuotient_eq_normP_of_isLeftRegular isLeftRegular_X _
      (by rw [hd0, map_one]) hkn
  -- specialize `X ↦ p`
  set ev : Polynomial R →+* R := Polynomial.evalRingHom p with hev
  have hC : ∀ j, ev (Polynomial.C (d j)) = d j := fun j => by
    rw [hev, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  have hX : ev (Polynomial.X : Polynomial R) = p := by
    rw [hev, Polynomial.coe_evalRingHom, Polynomial.eval_X]
  have hL := pencilQuotient_map ev (fun j => Polynomial.C (d j)) n k (Polynomial.X : Polynomial R)
  have hR := normP_map ev (hh := constantCoeff_hSeries fun j => Polynomial.C (d j))
    (Polynomial.X : Polynomial R) n k
  rw [hX] at hL hR
  rw [funext hC] at hL
  rw [hL, hgen, ← hR, ← hSeries_map ev fun j => Polynomial.C (d j), funext hC]

end Identity

end EdreiRecon
