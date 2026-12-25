/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Coefficient.LagTests
import SkewExistenceAyb.Signal2.Units

/-!
# Integrality against a first difference

`shields-2026-skew-existence-ayb.tex`, `subsec:last-visible`, `subsec:centered-transfer`,
`subsec:equal-head`.  Three places conclude from the same fact: `Q α_s` is a first difference,
hence a unit at every rational prime, while `d α_s` (or a multiple of it) is integral and
`0 < d < Q`.  That is impossible.
-/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Coefficient SkewExistenceAyb.Signal2 SkewGluing
  MvPolynomial SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.RowCap
open SkewCoframeRigidity.LastCut

/-- A rational number integral at every prime, as a constant of the free-letter field, is an
integer. -/
theorem den_eq_one_of_gaussIntegral {q : ℚ} (hq : GaussIntegral (algebraMap ℚ HField q)) :
    q.den = 1 := by
  obtain ⟨n, d, hd, e⟩ := hq
  have hr : algebraMap ℚ HField q * (algebraMap ℚ HField q.den) = algebraMap ℚ HField q.num := by
    rw [← map_mul]
    exact congrArg _ (Rat.mul_den_eq_num q)
  have key : (q.den : Base.CompleteRing) * n = (q.num : Base.CompleteRing) * d := by
    apply integerLift_injective
    apply toFrac_injective
    have cn : toFrac (integerLift (q.den : Base.CompleteRing)) = algebraMap ℚ HField q.den := by
      simp only [map_natCast]
    have cz : toFrac (integerLift (q.num : Base.CompleteRing)) = algebraMap ℚ HField q.num := by
      simp only [map_intCast]
    simp only [map_mul]
    rw [cn, cz, ← e, ← hr]
    ring
  by_contra den
  obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd den
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have z : (q.den : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  have nz : (q.num : ZMod ℓ) ≠ 0 := by
    intro c
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at c
    have : ℓ ∣ q.num.natAbs := Int.natCast_dvd.1 c
    have := Nat.dvd_gcd this hdvd
    rw [q.reduced, Nat.dvd_one] at this
    exact hℓ.ne_one this
  have := congrArg (MvPolynomial.map (Int.castRingHom (ZMod ℓ))) key
  rw [map_mul, map_mul, map_natCast, map_intCast,
    ← map_natCast (C : ZMod ℓ →+* MvPolynomial ℕ+ (ZMod ℓ)) q.den,
    ← map_intCast (C : ZMod ℓ →+* MvPolynomial ℕ+ (ZMod ℓ)) q.num, z, map_zero, zero_mul] at this
  rcases mul_eq_zero.1 this.symm with c | c
  · exact nz (C_eq_zero.1 c)
  · exact hd ℓ hℓ c

/-- A proper fraction `k / Q` times a unit at every prime is not integral. -/
theorem not_gaussIntegral_fraction {k Q : ℕ} (k0 : 0 < k) (kQ : k < Q) {u : HField}
    (hu : GaussUnit u) : ¬GaussIntegral (((k : HField) / Q) * u) := by
  intro c
  have int := GaussIntegral.of_mul_unit hu c
  have e : ((k : HField) / Q) = algebraMap ℚ HField ((k : ℚ) / Q) := by
    rw [map_div₀, map_natCast, map_natCast]
  rw [e] at int
  have den := den_eq_one_of_gaussIntegral int
  have Q0 : (Q : ℚ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have eq : (((k : ℚ) / Q).num : ℚ) = (k : ℚ) / Q := Rat.coe_int_num_of_den_eq_one den
  set z := ((k : ℚ) / Q).num
  have h1 : (z : ℚ) * Q = k := by rw [eq, div_mul_cancel₀ _ Q0]
  have h2 : z * (Q : ℤ) = k := by exact_mod_cast h1
  have h3 : (Q : ℤ) ∣ k := ⟨z, by rw [← h2, mul_comm]⟩
  have := Nat.le_of_dvd k0 (by exact_mod_cast h3)
  omega

/-- **The scalar switch** (`subsec:last-visible`; also the last step of `subsec:equal-head`):
if `d α` is integral, `Q α` is zero or a first difference, and `0 < d < Q`, then `α = 0`. -/
theorem alpha_eq_zero {d Q : ℕ} (d0 : 0 < d) (dQ : d < Q) {α : HField}
    (int : GaussIntegral ((d : HField) * α))
    (unit : (Q : HField) * α ≠ 0 → GaussUnit ((Q : HField) * α)) : α = 0 := by
  by_contra a
  have Q0 : (Q : HField) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine not_gaussIntegral_fraction d0 dQ (unit (mul_ne_zero Q0 a)) ?_
  rwa [← mul_assoc, div_mul_cancel₀ _ Q0]

/-- **The literal center** (`subsec:centered-transfer`): the relation `R[K+s] = -K α R[K]` is
impossible when `R[K+s]` is integral, `Q α` and `R[K]` are first differences and `0 < K < Q`. -/
theorem literal_center_false {K Q : ℕ} (K0 : 0 < K) (KQ : K < Q) {α r c : HField}
    (hr : GaussIntegral r) (hα : GaussUnit ((Q : HField) * α)) (hc : GaussUnit c)
    (e : r = -((K : HField) * α * c)) : False := by
  have Q0 : (Q : HField) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine not_gaussIntegral_fraction K0 KQ (gaussUnit_mul hα hc) ?_
  have : ((K : HField) / Q) * ((Q : HField) * α * c) = -r := by
    rw [e, neg_neg, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ Q0]
  rw [this]
  exact hr.neg

end SkewExistenceAyb.OneShort
