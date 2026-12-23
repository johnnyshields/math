/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Packets.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.Colors
import SkewRestorationClock.Domino.Cyclotomic
import SkewRestorationClock.Domino.OrderOfSums

/-!
# The color packets and the leading orders, unconditionally

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The upper diagonals») and «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:leading`).

Over the fraction field of `ℚ[σ]` (the field of the letters) the vanishing of `P(ζ^u)` depends only
on `gcd(u, p)` (`aeval_pow_eq_zero_iff_of_gcd_letters`), and for the color data of the leading
levels
`q ∣ m₀` (`blueOrder_dvd`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Polynomial

/-- **Packets over the field of the letters.**  Over `K = Frac(ℚ[σ])`, for `P ∈ K[X]` and `ζ` a
primitive `p`-th root of unity in an extension of `K`, the vanishing of `P(ζ^u)` depends only on
`gcd(u, p)`. -/
theorem aeval_pow_eq_zero_iff_of_gcd_letters {σ : Type*} {L : Type*} [Field L]
    [Algebra (FractionRing (MvPolynomial σ ℚ)) L] {ζ : L} {p : ℕ} (hp : 0 < p)
    (hζ : IsPrimitiveRoot ζ p) (P : (FractionRing (MvPolynomial σ ℚ))[X]) {u u' : ℕ}
    (h : Nat.gcd u p = Nat.gcd u' p) : aeval (ζ ^ u) P = 0 ↔ aeval (ζ ^ u') P = 0 :=
  aeval_pow_eq_zero_iff_of_gcd hp hζ
    (fun d hd => cyclotomic_irreducible_fractionRing σ (Nat.pos_of_dvd_of_pos hd hp)) P h

/-- **`q ∣ m₀`** of `lem:leading`. -/
theorem blueOrder_dvd {p : ℕ} [NeZero p] (cd : ColorData p) {m₀ : ℕ}
    (hm₀ : ∃ x ∈ cd.red, addOrderOf x = m₀ ∧ ∀ y ∈ cd.red ∪ cd.blue, addOrderOf y ≤ m₀) :
    blueOrder cd ∣ m₀ :=
  blueOrder_dvd_of_orderOfSums (orderOfSumsStatement p) cd hm₀

end SkewRestorationClock.Domino
