-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/FullImageAlgebra.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/FullImageAlgebra.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/FullImageAlgebra.lean (spanning ribbon head inclusions)
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The divisibility step of the full coarse image

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`).

In a unique factorization domain, suppose `p * x = r * e * g` with `p`, `g` relatively prime and
`e` irreducible dividing neither `x` nor `r`.  Then `e ∣ p`, and writing `p = e * c`, the cofactor
`c` divides `r` and `g` divides `x`.  In the application `p = Φ_η(P)`, `g = Φ_η(G)`,
`x = X_s`, `r = R_{<q}` and `e = s_E`: the image of the reduced numerator is a divisor of the
low factor times `s_E`.

Sorry-free.
-/

namespace SkewRibbonPeriod

section Algebra

variable {S : Type*} [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S]

/-- **The divisibility step.**  From `p x = r e g` with `p`, `g` relatively prime and the prime `e`
not dividing `x`: `e ∣ p`, and `p = e c` with `c ∣ r` and `g ∣ x`. -/
theorem cofactor_of_ratio {p g x r e : S} (hr : r ≠ 0) (he : Prime e) (hpg : IsRelPrime p g)
    (hx : ¬ e ∣ x) (h : p * x = r * e * g) :
    ∃ c : S, p = e * c ∧ c ∣ r ∧ g ∣ x := by
  have hep : e ∣ p := by
    have : e ∣ p * x := ⟨r * g, by rw [h]; ring⟩
    exact (he.dvd_or_dvd this).resolve_right hx
  obtain ⟨c, hc⟩ := hep
  have h2 : c * x = r * g := by
    have he0 : e ≠ 0 := he.ne_zero
    apply mul_left_cancel₀ he0
    rw [hc] at h
    linear_combination h
  have hcg : IsRelPrime c g := fun d hdc hdg => hpg (hc ▸ Dvd.dvd.mul_left hdc e) hdg
  have hgx : g ∣ x := by
    have : g ∣ c * x := ⟨r, by linear_combination h2⟩
    exact (hcg.symm).dvd_of_dvd_mul_left this
  refine ⟨c, hc, ?_, hgx⟩
  have : c ∣ r * g := ⟨x, by linear_combination -h2⟩
  exact hcg.dvd_of_dvd_mul_right this

end Algebra

end SkewRibbonPeriod
