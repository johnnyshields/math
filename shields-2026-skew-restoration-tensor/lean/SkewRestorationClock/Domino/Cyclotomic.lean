/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Cyclotomic.lean (spanning ribbon head inclusions)
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Irreducibility of the cyclotomic polynomials over the field of the letters

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The upper diagonals»: "by cyclotomic conjugation over the rational function field").

The base field of the paper is the fraction field `K` of `Λ = ℚ[h₁, h₂, …]`, a polynomial ring over
`ℚ` in countably many letters.  For every `d > 0` the cyclotomic polynomial `Φ_d` is irreducible
over `K` (`cyclotomic_irreducible_fractionRing`).  The proof: `Φ_d` is monic, so by Gauss's lemma
it is irreducible over `K` as soon as it is irreducible over the integrally closed domain
`MvPolynomial σ ℚ`; a factorization into monic factors there specializes under the constant
coefficient map to a factorization into monic factors of the same degrees over `ℚ`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Polynomial

variable (σ : Type*)

/-- `Φ_d` is irreducible over the polynomial ring `ℚ[σ]`. -/
theorem cyclotomic_irreducible_mvPolynomial {d : ℕ} (hd : 0 < d) :
    Irreducible (cyclotomic d (MvPolynomial σ ℚ)) := by
  have hmon : (cyclotomic d (MvPolynomial σ ℚ)).Monic := cyclotomic.monic d _
  have hQ := cyclotomic.irreducible_rat hd
  let φ : MvPolynomial σ ℚ →+* ℚ := MvPolynomial.constantCoeff
  have hmap : (cyclotomic d (MvPolynomial σ ℚ)).map φ = cyclotomic d ℚ := map_cyclotomic d φ
  rw [hmon.irreducible_iff_natDegree]
  refine ⟨?_, ?_⟩
  · intro h1
    rw [h1, Polynomial.map_one] at hmap
    rw [← hmap] at hQ
    exact hQ.not_isUnit isUnit_one
  · intro f g hf hg hfg
    have h2 : f.map φ * g.map φ = cyclotomic d ℚ := by
      rw [← Polynomial.map_mul, hfg, hmap]
    rcases hQ.isUnit_or_isUnit h2.symm with h | h
    · left
      rw [← hf.natDegree_map φ]
      exact natDegree_eq_zero_of_isUnit h
    · right
      rw [← hg.natDegree_map φ]
      exact natDegree_eq_zero_of_isUnit h

/-- **`Φ_d` is irreducible over the fraction field of `ℚ[σ]`** (the field of the letters, for
`σ` the positive integers). -/
theorem cyclotomic_irreducible_fractionRing {d : ℕ} (hd : 0 < d) :
    Irreducible (cyclotomic d (FractionRing (MvPolynomial σ ℚ))) := by
  have h := cyclotomic_irreducible_mvPolynomial σ hd
  have hm := (cyclotomic.monic d (MvPolynomial σ ℚ)).irreducible_iff_irreducible_map_fraction_map
    (K := FractionRing (MvPolynomial σ ℚ))
  rw [map_cyclotomic] at hm
  exact hm.mp h

end SkewRestorationClock.Domino
