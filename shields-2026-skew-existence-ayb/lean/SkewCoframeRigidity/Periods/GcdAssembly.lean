/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/GcdAssembly.lean (the cited common cut window of the coframe paper)
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The monic gcd of a family with first member `c (T^q - 1)`

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The periods measured by strict row
replacements» (`thm:periodic-gcd`, the gcd formula).

Let `R = ℚ[σ]` be a polynomial ring over `ℚ` and `F` its fraction field.  Cyclotomic polynomials
stay irreducible over `F`.  For a family `D_t ∈ R[T]` whose member at `q` is `c (T^q - 1)` with
`c ≠ 0`, and whose common cyclotomic divisors `Φ_e` are exactly those with `e ∣ g`, `g ∣ q`, the
polynomial `T^g - 1` is a greatest common divisor in `F[T]`.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open Polynomial

variable {σ : Type*}

/-- Cyclotomic polynomials are irreducible over a polynomial ring over `ℚ`. -/
theorem irreducible_cyclotomic_mv {e : ℕ} (he : 0 < e) :
    Irreducible (cyclotomic e (MvPolynomial σ ℚ)) := by
  have hm : (cyclotomic e (MvPolynomial σ ℚ)).Monic := cyclotomic.monic _ _
  have hirr := cyclotomic.irreducible_rat he
  have hmq : (cyclotomic e ℚ).Monic := cyclotomic.monic _ _
  rw [hm.irreducible_iff_natDegree]
  rw [hmq.irreducible_iff_natDegree] at hirr
  obtain ⟨h1, h2⟩ := hirr
  refine ⟨fun h => h1 ?_, fun f g hf hg hfg => ?_⟩
  · have := congrArg (Polynomial.map (MvPolynomial.constantCoeff : MvPolynomial σ ℚ →+* ℚ)) h
    simpa [map_cyclotomic] using this
  · have := congrArg (Polynomial.map (MvPolynomial.constantCoeff : MvPolynomial σ ℚ →+* ℚ)) hfg
    rw [Polynomial.map_mul, map_cyclotomic] at this
    have := h2 _ _ (hf.map _) (hg.map _) this
    simpa [hf.natDegree_map, hg.natDegree_map] using this

/-- Cyclotomic polynomials are irreducible over the fraction field of a polynomial ring over
`ℚ`. -/
theorem irreducible_cyclotomic_frac {e : ℕ} (he : 0 < e) (F : Type*) [Field F]
    [Algebra (MvPolynomial σ ℚ) F] [IsFractionRing (MvPolynomial σ ℚ) F] :
    Irreducible (cyclotomic e F) := by
  have := (cyclotomic.monic e (MvPolynomial σ ℚ)).irreducible_iff_irreducible_map_fraction_map
    (K := F)
  rw [map_cyclotomic] at this
  exact this.1 (irreducible_cyclotomic_mv he)

/-- Distinct cyclotomic polynomials over `ℚ[σ]` are coprime. -/
theorem isCoprime_cyclotomic_mv {a b : ℕ} (h : a ≠ b) :
    IsCoprime (cyclotomic a (MvPolynomial σ ℚ)) (cyclotomic b (MvPolynomial σ ℚ)) := by
  have := (Polynomial.cyclotomic.isCoprime_rat h).map
    (Polynomial.mapRingHom (algebraMap ℚ (MvPolynomial σ ℚ)))
  simpa [map_cyclotomic] using this

/-- If `Φ_e ∣ P` for every `e ∣ g`, then `T^g - 1 ∣ P`. -/
theorem X_pow_sub_one_dvd_of_cyclotomic {P : (MvPolynomial σ ℚ)[X]} {g : ℕ} (hg : 0 < g)
    (hdiv : ∀ e, 0 < e → e ∣ g → cyclotomic e (MvPolynomial σ ℚ) ∣ P) :
    (X ^ g - 1 : (MvPolynomial σ ℚ)[X]) ∣ P := by
  rw [← prod_cyclotomic_eq_X_pow_sub_one hg]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro a _ b _ hab
    exact isCoprime_cyclotomic_mv hab
  · intro e he
    obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp he
    exact hdiv e (Nat.pos_of_dvd_of_pos hdvd hg) hdvd

/-- The monic gcd statement over the fraction field: `T^g - 1` divides every `D_t` and every
common divisor of the `D_t` divides `T^g - 1`. -/
theorem gcd_cyclotomic_family {F : Type*} [Field F] [Algebra (MvPolynomial σ ℚ) F]
    [IsFractionRing (MvPolynomial σ ℚ) F]
    (D : ℕ → (MvPolynomial σ ℚ)[X]) (M q g : ℕ) (c : MvPolynomial σ ℚ) (hc : c ≠ 0)
    (hg : 0 < g) (hgq : g ∣ q) (hq : 0 < q) (hqM : q < M)
    (hDq : D q = C c * (X ^ q - 1))
    (hdiv : ∀ e, 0 < e → ((∀ t < M, cyclotomic e (MvPolynomial σ ℚ) ∣ D t) ↔ e ∣ g)) :
    (∀ t < M, (X ^ g - 1 : F[X]) ∣ (D t).map (algebraMap (MvPolynomial σ ℚ) F)) ∧
    ∀ p : F[X], (∀ t < M, p ∣ (D t).map (algebraMap (MvPolynomial σ ℚ) F)) → p ∣ X ^ g - 1 := by
  have hinj : Function.Injective (algebraMap (MvPolynomial σ ℚ) F) :=
    IsFractionRing.injective _ _
  constructor
  · intro t ht
    have := X_pow_sub_one_dvd_of_cyclotomic (P := D t) hg
      (fun e he heg => (hdiv e he).2 heg t ht)
    simpa using Polynomial.map_dvd (algebraMap (MvPolynomial σ ℚ) F) this
  · intro p hp
    have hpq : p ∣ (X ^ q - 1 : F[X]) := by
      have h1 := hp q hqM
      rw [hDq] at h1
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one] at h1
      have hu : IsUnit (C (algebraMap (MvPolynomial σ ℚ) F c)) :=
        Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ hinj).2 hc))
      exact (hu.dvd_mul_left).1 h1
    have hsplit : (X ^ q - 1 : F[X]) = (X ^ g - 1) *
        ∏ e ∈ q.divisors \ g.divisors, cyclotomic e F := by
      have h1 := prod_cyclotomic_eq_X_pow_sub_one hq F
      have h2 := prod_cyclotomic_eq_X_pow_sub_one hg F
      rw [← h1, ← h2, mul_comm]
      exact (Finset.prod_sdiff (Nat.divisors_subset_of_dvd hq.ne' hgq)).symm
    have hcop : IsCoprime p (∏ e ∈ q.divisors \ g.divisors, cyclotomic e F) := by
      refine IsCoprime.prod_right fun e he => ?_
      obtain ⟨heq, heg⟩ := Finset.mem_sdiff.mp he
      have hepos : 0 < e := Nat.pos_of_mem_divisors heq
      have hirr := irreducible_cyclotomic_frac (σ := σ) hepos F
      have hnd : ¬ cyclotomic e F ∣ p := by
        intro hdvd
        apply heg
        rw [Nat.mem_divisors]
        refine ⟨((hdiv e hepos).1 fun t ht => ?_), hg.ne'⟩
        have h3 : cyclotomic e F ∣ (D t).map (algebraMap (MvPolynomial σ ℚ) F) :=
          hdvd.trans (hp t ht)
        rw [← map_cyclotomic e (algebraMap (MvPolynomial σ ℚ) F)] at h3
        exact (Polynomial.map_dvd_map _ hinj (cyclotomic.monic e _)).1 h3
      exact ((hirr.coprime_iff_not_dvd.2 hnd).symm)
    rw [hsplit] at hpq
    exact hcop.dvd_of_dvd_mul_right hpq

end SkewCoframeRigidity.Periods
