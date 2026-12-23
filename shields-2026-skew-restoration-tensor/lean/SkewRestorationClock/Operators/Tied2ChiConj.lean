/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2ChiConj.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2Omega
import SkewRestorationClock.Operators.Tied2Rows

/-!
# Equal terminal Schur complements pass to the conjugates

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): the conjugate readings of the leading components.

`chi_conj_eq_of_chi_eq`: if two profiles of span `d` have the same terminal Schur complement
`s / ∂_{h_d} s`, so do their conjugates.  The identity `s ∂_{h_d} s' = s' ∂_{h_d} s` is transported by the
involution `ι`, and `∂_{h_d} (ι s) = (-1)^{d-1} ι (∂_{h_d} s)` (`pderiv_involution`) because `s` involves
only the letters up to `h_d` (`schur_mem_leD`).  No irreducibility or association of the two Schur
functions is used.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **Equal terminal Schur complements of two profiles give equal ones of the conjugates.** -/
theorem chi_conj_eq_of_chi_eq {n n' d : ℕ} (P : Profile n) (P' : Profile n') (hd0 : 0 < d)
    (hs : Prof.span P = d) (hs' : Prof.span P' = d)
    (hq : Prof.span (conjProfile P) = d) (hq' : Prof.span (conjProfile P') = d)
    (h : coeff d (valueV d (hs ▸ Prof.properPaddedInverse P) jtSeries) =
      coeff d (valueV d (hs' ▸ Prof.properPaddedInverse P') jtSeries)) :
    coeff d (valueV d (hq ▸ Prof.properPaddedInverse (conjProfile P)) jtSeries) =
      coeff d (valueV d (hq' ▸ Prof.properPaddedInverse (conjProfile P')) jtSeries) := by
  have nz := chi_ne_zero P hd0 hs
  have nz' := chi_ne_zero P' hd0 hs'
  have nzc := chi_ne_zero (conjProfile P) hd0 hq
  have nzc' := chi_ne_zero (conjProfile P') hd0 hq'
  rw [chi_value_window P hs hd0] at h nz
  rw [chi_value_window P' hs' hd0] at h nz'
  rw [chi_value_window (conjProfile P) hq hd0] at nzc ⊢
  rw [chi_value_window (conjProfile P') hq' hd0] at nzc' ⊢
  let D : ℕ+ := ⟨d, hd0⟩
  change algebraMap Lambda LambdaField P.schur /
      algebraMap Lambda LambdaField (MvPolynomial.pderiv (σ := ℕ+) D P.schur) =
    algebraMap Lambda LambdaField P'.schur /
      algebraMap Lambda LambdaField (MvPolynomial.pderiv (σ := ℕ+) D P'.schur) at h
  change algebraMap Lambda LambdaField P.schur /
      algebraMap Lambda LambdaField (MvPolynomial.pderiv (σ := ℕ+) D P.schur) ≠ 0 at nz
  change algebraMap Lambda LambdaField P'.schur /
      algebraMap Lambda LambdaField (MvPolynomial.pderiv (σ := ℕ+) D P'.schur) ≠ 0 at nz'
  change algebraMap Lambda LambdaField (conjProfile P).schur /
      algebraMap Lambda LambdaField (MvPolynomial.pderiv (σ := ℕ+) D (conjProfile P).schur) ≠ 0 at nzc
  change algebraMap Lambda LambdaField (conjProfile P').schur /
      algebraMap Lambda LambdaField (MvPolynomial.pderiv (σ := ℕ+) D (conjProfile P').schur) ≠ 0 at nzc'
  change algebraMap Lambda LambdaField (conjProfile P).schur /
      algebraMap Lambda LambdaField (MvPolynomial.pderiv (σ := ℕ+) D (conjProfile P).schur) =
    algebraMap Lambda LambdaField (conjProfile P').schur /
      algebraMap Lambda LambdaField (MvPolynomial.pderiv (σ := ℕ+) D (conjProfile P').schur)
  have hA : ∀ x : Lambda, algebraMap Lambda LambdaField x = 0 → x = 0 := fun x hx =>
    (map_eq_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).mp hx
  have hdn : algebraMap Lambda LambdaField (MvPolynomial.pderiv (σ := ℕ+) D P.schur) ≠ 0 := fun h0 => by
    rw [h0, div_zero] at nz; exact nz rfl
  have hdn' : algebraMap Lambda LambdaField (MvPolynomial.pderiv (σ := ℕ+) D P'.schur) ≠ 0 := fun h0 => by
    rw [h0, div_zero] at nz'; exact nz' rfl
  have hdc : algebraMap Lambda LambdaField (MvPolynomial.pderiv (σ := ℕ+) D (conjProfile P).schur) ≠ 0 :=
    fun h0 => by rw [h0, div_zero] at nzc; exact nzc rfl
  have hdc' : algebraMap Lambda LambdaField (MvPolynomial.pderiv (σ := ℕ+) D (conjProfile P').schur) ≠ 0 :=
    fun h0 => by rw [h0, div_zero] at nzc'; exact nzc' rfl
  rw [div_eq_div_iff hdn hdn'] at h
  rw [div_eq_div_iff hdc hdc']
  have h1 : P.schur * MvPolynomial.pderiv (σ := ℕ+) D P'.schur = P'.schur * MvPolynomial.pderiv (σ := ℕ+) D P.schur := by
    apply IsFractionRing.injective Lambda LambdaField
    simpa using h
  have hmem : P.schur ∈ MvPolynomial.supported ℚ (LeD d) := by
    have := schur_mem_leD P; rwa [hs] at this
  have hmem' : P'.schur ∈ MvPolynomial.supported ℚ (LeD d) := by
    have := schur_mem_leD P'; rwa [hs'] at this
  have hP := pderiv_involution D (show P.schur ∈ MvPolynomial.supported ℚ (LeD (D : ℕ)) from hmem)
  have hP' := pderiv_involution D (show P'.schur ∈ MvPolynomial.supported ℚ (LeD (D : ℕ)) from hmem')
  have h2 := congrArg schurInvolution h1
  simp only [map_mul] at h2
  have key : (conjProfile P).schur * MvPolynomial.pderiv (σ := ℕ+) D (conjProfile P').schur =
      (conjProfile P').schur * MvPolynomial.pderiv (σ := ℕ+) D (conjProfile P).schur := by
    rw [conjProfile_schur, conjProfile_schur, hP, hP']
    linear_combination ((-1 : Lambda) ^ ((D : ℕ) - 1)) * h2
  rw [← map_mul, ← map_mul, key]

end SkewRestorationClock.Operators
