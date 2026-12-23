-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/FullImageCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/FullImageCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/FullImageCore.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.PivotLow

/-!
# The full image from a terminal ratio identity

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`), the
derivation of `eq:full-source-image` from `eq:ratio-readout`, for any fine mark and either kind of
source.

Let `η` be a legal fine mark of period `q`, `Φ = Φ_η` its row map, and `P`, `G` relatively prime
with `Φ(G) ≠ 0` and `x Φ(P) = r e Φ(G)`, where `e` is a prime of top pivot `h_{Rq+u}` and degree one
there, `e ∤ x`, and `r ≠ 0` lies below `q`.  Then `Φ(P) = e c` with `c ≠ 0` below `q`, and `P` is
irreducible, of degree one in `h_R` and free of every larger generator.  The common divisor of
`Φ(P)` and `Φ(G)` is pivot-free, the remaining factor divides `r`, and `cofactor_low` lowers the
pivot-free cofactor below `q`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- The fine row map as a triangular pivot substitution with low coefficients. -/
theorem compositionMap_pivot_form {η : MarkedInner} (hη : η.IsLegal) :
    ∃ c d : ℕ+ → Lambda, (∀ j, c j ≠ 0) ∧
      (∀ j, c j ∈ supported ℚ {k : ℕ+ | (k : ℕ) < periodPNat η hη}) ∧
      (∀ j, d j ∈ supported ℚ {k : ℕ+ | k < pv (periodPNat η hη) η.width j}) ∧
      ∀ F : Lambda, compositionMap η F =
        aeval (fun j => c j * X (pv (periodPNat η hη) η.width j) + d j) F := by
  have hfresh := fresh_pivot_coefficient hη
  choose c d x hx hΦ hc0 hcl hdl using hfresh
  have hxpv : ∀ j, x j = pv (periodPNat η hη) η.width j := fun j =>
    PNat.eq (by simp [pv_coe, periodPNat_coe, hx j])
  refine ⟨c, d, hc0, fun j => ?_, fun j => ?_, fun F => ?_⟩
  · refine supported_mono (fun k hk => ?_) (hcl j)
    simpa [periodPNat_coe] using hk
  · refine supported_mono (fun k hk => ?_) (hdl j)
    rw [hxpv j] at hk
    exact hk
  · have h1 : compositionMap η = aeval (fun j => compositionMap η (X j)) :=
      MvPolynomial.aeval_unique (compositionMap η)
    have h2 : (fun j => compositionMap η (X j)) =
        fun j => c j * X (pv (periodPNat η hη) η.width j) + d j := by
      funext j; rw [hΦ j, hxpv j]
    rw [← h2, ← h1]

/-- **The full image from a ratio identity.** -/
theorem full_image_of_ratio {η : MarkedInner} (hη : η.IsLegal) {P G x r e : Lambda} {R : ℕ+}
    (hPG : IsRelPrime P G) (hG0 : compositionMap η G ≠ 0) (he : Prime e)
    (heR : degreeOf (pv (periodPNat η hη) η.width R) e = 1)
    (hefree : ∀ j, R < j → degreeOf (pv (periodPNat η hη) η.width j) e = 0)
    (hx : ¬ e ∣ x) (hr0 : r ≠ 0) (hrs : r ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat})
    (hid : x * compositionMap η P = r * e * compositionMap η G) :
    ∃ c : Lambda, compositionMap η P = e * c ∧ c ≠ 0 ∧
      c ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat} ∧
      P ≠ 0 ∧ degreeOf R P = 1 ∧ (∀ j, R < j → degreeOf j P = 0) ∧ Irreducible P := by
  obtain ⟨a', b', c', hrel, h1, h2⟩ := UniqueFactorizationMonoid.exists_reduced_factors'
    (compositionMap η P) (compositionMap η G) hG0
  have hc0 : c' ≠ 0 := left_ne_zero_of_mul (h2 ▸ hG0)
  have hcfree : ∀ j, c'.degreeOf (pv (periodPNat η hη) η.width j) = 0 := fun j =>
    image_common_divisor_pivot_free hη hPG ⟨a', h1.symm⟩ ⟨b', h2.symm⟩ j
  have hab : a' * x = r * e * b' := by
    apply mul_left_cancel₀ hc0
    rw [← h1, ← h2] at hid
    linear_combination hid
  have hedvd : e ∣ c' * a' := by
    have hd : e ∣ x * compositionMap η P := by
      rw [hid]; exact (dvd_mul_left _ _).mul_right _
    have := (he.dvd_or_dvd hd).resolve_left hx
    rwa [← h1] at this
  have hea : e ∣ a' := by
    rcases he.dvd_or_dvd hedvd with h | h
    · exfalso
      obtain ⟨m, hm⟩ := h
      have hm0 : m ≠ 0 := fun h0 => hc0 (by rw [hm, h0, mul_zero])
      have := congrArg (fun f => f.degreeOf (pv (periodPNat η hη) η.width R)) hm
      simp only [degreeOf_mul_add he.ne_zero hm0, heR, hcfree] at this
      omega
    · exact h
  obtain ⟨a'', ha''⟩ := hea
  have hb0 : b' ≠ 0 := right_ne_zero_of_mul (h2 ▸ hG0)
  have ha0 : a'' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ha''
    rw [ha'', zero_mul] at hab
    exact mul_ne_zero (mul_ne_zero hr0 he.ne_zero) hb0 hab.symm
  have ha''r : a'' ∣ r := by
    have h3 : a'' * x = r * b' := by
      apply mul_left_cancel₀ he.ne_zero
      rw [ha''] at hab
      linear_combination hab
    have hrel' : IsRelPrime a'' b' := fun d hd1 hd2 =>
      hrel (hd1.trans ⟨e, by rw [ha'']; ring⟩) hd2
    exact hrel'.dvd_of_dvd_mul_right ⟨x, by rw [← h3]⟩
  have hlow : a'' ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat} :=
    mem_supported_of_dvd hr0 hrs ha''r
  have hΦ : compositionMap η P = e * (c' * a'') := by rw [← h1, ha'']; ring
  have hcf0 : c' * a'' ≠ 0 := mul_ne_zero hc0 ha0
  have hcfree' : ∀ j, (c' * a'').degreeOf (pv (periodPNat η hη) η.width j) = 0 := by
    intro j
    rw [degreeOf_mul_add hc0 ha0, hcfree j]
    have h5 := le_pv (periodPNat η hη) η.width j
    have : a''.degreeOf (pv (periodPNat η hη) η.width j) = 0 := by
      apply degreeOf_eq_zero_of_notMem_supported hlow
      simp only [Set.mem_ofPred_eq, not_lt, periodPNat_coe] at h5 ⊢
      omega
    omega
  obtain ⟨cc, dd, hcc0, hcc, hdd, hform⟩ := compositionMap_pivot_form hη
  obtain ⟨hdiag, hoff⟩ := freshPivotCoefficient hη
  have hform' : compositionMap η = aeval (fun j => compositionMap η (X j)) :=
    MvPolynomial.aeval_unique (compositionMap η)
  obtain ⟨hP0, hd1, hab', hirr⟩ := top_structure_of_image
    (y := fun j => compositionMap η (X j)) hdiag hoff he heR hefree hcf0 hcfree'
    (by rw [← hform']; exact hΦ)
  have hcl := cofactor_low hcc0 hcc hdd hP0 hcfree' (by rw [← hform]; exact hΦ)
  refine ⟨c' * a'', hΦ, hcf0, ?_, hP0, hd1, hab', hirr⟩
  refine supported_mono (fun k hk => ?_) hcl
  simpa [periodPNat_coe] using hk

end SkewRibbonPeriod
