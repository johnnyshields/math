/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring

/-!
# First changes in residue series

These are finite coefficient identities, not analytic convergence assertions.
They give the quotient and delayed coefficient rules of `eq:matched-jet` once
one knows the coefficients in the constant residue vector.
-/

namespace SkewRibbonThickening.BoundaryResponse

open PowerSeries

open scoped BigOperators

section Ring

variable {R : Type*} [CommRing R]

/-- The residue stream of the actual complete generator indices `kd+j`. -/
def residueSeries (d j : ℕ) (h : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun k => h (k * d + j)

@[simp] theorem coeff_residueSeries (d j n : ℕ) (h : ℕ → R) :
    coeff n (residueSeries d j h) = h (n * d + j) :=
  coeff_mk _ _

/-- Two series first differ in degree at least `n`, with specified degree-`n` change. -/
def FirstJet (n : ℕ) (f f' : R⟦X⟧) (u : R) : Prop :=
  ∃ tail : R⟦X⟧, f' - f = X ^ n * tail ∧ constantCoeff tail = u

namespace FirstJet

variable {n : ℕ} {f f' g g' : R⟦X⟧} {u v : R}

/-- The earlier coefficients do not change. -/
theorem coeff_eq_of_lt (h : FirstJet n f f' u) {k : ℕ} (hk : k < n) :
    coeff k f' = coeff k f := by
  obtain ⟨tail, he, _⟩ := h
  have hz := X_pow_dvd_iff.mp (show X ^ n ∣ f' - f from ⟨tail, he⟩) k hk
  rwa [map_sub, sub_eq_zero] at hz

/-- The first-jet value is the difference of the coefficients in its own degree. -/
theorem coeff_sub (h : FirstJet n f f' u) : coeff n f' - coeff n f = u := by
  obtain ⟨tail, he, ht⟩ := h
  rw [← map_sub, he, mul_comm, ← ht]
  simpa only [Nat.zero_add, coeff_zero_eq_constantCoeff_apply] using coeff_mul_X_pow tail n 0

/-- An initial interval of identical coefficients produces the first jet. -/
theorem of_coeff_eq (h : ∀ k < n, coeff k f' = coeff k f) :
    FirstJet n f f' (coeff n f' - coeff n f) := by
  have hd : X ^ n ∣ f' - f := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [map_sub, h k hk, sub_self]
  obtain ⟨tail, ht⟩ := hd
  have hj : FirstJet n f f' (constantCoeff tail) := ⟨tail, ht, rfl⟩
  rw [← hj.coeff_sub] at hj
  exact hj

/-- Perturbing index `nd+j` changes the residue stream only at degree `n` or later. -/
theorem residue (d j n : ℕ) (h h' : ℕ → R)
    (he : ∀ k < n, h' (k * d + j) = h (k * d + j)) :
    FirstJet n (residueSeries d j h) (residueSeries d j h')
      (h' (n * d + j) - h (n * d + j)) := by
  simpa only [coeff_residueSeries] using
    (of_coeff_eq (f := residueSeries d j h) (f' := residueSeries d j h')
      (fun k hk => by simpa only [coeff_residueSeries] using he k hk))

/-- Constant series contribute no jet under a perturbation. -/
theorem refl (f : R⟦X⟧) : FirstJet n f f 0 :=
  ⟨0, by simp, by simp⟩

/-- Addition preserves first changes. -/
theorem add (hf : FirstJet n f f' u) (hg : FirstJet n g g' v) :
    FirstJet n (f + g) (f' + g') (u + v) := by
  obtain ⟨p, hp, hpc⟩ := hf
  obtain ⟨q, hq, hqc⟩ := hg
  refine ⟨p + q, ?_, by simp [hpc, hqc]⟩
  calc
    (f' + g') - (f + g) = (f' - f) + (g' - g) := by ring
    _ = X ^ n * (p + q) := by rw [hp, hq, mul_add]

/-- The product rule at the unperturbed constant residue vector. -/
theorem mul (hn : 0 < n) (hf : FirstJet n f f' u) (hg : FirstJet n g g' v) :
    FirstJet n (f * g) (f' * g') (u * constantCoeff g + constantCoeff f * v) := by
  have hgc : constantCoeff g' = constantCoeff g := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using hg.coeff_eq_of_lt hn
  obtain ⟨p, hp, hpc⟩ := hf
  obtain ⟨q, hq, hqc⟩ := hg
  refine ⟨p * g' + f * q, ?_, by simp [hpc, hqc, hgc]⟩
  calc
    f' * g' - f * g = (f' - f) * g' + f * (g' - g) := by ring
    _ = X ^ n * (p * g' + f * q) := by rw [hp, hq]; ring

/-- A factor of the explicit series variable delays the response by one degree. -/
theorem delay (hf : FirstJet n f f' u) : FirstJet (n + 1) (X * f) (X * f') u := by
  obtain ⟨p, hp, hpc⟩ := hf
  refine ⟨p, ?_, hpc⟩
  rw [← mul_sub, hp, pow_succ]
  ring

end FirstJet
end Ring

namespace FirstJet

variable {K : Type*} [Field K] {n : ℕ}
variable {f f' g g' : K⟦X⟧} {u v : K}

/-- The full quotient response, including the variation of the denominator. -/
theorem quotient (hn : 0 < n) (hf : FirstJet n f f' u) (hg : FirstJet n g g' v)
    (hg₀ : constantCoeff g ≠ 0) :
    FirstJet n (f * g⁻¹) (f' * g'⁻¹)
      ((u - (constantCoeff f * (constantCoeff g)⁻¹) * v) * (constantCoeff g)⁻¹) := by
  have hgc : constantCoeff g' = constantCoeff g := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using hg.coeff_eq_of_lt hn
  have hgu : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g hg₀
  have hgu' : g' * g'⁻¹ = 1 := PowerSeries.mul_inv_cancel g' (by rwa [hgc])
  obtain ⟨p, hp, hpc⟩ := hf
  obtain ⟨q, hq, hqc⟩ := hg
  refine ⟨(p - f * g⁻¹ * q) * g'⁻¹, ?_, by simp [hpc, hqc, hgc]⟩
  calc
    f' * g'⁻¹ - f * g⁻¹ = ((f' - f) - f * g⁻¹ * (g' - g)) * g'⁻¹ := by
      calc
        _ = ((f' - f) - f * g⁻¹ * (g' - g)) * g'⁻¹ +
            (f * g⁻¹) * (g' * g'⁻¹ - 1) - f * g'⁻¹ * (g * g⁻¹ - 1) := by ring
        _ = _ := by rw [hgu, hgu']; ring
    _ = X ^ n * ((p - f * g⁻¹ * q) * g'⁻¹) := by rw [hp, hq]; ring

end FirstJet

section NativeOffset

variable {R : Type*} [CommRing R]

/-- The generating series of one signed physical offset before taking its residue. -/
def offsetSeries (d : ℕ) (s : ℤ) (h : ℤ → R) : R⟦X⟧ :=
  PowerSeries.mk fun k => h ((k : ℤ) * d + s)

/-- A nonnegative offset uses the unshifted residue series. -/
theorem offsetSeries_nonneg (d : ℕ) (s : ℤ) (hs : 0 ≤ s) (h : ℤ → R) :
    offsetSeries d s h = residueSeries d s.toNat (fun j => h j) := by
  ext n
  simp only [offsetSeries, coeff_mk, coeff_residueSeries, Nat.cast_add, Nat.cast_mul,
    Int.toNat_of_nonneg hs]

/-- A negative offset carries one factor of the explicit period variable. -/
theorem offsetSeries_negative (d : ℕ) (s : ℤ) (hs : 0 ≤ s + d) (h : ℤ → R)
    (hzero : h s = 0) :
    offsetSeries d s h = X * residueSeries d (s + d).toNat (fun j => h j) := by
  ext n
  cases n with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]
    rw [← coeff_zero_eq_constantCoeff_apply]
    simpa [offsetSeries] using hzero
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [offsetSeries, coeff_mk, coeff_residueSeries, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, Int.toNat_of_nonneg hs]
    congr 1
    ring

end NativeOffset

section PolynomialJet

variable {ι : Type*} [Fintype ι] {K : Type*} [Field K]

/-- The physical directional derivative of a polynomial in the residue variables. -/
noncomputable def residueDerivative (x u : ι → K) (p : MvPolynomial ι K) : K :=
  ∑ i, u i * MvPolynomial.eval x (MvPolynomial.pderiv i p)

omit [Fintype ι] in
private theorem constantCoeff_aeval (f : ι → K⟦X⟧) (p : MvPolynomial ι K) :
    constantCoeff (MvPolynomial.aeval f p) = MvPolynomial.eval (fun i => constantCoeff (f i)) p := by
  have he : (constantCoeff (R := K)).comp (MvPolynomial.aeval f).toRingHom =
      MvPolynomial.eval (fun i => constantCoeff (f i)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp
  exact DFunLike.congr_fun he p

/-- Polynomial substitution into physical residue streams gives the full directional
derivative at their constant residue vector. -/
theorem FirstJet.aeval (f f' : ι → K⟦X⟧) (u : ι → K) {n : ℕ} (hn : 0 < n)
    (he : ∀ i, FirstJet n (f i) (f' i) (u i)) (p : MvPolynomial ι K) :
    FirstJet n (MvPolynomial.aeval f p) (MvPolynomial.aeval f' p)
      (residueDerivative (fun i => constantCoeff (f i)) u p) := by
  classical
  let x : ι → K := fun i => constantCoeff (f i)
  change FirstJet n _ _ (residueDerivative x u p)
  refine MvPolynomial.induction_on (motive := fun q =>
    FirstJet n (MvPolynomial.aeval f q) (MvPolynomial.aeval f' q) (residueDerivative x u q))
    p ?_ ?_ ?_
  · intro a
    simpa [residueDerivative, MvPolynomial.aeval_C] using
      (FirstJet.refl (n := n) (algebraMap K K⟦X⟧ a))
  · intro p q hp hq
    simpa only [map_add, residueDerivative, mul_add, Finset.sum_add_distrib] using hp.add hq
  · intro p j hp
    have hh := FirstJet.mul hn hp (he j)
    have hsingle : (∑ i, u i * (MvPolynomial.eval x p *
        MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial ι K)))) =
        MvPolynomial.eval x p * u j := by
      rw [Fintype.sum_eq_single j]
      · simp [mul_comm]
      · intro i hij
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]
    have hD : residueDerivative x u (p * MvPolynomial.X j) =
        residueDerivative x u p * x j + MvPolynomial.eval x p * u j := by
      unfold residueDerivative
      rw [← hsingle, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X]
      ring
    rw [hD, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    simpa only [constantCoeff_aeval] using hh

/-- A rational coefficient with one explicit delay picks up the quotient derivative
exactly one coefficient later (`eq:matched-jet`). -/
theorem delayed_residue_quotient (f f' : ι → K⟦X⟧) (u : ι → K) {n : ℕ} (hn : 0 < n)
    (he : ∀ i, FirstJet n (f i) (f' i) (u i)) (p q : MvPolynomial ι K)
    (hq : MvPolynomial.eval (fun i => constantCoeff (f i)) q ≠ 0) :
    let x := fun i => constantCoeff (f i)
    coeff (n + 1) (X * (MvPolynomial.aeval f' p * (MvPolynomial.aeval f' q)⁻¹)) -
      coeff (n + 1) (X * (MvPolynomial.aeval f p * (MvPolynomial.aeval f q)⁻¹)) =
      (residueDerivative x u p -
        (MvPolynomial.eval x p * (MvPolynomial.eval x q)⁻¹) * residueDerivative x u q) *
        (MvPolynomial.eval x q)⁻¹ := by
  have h := (FirstJet.aeval f f' u hn he p).quotient hn (FirstJet.aeval f f' u hn he q)
    (by rwa [constantCoeff_aeval])
  simpa only [constantCoeff_aeval] using h.delay.coeff_sub

end PolynomialJet

end SkewRibbonThickening.BoundaryResponse
