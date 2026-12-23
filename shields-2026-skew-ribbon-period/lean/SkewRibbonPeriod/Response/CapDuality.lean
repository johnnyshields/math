/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Contacts.Lagrange
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The cap pairings as generating-function readings

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, subsection "The full cap-functional identity", `eq:cap-duality`,
`eq:paired-current`).

The reading is `⟨T⟩ = [z^m] 𝓗 T` with `𝓗(z) = ∑_k h_k z^k` (`h_k = 0` for `k < 0`, `h_0 = ν`).  A
right coframe is `R(z) = ∑_{j ∈ C} R_j z^j` and a left one `L(z) = ∑_{i ∈ I} L_i z^{m-i}`, with
`0 ≤ j` and `i ≤ m`.

* `read_pairing`: `⟨R L⟩ = ∑_{i,j} L_i h_{i-j} R_j`, the cross kernel `pairing` of the contact
  calculus; this is `K = ⟨R⁰ L⁰⟩`.
* `read_theta_pairing`: `⟨Θ_z(R L)⟩ = ∑_{i,j} L_i (m - i + j) h_{i-j} R_j`, the `balanced` sum at
  the contacts `(m, 0)`; this is the first term of `eq:paired-current`.
* `read_self_complement`: for the cap coframe `l(z) = z^0 + ∑_{i ∈ I} ℓ_i z^{c-i}` with
  `ℓ_I = -a₀ G⁻¹`, `⟨R⁰ l⟩ = P_c - a₀ G⁻¹ P_I`, with `P_i = ⟨R⁰ z^{c-i}⟩`: the upper
  self-complement of `eq:cap-duality`.  The coface normalized function `f_E` is defined as this
  reading, `capNormalized`.

**Differs from the paper's route.**  The paper derives `eq:cap-duality` by substituting the actual
cap matrices into `eq:source-truncations`; here the three readings are computed directly from the
coframe coefficients, and the coface normalized function is taken to be `⟨R⁰ l⟩`.  The
identification of the remaining two terms of `eq:paired-current` with the index-weighted cap tails
is not covered.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open PowerSeries Finset Matrix

variable {K : Type*} [CommRing K]

/-- `𝓗(z) = ∑_{k ≥ 0} h_k z^k`. -/
noncomputable def hSer (h : ℤ → K) : PowerSeries K := PowerSeries.mk fun k => h k

/-- The reading `⟨T⟩ = [z^m] 𝓗 T`. -/
noncomputable def readAt (h : ℤ → K) (m : ℕ) (T : PowerSeries K) : K := coeff m (hSer h * T)

/-- `Θ_z = z d/dz`. -/
noncomputable def thetaZ (T : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => (n : K) * coeff n T

/-- The right coframe `R(z) = ∑_{j ∈ C} R_j z^j`. -/
noncomputable def rightSer (cols : Finset ℤ) (R : ℤ → K) : PowerSeries K :=
  ∑ j ∈ cols, monomial j.toNat (R j)

/-- The left coframe `L(z) = ∑_{i ∈ I} L_i z^{m-i}`. -/
noncomputable def leftSer (m : ℕ) (rows : Finset ℤ) (L : ℤ → K) : PowerSeries K :=
  ∑ i ∈ rows, monomial ((m : ℤ) - i).toNat (L i)

theorem readAt_monomial (h : ℤ → K) (hneg : ∀ k < 0, h k = 0) (m e : ℕ) (a : K) :
    readAt h m (monomial e a) = h ((m : ℤ) - e) * a := by
  unfold readAt
  have hm : monomial e a = PowerSeries.C a * X ^ e := by
    rw [← monomial_zero_eq_C_apply, X_pow_eq, monomial_mul_monomial, zero_add, mul_one]
  rw [hm, mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
  split_ifs with he
  · simp [hSer, Nat.cast_sub he, mul_comm]
  · rw [hneg _ (by omega), zero_mul, mul_zero]

theorem thetaZ_monomial (e : ℕ) (a : K) : thetaZ (monomial e a) = monomial e ((e : K) * a) := by
  ext n
  simp only [thetaZ, coeff_mk, coeff_monomial]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

theorem thetaZ_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries K) :
    thetaZ (∑ i ∈ s, f i) = ∑ i ∈ s, thetaZ (f i) := by
  ext n
  simp [thetaZ, map_sum, Finset.mul_sum]

theorem readAt_sum (h : ℤ → K) (m : ℕ) {ι : Type*} (s : Finset ι) (f : ι → PowerSeries K) :
    readAt h m (∑ i ∈ s, f i) = ∑ i ∈ s, readAt h m (f i) := by
  unfold readAt
  rw [Finset.mul_sum, map_sum]

theorem readAt_add (h : ℤ → K) (m : ℕ) (S T : PowerSeries K) :
    readAt h m (S + T) = readAt h m S + readAt h m T := by
  unfold readAt; rw [mul_add, map_add]

theorem readAt_C_mul (h : ℤ → K) (m : ℕ) (a : K) (T : PowerSeries K) :
    readAt h m (PowerSeries.C a * T) = a * readAt h m T := by
  unfold readAt; rw [mul_left_comm, coeff_C_mul]

theorem rightSer_mul_leftSer (m : ℕ) (rows cols : Finset ℤ) (L R : ℤ → K) :
    rightSer cols R * leftSer m rows L =
      ∑ i ∈ rows, ∑ j ∈ cols, monomial (j.toNat + ((m : ℤ) - i).toNat) (L i * R j) := by
  unfold rightSer leftSer
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [monomial_mul_monomial, mul_comm]

/-- **The cross kernel as a reading**: `⟨R L⟩ = ∑_{i,j} L_i h_{i-j} R_j`. -/
theorem read_pairing (h : ℤ → K) (hneg : ∀ k < 0, h k = 0) (m : ℕ) (rows cols : Finset ℤ)
    (L R : ℤ → K) (hrows : ∀ i ∈ rows, i ≤ m) (hcols : ∀ j ∈ cols, 0 ≤ j) :
    readAt h m (rightSer cols R * leftSer m rows L) = Contacts.pairing h rows cols L R := by
  rw [rightSer_mul_leftSer, readAt_sum]
  unfold Contacts.pairing
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [readAt_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [readAt_monomial h hneg]
  have e : (m : ℤ) - ((j.toNat + ((m : ℤ) - i).toNat : ℕ) : ℤ) = i - j := by
    have := hrows i hi; have := hcols j hj; push_cast; omega
  rw [e]; ring

/-- **The weighted reading**: `⟨Θ_z(R L)⟩ = ∑_{i,j} L_i (m - i + j) h_{i-j} R_j`, the balanced sum
of the contact calculus at the contacts `(m, 0)`. -/
theorem read_theta_pairing (h : ℤ → K) (hneg : ∀ k < 0, h k = 0) (m : ℕ) (rows cols : Finset ℤ)
    (L R : ℤ → K) (hrows : ∀ i ∈ rows, i ≤ m) (hcols : ∀ j ∈ cols, 0 ≤ j) :
    readAt h m (thetaZ (rightSer cols R * leftSer m rows L)) =
      Contacts.balanced h rows cols m 0 L R := by
  rw [rightSer_mul_leftSer, thetaZ_sum, readAt_sum]
  unfold Contacts.balanced
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [thetaZ_sum, readAt_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [thetaZ_monomial, readAt_monomial h hneg]
  have hi' := hrows i hi
  have hj' := hcols j hj
  have e : (m : ℤ) - ((j.toNat + ((m : ℤ) - i).toNat : ℕ) : ℤ) = i - j := by push_cast; omega
  have e2 : (((j.toNat + ((m : ℤ) - i).toNat : ℕ)) : K) = (((m : ℤ) - 0 - i + j : ℤ) : K) := by
    have : ((j.toNat + ((m : ℤ) - i).toNat : ℕ) : ℤ) = (m : ℤ) - 0 - i + j := by push_cast; omega
    rw [← this, Int.cast_natCast]
  rw [e, e2]; ring

section SelfComplement

variable {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]

/-- The cap coframe `l(z) = z^0 + ∑_{i} ℓ_i z^{c - I_i}` with `ℓ = -a₀ G⁻¹`, for the cap rows
`I : n → ℕ` below the top `c` and the cap matrix `G`. -/
noncomputable def capSer (c : ℕ) (I : n → ℕ) (G : Matrix n n F) (a0 : n → F) : PowerSeries F :=
  monomial 0 1 + ∑ i, monomial (c - I i) (-(a0 ᵥ* G⁻¹) i)

/-- The coface normalized function `f_E = ⟨R⁰ l⟩`. -/
noncomputable def capNormalized (h : ℤ → F) (m c : ℕ) (R0 : PowerSeries F) (I : n → ℕ)
    (G : Matrix n n F) (a0 : n → F) : F :=
  readAt h m (R0 * capSer c I G a0)

/-- **The upper self-complement of `eq:cap-duality`.**  With `P_i = ⟨R⁰ z^{c-i}⟩`,
`⟨R⁰ l⟩ = P_c - a₀ G⁻¹ P_I`. -/
theorem read_self_complement (h : ℤ → F) (m c : ℕ) (R0 : PowerSeries F) (I : n → ℕ)
    (G : Matrix n n F) (a0 : n → F) :
    capNormalized h m c R0 I G a0 =
      readAt h m R0 - a0 ⬝ᵥ (G⁻¹ *ᵥ fun i => readAt h m (R0 * monomial (c - I i) 1)) := by
  unfold capNormalized capSer
  rw [mul_add, mul_sum, readAt_add, readAt_sum]
  have e0 : R0 * monomial 0 (1 : F) = R0 := by simp
  rw [e0]
  have e1 : ∀ i, readAt h m (R0 * monomial (c - I i) (-(a0 ᵥ* G⁻¹) i)) =
      -(a0 ᵥ* G⁻¹) i * readAt h m (R0 * monomial (c - I i) 1) := fun i => by
    have : monomial (c - I i) (-(a0 ᵥ* G⁻¹) i) =
        PowerSeries.C (-(a0 ᵥ* G⁻¹) i) * monomial (c - I i) (1 : F) := by
      rw [← monomial_zero_eq_C_apply, monomial_mul_monomial]
      simp
    rw [this, mul_left_comm, readAt_C_mul]
  simp only [e1]
  rw [sub_eq_add_neg, dotProduct_mulVec]
  simp only [dotProduct, neg_mul, Finset.sum_neg_distrib]

end SelfComplement

end SkewRibbonPeriod.Response
