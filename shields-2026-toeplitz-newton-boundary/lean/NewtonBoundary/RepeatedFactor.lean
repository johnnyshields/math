import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Finset.Fin
import NewtonBoundary.MittagLefflerZeros

/-!
# The repeated-factor exterior profiles

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §3 «Finite Newton-face classification of
local profiles» (`sec:profiles`), `thm:repeated-factor` (`eq:repeated-exterior`), with the profile
taken in the residue form `eq:appNF-residue-sum` of appendix A.

The transverse face is `P(z) = z^m + c` with `c ≠ 0`.  `IsFaceRoots m c ζ` records an injective
listing `ζ` of its `m` roots, and `faceProfile ζ k` is the rank-`k` residue sum
`Σ_{|I|=k} exp(Σ_{i ∈ I} ζ_i) · Δ(ζ_I)² · Π_{i ∈ I} P'(ζ_i)⁻¹` over the `k`-subsets `I`.

Proved here:

* `IsFaceRoots.sum_pow` — the root-of-unity filter `Σ_i ζ_i^t = m(-c)^{t/m}` for `m ∣ t` and `0`
  otherwise, the engine behind every rank.  `IsFaceRoots.sum_eq_zero` is its case `t = 1`: for
  `m ≥ 2` the roots sum to zero, since `z^m + c` has no `z^{m-1}` term.
* `faceProfile_one` — `𝒥_1(λ) = Σ_q (-λ)^q/(mq+m-1)!`, and `faceProfile_one_div` the normalized
  law `𝒥_1(λ)/𝒥_1(0) = Φ_m(λ)`.  The normalization `𝒥_1(0) = 1/(m-1)!` is `mlSeries_zero`, read
  off the closed form rather than assumed.
* `faceProfile_top` — `𝒥_m = (-1)^{m(m-1)/2}`, **exactly**.  The paper asserts only that `𝒥_m` is
  constant; the constant is identified here, by the sign count
  `Π_i Π_{j ≠ i} (ζ_i - ζ_j) = (-1)^{m(m-1)/2} Δ(ζ)²` against `Π_i P'(ζ_i)`.  It is nonzero, so
  a rank-`m` face has no zeros and carries no edge law.
* `faceProfile_pred` — the rank-`(m-1)` sum collapses onto the reflected roots `-ζ`, which
  enumerate the roots of `z^m + (-1)^m c`, giving `𝒥_{m-1}(λ)/𝒥_{m-1}(0) = Φ_m((-1)^m λ)` in
  `faceProfile_pred_div`.  Two consequences: `faceProfile_pred_div_of_even`, the coincidence of
  the rank-`1` and rank-`(m-1)` laws for even `m`; and `faceProfile_pred_two`, the case `m = 2`,
  where the two ranks are one rank and the two laws agree.

`Φ_m` is `NewtonBoundary.Phi`, and `mlSeries` names its series factor, so the profile is defined
once across the development.

**Scope.** The residue form `eq:appNF-residue-sum` is the definition of `faceProfile` here; its
equality with the contour integral `eq:appNF-Jk` is a residue calculation of appendix A and is not
carried out in this file.  The middle ranks `2 ≤ k ≤ m-2` admit no scalar reduction of this kind,
which the paper leaves open.

Sorry-free.
-/

namespace NewtonBoundary

open Finset Polynomial
open scoped Nat

/-- `ζ` enumerates the `m` distinct roots of the transverse face `z ^ m + c`. -/
structure IsFaceRoots (m : ℕ) (c : ℂ) (ζ : Fin m → ℂ) : Prop where
  /-- Every listed point is a root of `z ^ m + c`. -/
  pow_eq : ∀ i, ζ i ^ m = -c
  /-- The listing repeats no root. -/
  inj : Function.Injective ζ

namespace IsFaceRoots

variable {m : ℕ} {c : ℂ} {ζ : Fin m → ℂ}

theorem card_image (hζ : IsFaceRoots m c ζ) : (Finset.univ.image ζ).card = m := by
  classical
  rw [Finset.card_image_of_injective _ hζ.inj, Finset.card_univ, Fintype.card_fin]

/-- The listed points exhaust the roots of `z ^ m + c`. -/
theorem roots_eq (hζ : IsFaceRoots m c ζ) (hm : m ≠ 0) :
    ((X : ℂ[X]) ^ m - C (-c)).roots = (Finset.univ.image ζ).val := by
  classical
  refine Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero ?_ ?_ ?_
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    simp [hζ.pow_eq i]
  · rw [Polynomial.natDegree_X_pow_sub_C, hζ.card_image]
  · exact Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm) _

theorem mem_image_iff (hζ : IsFaceRoots m c ζ) (hm : m ≠ 0) {x : ℂ} :
    x ∈ Finset.univ.image ζ ↔ x ^ m = -c := by
  classical
  rw [← Finset.mem_val, ← hζ.roots_eq hm,
    Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm) _)]
  simp [Polynomial.IsRoot, add_eq_zero_iff_eq_neg]

theorem exists_eq (hζ : IsFaceRoots m c ζ) (hm : m ≠ 0) {x : ℂ} (hx : x ^ m = -c) :
    ∃ i, ζ i = x := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp ((hζ.mem_image_iff hm).mpr hx)
  exact ⟨i, hi⟩

theorem root_ne_zero (hζ : IsFaceRoots m c ζ) (hc : c ≠ 0) (i : Fin m) : ζ i ≠ 0 := by
  intro h
  have hm : m ≠ 0 := by rintro rfl; exact i.elim0
  have := hζ.pow_eq i
  rw [h, zero_pow hm] at this
  exact hc (neg_eq_zero.mp this.symm)

theorem pow_sub_one_mul (hζ : IsFaceRoots m c ζ) (i : Fin m) : ζ i ^ (m - 1) * ζ i = -c := by
  have hm : m ≠ 0 := by rintro rfl; exact i.elim0
  rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)]
  exact hζ.pow_eq i

/-- The power sums of the roots of `z ^ m + c`: the root-of-unity filter. -/
theorem sum_pow (hζ : IsFaceRoots m c ζ) (hm : m ≠ 0) (t : ℕ) :
    ∑ i, ζ i ^ t = if m ∣ t then (m : ℂ) * (-c) ^ (t / m) else 0 := by
  classical
  set S : Finset ℂ := Finset.univ.image ζ with hSdef
  have hsum : ∑ i, ζ i ^ t = ∑ x ∈ S, x ^ t := by
    rw [hSdef, Finset.sum_image fun x _ y _ h => hζ.inj h]
  rw [hsum]
  by_cases hdvd : m ∣ t
  · rw [ite_eq_left hdvd]
    have hval : ∀ x ∈ S, x ^ t = (-c) ^ (t / m) := by
      intro x hx
      obtain ⟨s, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm), pow_mul,
        (hζ.mem_image_iff hm).mp hx]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hζ.card_image, nsmul_eq_mul]
  · rw [ite_eq_right hdvd]
    obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, IsPrimitiveRoot μ m := ⟨_, Complex.isPrimitiveRoot_exp m hm⟩
    have hμ0 : μ ≠ 0 := by
      intro h
      have := hμ.pow_eq_one
      rw [h, zero_pow hm] at this
      exact zero_ne_one this
    have hμt : μ ^ t ≠ 1 := fun h => hdvd ((hμ.pow_eq_one_iff_dvd t).mp h)
    have hmap : S.image (fun x => μ * x) = S := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rw [hζ.mem_image_iff hm] at hx ⊢
        rw [mul_pow, hμ.pow_eq_one, one_mul, hx]
      · rw [Finset.card_image_of_injective _ (mul_right_injective₀ hμ0)]
    have key : ∑ x ∈ S, x ^ t = μ ^ t * ∑ x ∈ S, x ^ t := by
      conv_lhs => rw [← hmap]
      rw [Finset.sum_image fun x _ y _ h => mul_left_cancel₀ hμ0 h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [mul_pow]
    have h1 : (1 - μ ^ t) * ∑ x ∈ S, x ^ t = 0 := by
      rw [sub_mul, one_mul, ← key, sub_self]
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (sub_eq_zero.mp h).symm hμt
    · exact h

/-- The roots of `z ^ m + c` sum to zero for `m ≥ 2`: the `z ^ (m-1)` coefficient vanishes. -/
theorem sum_eq_zero (hζ : IsFaceRoots m c ζ) (hm : 2 ≤ m) : ∑ i, ζ i = 0 := by
  have h := hζ.sum_pow (by omega) 1
  simp only [pow_one] at h
  rw [h, ite_eq_right fun hd => absurd (Nat.dvd_one.mp hd) (by omega)]

/-- `z ^ m + c` factors over its listed roots. -/
theorem prod_X_sub_C (hζ : IsFaceRoots m c ζ) (hm : m ≠ 0) :
    ∏ i, (X - C (ζ i)) = (X : ℂ[X]) ^ m - C (-c) := by
  classical
  have hmonic : ((X : ℂ[X]) ^ m - C (-c)).Monic := Polynomial.monic_X_pow_sub_C _ hm
  have hcard : Multiset.card ((X : ℂ[X]) ^ m - C (-c)).roots
      = ((X : ℂ[X]) ^ m - C (-c)).natDegree := by
    rw [hζ.roots_eq hm, Polynomial.natDegree_X_pow_sub_C, ← Finset.card_def, hζ.card_image]
  have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
  rw [hζ.roots_eq hm, Finset.image_val_of_injOn hζ.inj.injOn, Multiset.map_map] at h
  rw [Finset.prod_eq_multiset_prod]
  simpa [Function.comp_def] using h

/-- `P'(ζ i) = ∏_{j ≠ i} (ζ i - ζ j)` for the transverse face `P(z) = z ^ m + c`. -/
theorem prod_sub_erase (hζ : IsFaceRoots m c ζ) (hm : m ≠ 0) (i : Fin m) :
    ∏ j ∈ Finset.univ.erase i, (ζ i - ζ j) = (m : ℂ) * ζ i ^ (m - 1) := by
  classical
  have h := congrArg (fun p => Polynomial.eval (ζ i) (derivative p)) (hζ.prod_X_sub_C hm)
  simp only [Polynomial.derivative_prod_finset, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_X_pow, sub_zero,
    mul_one, Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow] at h
  rw [Finset.sum_eq_single i] at h
  · exact h
  · intro b _ hb
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb.symm, Finset.mem_univ i⟩) (sub_self _)
  · exact fun hi => absurd (Finset.mem_univ i) hi

end IsFaceRoots

/-- `Δ(ζ_I) = ∏_{a < b,\ a, b ∈ I} (ζ b - ζ a)`, the Vandermonde product of
`eq:appNF-residue-sum`. -/
noncomputable def vandermonde {m : ℕ} (ζ : Fin m → ℂ) (I : Finset (Fin m)) : ℂ :=
  ∏ b ∈ I, ∏ a ∈ I.filter (· < b), (ζ b - ζ a)

/-- The rank-`k` exterior profile `eq:appNF-residue-sum` of the transverse face `z ^ m + c`
with numerator face `H ≡ 1`. -/
noncomputable def faceProfile {m : ℕ} (ζ : Fin m → ℂ) (k : ℕ) : ℂ :=
  ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
    Complex.exp (∑ i ∈ I, ζ i) * vandermonde ζ I ^ 2 * ∏ i ∈ I, ((m : ℂ) * ζ i ^ (m - 1))⁻¹

variable {m : ℕ} {c : ℂ} {ζ : Fin m → ℂ}

theorem vandermonde_univ (ζ : Fin m → ℂ) :
    vandermonde ζ Finset.univ = ∏ b : Fin m, ∏ a ∈ Finset.Iio b, (ζ b - ζ a) := by
  refine Finset.prod_congr rfl fun b _ => Finset.prod_congr ?_ fun _ _ => rfl
  ext a
  simp

theorem vandermonde_singleton (ζ : Fin m → ℂ) (i : Fin m) : vandermonde ζ {i} = 1 := by
  simp [vandermonde, Finset.filter_singleton]

theorem vandermonde_ne_zero (hζ : IsFaceRoots m c ζ) (I : Finset (Fin m)) :
    vandermonde ζ I ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun b _ => Finset.prod_ne_zero_iff.mpr fun a ha => ?_
  exact sub_ne_zero.mpr fun h => absurd (hζ.inj h) (ne_of_gt (Finset.mem_filter.mp ha).2)

/-- Splitting `P'(ζ i) = ∏_{j ≠ i} (ζ i - ζ j)` at the index `i`. -/
theorem prod_erase_split (ζ : Fin m → ℂ) (i : Fin m) :
    ∏ j ∈ Finset.univ.erase i, (ζ i - ζ j)
      = (∏ j ∈ Finset.Iio i, (ζ i - ζ j)) * ∏ j ∈ Finset.Ioi i, (ζ i - ζ j) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i) (· < i)]
  congr 1
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
    exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Ioi,
      not_lt]
    exact ⟨fun h => lt_of_le_of_ne h.2 (Ne.symm h.1), fun h => ⟨ne_of_gt h, le_of_lt h⟩⟩

/-- `(-1)^k` is its own inverse. -/
theorem neg_one_pow_inv (k : ℕ) : (((-1 : ℂ)) ^ k)⁻¹ = ((-1 : ℂ)) ^ k :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_add, ← two_mul, pow_mul]; norm_num)

/-- `∏_i ∏_{j ≠ i} (ζ i - ζ j) = (-1)^{m(m-1)/2} Δ(ζ)²`: the sign count that identifies the
rank-`m` profile. -/
theorem prod_erase_eq_sign_mul_vandermonde_sq (ζ : Fin m → ℂ) :
    ∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (ζ i - ζ j)
      = (-1) ^ (m * (m - 1) / 2) * vandermonde ζ Finset.univ ^ 2 := by
  classical
  have hsplit := prod_erase_split ζ
  have hswap : ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (ζ i - ζ j)
      = ∏ j : Fin m, ∏ i ∈ Finset.Iio j, (ζ i - ζ j) :=
    Finset.prod_comm' (by simp)
  have hneg : ∀ j : Fin m, ∏ i ∈ Finset.Iio j, (ζ i - ζ j)
      = (-1) ^ (Finset.Iio j).card * ∏ i ∈ Finset.Iio j, (ζ j - ζ i) := by
    intro j
    rw [← Finset.prod_neg]
    exact Finset.prod_congr rfl fun i _ => by ring
  have hcount : ∑ j : Fin m, (Finset.Iio j).card = m * (m - 1) / 2 := by
    simp only [Fin.card_Iio]
    rw [← Finset.sum_range fun i => i, Finset.sum_range_id]
  simp only [hsplit]
  rw [Finset.prod_mul_distrib, hswap, Finset.prod_congr rfl fun j _ => hneg j,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcount, vandermonde_univ]
  ring

/-- `∏_i P'(ζ_i) = (-1)^{m(m-1)/2} Δ(ζ)²` for the transverse face `z ^ m + c`. -/
theorem prod_deriv_eq (hζ : IsFaceRoots m c ζ) (hm : m ≠ 0) :
    ∏ i : Fin m, ((m : ℂ) * ζ i ^ (m - 1))
      = (-1) ^ (m * (m - 1) / 2) * vandermonde ζ Finset.univ ^ 2 := by
  rw [← prod_erase_eq_sign_mul_vandermonde_sq ζ]
  exact Finset.prod_congr rfl fun i _ => (hζ.prod_sub_erase hm i).symm

/-- `eq:repeated-exterior` at rank `m`: the top profile is the constant sign
`σ_m = (-1)^{m(m-1)/2}`.  The paper asserts only that `𝒥_m` is constant; the constant is
identified here.  Being a nonzero constant it has no zeros, so rank `m` carries no edge law. -/
theorem faceProfile_top (hζ : IsFaceRoots m c ζ) (hm : 2 ≤ m) :
    faceProfile ζ m = (-1) ^ (m * (m - 1) / 2) := by
  classical
  have hone : Finset.powersetCard m (Finset.univ : Finset (Fin m)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin m))
  have hD : vandermonde ζ Finset.univ ≠ 0 := vandermonde_ne_zero hζ _
  rw [faceProfile, hone, Finset.sum_singleton, hζ.sum_eq_zero hm, Complex.exp_zero, one_mul,
    Finset.prod_inv_distrib, prod_deriv_eq hζ (by omega), mul_inv, neg_one_pow_inv, mul_left_comm,
    mul_inv_cancel₀ (pow_ne_zero 2 hD), mul_one]

/-- The Mittag-Leffler series `Σ_q (-c)^q / (mq + m - 1)!` carried by `eq:repeated-exterior`. -/
noncomputable def mlSeries (m : ℕ) (c : ℂ) : ℂ :=
  ∑' q : ℕ, (-c) ^ q / ((m * q + m - 1)! : ℂ)

/-- `Φ_m` is `MittagLefflerZeros.Phi`; `mlSeries` is its series factor.  The two definitions
agree by `rfl`, so nothing here re-defines the profile. -/
theorem Phi_eq_mlSeries (m : ℕ) (lam : ℂ) : Phi m lam = ((m - 1)! : ℂ) * mlSeries m lam := rfl

/-- The normalization `𝒥_1(0) = 1/(m-1)!` of `eq:repeated-exterior`, from the closed form
rather than by convention. -/
theorem mlSeries_zero (m : ℕ) : mlSeries m 0 = 1 / ((m - 1)! : ℂ) := by
  rw [mlSeries, tsum_eq_single 0 fun q hq => by simp [zero_pow hq]]
  simp

/-- `Φ_m(0) = 1`: the profile of `eq:repeated-exterior` is normalized at the origin. -/
theorem Phi_zero (m : ℕ) : Phi m 0 = 1 := by
  rw [Phi_eq_mlSeries, mlSeries_zero, mul_one_div,
    div_self (Nat.cast_ne_zero.mpr (m - 1).factorial_ne_zero)]

theorem hasSum_cexp (z : ℂ) : HasSum (fun n : ℕ => z ^ n / (n ! : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

theorem inv_deriv_eq (hζ : IsFaceRoots m c ζ) (hm : m ≠ 0) (hc : c ≠ 0) (i : Fin m) :
    ((m : ℂ) * ζ i ^ (m - 1))⁻¹ = ζ i / ((m : ℂ) * (-c)) := by
  have hz : ζ i ≠ 0 := hζ.root_ne_zero hc i
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hpow : ζ i ^ (m - 1) ≠ 0 := pow_ne_zero _ hz
  rw [← hζ.pow_sub_one_mul i]
  field_simp

/-- The rank-one profile as a sum over the roots: `𝒥_1 = Σ_i e^{ζ_i} / P'(ζ_i)`. -/
theorem faceProfile_one_eq_sum (ζ : Fin m → ℂ) :
    faceProfile ζ 1 = ∑ i : Fin m, Complex.exp (ζ i) * ((m : ℂ) * ζ i ^ (m - 1))⁻¹ := by
  rw [faceProfile, Finset.powersetCard_one, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Function.Embedding.coeFn_mk, Finset.sum_singleton, Finset.prod_singleton,
      vandermonde_singleton, one_pow, mul_one]

/-- `eq:repeated-exterior` at rank one: `𝒥_1` is the Mittag-Leffler series of the face. -/
theorem faceProfile_one (hζ : IsFaceRoots m c ζ) (hm : m ≠ 0) (hc : c ≠ 0) :
    faceProfile ζ 1 = mlSeries m c := by
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hden : (m : ℂ) * (-c) ≠ 0 := mul_ne_zero hmC (neg_ne_zero.mpr hc)
  -- the profile as a single quotient
  have hprof : faceProfile ζ 1 = (∑ i : Fin m, ζ i * Complex.exp (ζ i)) / ((m : ℂ) * (-c)) := by
    rw [faceProfile_one_eq_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by
      rw [inv_deriv_eq hζ hm hc i, mul_div_assoc', mul_comm (Complex.exp (ζ i))]
  -- expand each exponential and exchange the finite sum with the series
  have hexp : ∀ i : Fin m,
      HasSum (fun s : ℕ => ζ i ^ (s + 1) / (s ! : ℂ)) (ζ i * Complex.exp (ζ i)) := by
    intro i
    have := (hasSum_cexp (ζ i)).mul_left (ζ i)
    refine this.congr_fun fun s => ?_
    rw [mul_div_assoc', pow_succ']
  have hswap : ∑ i : Fin m, ζ i * Complex.exp (ζ i)
      = ∑' s : ℕ, ∑ i : Fin m, ζ i ^ (s + 1) / (s ! : ℂ) := by
    rw [Summable.tsum_finsetSum fun i _ => (hexp i).summable]
    exact Finset.sum_congr rfl fun i _ => ((hexp i).tsum_eq).symm
  -- the root-of-unity filter kills every index but `s = mq + m - 1`
  set g : ℕ → ℂ := fun s =>
    (if m ∣ (s + 1) then (m : ℂ) * (-c) ^ ((s + 1) / m) else 0) / (s ! : ℂ) with hgdef
  have hterm : ∀ s : ℕ, ∑ i : Fin m, ζ i ^ (s + 1) / (s ! : ℂ) = g s := by
    intro s
    rw [hgdef, ← Finset.sum_div, hζ.sum_pow hm (s + 1)]
  have hstep : ∀ q : ℕ, m * q + m - 1 + 1 = m * q + m := fun q => by omega
  have hgval : ∀ q : ℕ, g (m * q + m - 1) = (m : ℂ) * (-c) ^ (q + 1) / ((m * q + m - 1)! : ℂ) := by
    intro q
    have hd : m ∣ m * q + m - 1 + 1 := by rw [hstep q]; exact ⟨q + 1, by ring⟩
    have hq : (m * q + m - 1 + 1) / m = q + 1 := by
      rw [hstep q, show m * q + m = m * (q + 1) by ring, Nat.mul_div_cancel_left _ (by omega)]
    rw [hgdef]
    simp only [ite_eq_left hd, hq]
  have hinj : Function.Injective fun q : ℕ => m * q + m - 1 := by
    intro a b hab
    simp only at hab
    have : m * a = m * b := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hsupp : Function.support g ⊆ Set.range fun q : ℕ => m * q + m - 1 := by
    intro s hs
    rw [Function.mem_support, hgdef] at hs
    by_cases hd : m ∣ s + 1
    · obtain ⟨j, hj⟩ := hd
      obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by rcases j with _ | j; · omega
                                                     · omega⟩
      refine ⟨q, ?_⟩
      change m * q + m - 1 = s
      rw [Nat.mul_succ] at hj
      omega
    · exact absurd (by simp [hd]) hs
  have hre : ∑' s : ℕ, g s = ∑' q : ℕ, (m : ℂ) * (-c) ^ (q + 1) / ((m * q + m - 1)! : ℂ) := by
    rw [← hinj.tsum_eq hsupp]
    exact tsum_congr hgval
  rw [hprof, hswap, tsum_congr hterm, hre, mlSeries, ← tsum_div_const]
  refine tsum_congr fun q => ?_
  have hf : ((m * q + m - 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [pow_succ]
  field_simp

/-- `eq:repeated-exterior` at rank one, normalized: `𝒥_1(λ)/𝒥_1(0) = Φ_m(λ)`. -/
theorem faceProfile_one_div (hζ : IsFaceRoots m c ζ) (hm : m ≠ 0) (hc : c ≠ 0) :
    faceProfile ζ 1 / mlSeries m 0 = Phi m c := by
  rw [faceProfile_one hζ hm hc, mlSeries_zero, div_div_eq_mul_div, div_one, Phi_eq_mlSeries]
  ring

/-! ### The rank `m-1` profile -/

/-- The `(m-1)`-subsets of `Fin m` are the co-singletons. -/
theorem powersetCard_pred (hm : m ≠ 0) :
    Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin m))
      = Finset.univ.image (fun j : Fin m => Finset.univ.erase j) := by
  classical
  ext I
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
    Finset.mem_univ]
  constructor
  · intro hI
    have hcompl : Iᶜ.card = 1 := by
      have h := Finset.card_compl I
      rw [Fintype.card_fin] at h
      have hle : I.card ≤ m := by
        simpa using Finset.card_le_card (Finset.subset_univ I)
      omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcompl
    refine ⟨j, ?_⟩
    rw [← compl_compl I, hj, Finset.compl_singleton]
  · rintro ⟨j, rfl⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

theorem erase_univ_injective : Function.Injective (fun j : Fin m => Finset.univ.erase j) := by
  classical
  intro a b hab
  simp only at hab
  by_contra hne
  have ha : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩
  rw [← hab] at ha
  exact (Finset.mem_erase.mp ha).1 rfl

/-- Removing one index from the Vandermonde product of `eq:appNF-residue-sum`. -/
theorem vandermonde_erase (ζ : Fin m → ℂ) (j : Fin m) :
    vandermonde ζ Finset.univ
      = (∏ a ∈ Finset.Iio j, (ζ j - ζ a)) * (∏ b ∈ Finset.Ioi j, (ζ b - ζ j))
        * vandermonde ζ (Finset.univ.erase j) := by
  classical
  have hfil : ∀ b : Fin m,
      (Finset.univ.erase j).filter (· < b) = (Finset.Iio b).erase j := by
    intro b
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
  have hb : ∀ b ∈ Finset.univ.erase j, ∏ a ∈ Finset.Iio b, (ζ b - ζ a)
      = (if j < b then ζ b - ζ j else 1)
        * ∏ a ∈ (Finset.univ.erase j).filter (· < b), (ζ b - ζ a) := by
    intro b _
    rw [hfil b]
    by_cases hjb : j < b
    · rw [ite_eq_left hjb, Finset.mul_prod_erase (Finset.Iio b) (fun a => ζ b - ζ a)
        (Finset.mem_Iio.mpr hjb)]
    · rw [ite_eq_right hjb, Finset.erase_eq_of_notMem (by simpa using hjb), one_mul]
  have hIoi : (Finset.univ.erase j).filter (fun b : Fin m => j < b) = Finset.Ioi j := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Ioi]
    exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
  rw [vandermonde_univ, ← Finset.mul_prod_erase Finset.univ
      (fun b : Fin m => ∏ a ∈ Finset.Iio b, (ζ b - ζ a)) (Finset.mem_univ j),
    Finset.prod_congr rfl hb, Finset.prod_mul_distrib, ← Finset.prod_filter, hIoi, vandermonde]
  ring

/-- The squared Vandermonde factors through the removed index: `Δ(ζ)² = P'(ζ_j)² Δ(ζ_{≠j})²`. -/
theorem vandermonde_erase_sq (ζ : Fin m → ℂ) (j : Fin m) :
    vandermonde ζ Finset.univ ^ 2
      = (∏ i ∈ Finset.univ.erase j, (ζ j - ζ i)) ^ 2
        * vandermonde ζ (Finset.univ.erase j) ^ 2 := by
  have hBB : (∏ b ∈ Finset.Ioi j, (ζ b - ζ j)) ^ 2
      = (∏ b ∈ Finset.Ioi j, (ζ j - ζ b)) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun b _ => by ring
  rw [vandermonde_erase ζ j, prod_erase_split ζ j, mul_pow, mul_pow, mul_pow, hBB]

/-- The rank-`(m-1)` profile collapses to a rank-one sum at the reflected roots. -/
theorem faceProfile_pred_eq (hζ : IsFaceRoots m c ζ) (hm : 2 ≤ m) (hc : c ≠ 0) :
    faceProfile ζ (m - 1)
      = (-1) ^ (m * (m - 1) / 2)
        * ∑ j : Fin m, Complex.exp (-ζ j) * ((m : ℂ) * ζ j ^ (m - 1))⁻¹ := by
  classical
  have hm0 : m ≠ 0 := by omega
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  rw [faceProfile, powersetCard_pred hm0,
    Finset.sum_image fun a _ b _ h => erase_univ_injective h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hzj : ζ j ≠ 0 := hζ.root_ne_zero hc j
  have hP : ((m : ℂ) * ζ j ^ (m - 1)) ≠ 0 := mul_ne_zero hmC (pow_ne_zero _ hzj)
  have hA : vandermonde ζ (Finset.univ.erase j) ≠ 0 := vandermonde_ne_zero hζ _
  have hsum : ∑ i ∈ Finset.univ.erase j, ζ i = -ζ j := by
    have h0 := hζ.sum_eq_zero hm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h0
    linear_combination h0
  have hprodinv : ∏ i ∈ Finset.univ.erase j, ((m : ℂ) * ζ i ^ (m - 1))⁻¹
      = (∏ i : Fin m, ((m : ℂ) * ζ i ^ (m - 1)))⁻¹ * ((m : ℂ) * ζ j ^ (m - 1)) := by
    rw [Finset.prod_inv_distrib, ← Finset.mul_prod_erase Finset.univ
        (fun i : Fin m => (m : ℂ) * ζ i ^ (m - 1)) (Finset.mem_univ j),
      mul_inv, mul_right_comm, inv_mul_cancel₀ hP, one_mul]
  have hD2 : vandermonde ζ Finset.univ ^ 2
      = ((m : ℂ) * ζ j ^ (m - 1)) ^ 2 * vandermonde ζ (Finset.univ.erase j) ^ 2 := by
    rw [vandermonde_erase_sq ζ j, hζ.prod_sub_erase hm0 j]
  rw [hsum, hprodinv, prod_deriv_eq hζ hm0, hD2, mul_inv, neg_one_pow_inv]
  field_simp

/-- `-ζ` enumerates the roots of `z ^ m + (-1)^m c`. -/
theorem IsFaceRoots.neg_roots (hζ : IsFaceRoots m c ζ) :
    IsFaceRoots m ((-1) ^ m * c) (fun i => -ζ i) where
  pow_eq i := by rw [neg_pow, hζ.pow_eq i]; ring
  inj a b h := hζ.inj (neg_injective h)

theorem inv_mul_neg_pow (a x : ℂ) (k : ℕ) :
    (a * x ^ k)⁻¹ = (-1) ^ k * (a * (-x) ^ k)⁻¹ := by
  have hne : ((-1 : ℂ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have key : ∀ y : ℂ, ((-1 : ℂ)) ^ k * (((-1 : ℂ)) ^ k * y)⁻¹ = y⁻¹ := fun y => by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [show a * (-x) ^ k = ((-1 : ℂ)) ^ k * (a * x ^ k) from by rw [neg_pow]; ring, key]

/-- `eq:repeated-exterior` at rank `m-1`: the profile is the rank-one profile of the reflected
face, up to the sign `(-1)^{m(m-1)/2 + m - 1}`. -/
theorem faceProfile_pred (hζ : IsFaceRoots m c ζ) (hm : 2 ≤ m) (hc : c ≠ 0) :
    faceProfile ζ (m - 1)
      = (-1) ^ (m * (m - 1) / 2 + (m - 1)) * mlSeries m ((-1) ^ m * c) := by
  have hm0 : m ≠ 0 := by omega
  have hc' : ((-1 : ℂ)) ^ m * c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hc
  have hstep : ∑ j : Fin m, Complex.exp (-ζ j) * ((m : ℂ) * ζ j ^ (m - 1))⁻¹
      = (-1) ^ (m - 1) * faceProfile (fun i => -ζ i) 1 := by
    rw [faceProfile_one_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inv_mul_neg_pow ((m : ℂ)) (ζ j) (m - 1)]
    ring
  rw [faceProfile_pred_eq hζ hm hc, hstep, faceProfile_one hζ.neg_roots hm0 hc', pow_add]
  ring

/-- `eq:repeated-exterior` at rank `m-1`, normalized: `𝒥_{m-1}(λ)/𝒥_{m-1}(0) = Φ_m((-1)^m λ)`. -/
theorem faceProfile_pred_div (hζ : IsFaceRoots m c ζ) (hm : 2 ≤ m) (hc : c ≠ 0) :
    faceProfile ζ (m - 1) / ((-1) ^ (m * (m - 1) / 2 + (m - 1)) * mlSeries m 0)
      = Phi m ((-1) ^ m * c) := by
  have hne : ((-1 : ℂ)) ^ (m * (m - 1) / 2 + (m - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [faceProfile_pred hζ hm hc, mlSeries_zero, mul_div_mul_left _ _ hne, div_div_eq_mul_div,
    div_one, Phi_eq_mlSeries]
  ring

/-- For even `m` the two normalized laws of `eq:repeated-exterior` coincide: the reflection
`λ ↦ (-1)^m λ` is the identity. -/
theorem faceProfile_pred_div_of_even (hζ : IsFaceRoots m c ζ) (hm : 2 ≤ m) (hc : c ≠ 0)
    (he : Even m) :
    faceProfile ζ (m - 1) / ((-1) ^ (m * (m - 1) / 2 + (m - 1)) * mlSeries m 0)
      = faceProfile ζ 1 / mlSeries m 0 := by
  rw [faceProfile_pred_div hζ hm hc, faceProfile_one_div hζ (by omega) hc, he.neg_one_pow, one_mul]

/-- At `m = 2` the two ranks are the same rank, and the two laws agree: the sign is `+1` and
the reflection is the identity. -/
theorem faceProfile_pred_two {ζ : Fin 2 → ℂ} (hζ : IsFaceRoots 2 c ζ) (hc : c ≠ 0) :
    faceProfile ζ (2 - 1) = faceProfile ζ 1 ∧ faceProfile ζ (2 - 1) = mlSeries 2 c := by
  refine ⟨rfl, ?_⟩
  rw [faceProfile_pred hζ le_rfl hc]
  norm_num

end NewtonBoundary

