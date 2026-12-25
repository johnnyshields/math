/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Derivation
import SkewExistenceAyb.Placements.Quadratic
import SkewExistenceAyb.Reach.PrincipalSquare
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# `eq:ordered` after a common change of variable

`shields-2026-skew-existence-ayb.tex`, `subsec:natural-heads`: substituting `φ` in all three
exponents of `eq:ordered` replaces the directions by their linear combinations in the third
variable, and differentiating a transformed entry adds the two chain terms
`(a(u) ∂_u + a(v) ∂_v) X'` with `a = φ̇ / φ'`.

* `substXY_ordered`: the right side of `eq:ordered` commutes with the substitution.
* `dvf_substXY`: the chain rule for a derivation `∑ c_ℓ ∂_{h_ℓ}` on a transformed entry.
* `chainA_eq_zero`: the coefficients of `a` vanish where `φ` is the identity.
-/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Placements Finset
open PowerSeries (coeff X)

noncomputable section

section Ordered


variable {K : Type*} [Field K] {φ : PowerSeries K}

/-- One exponent substituted: `[z^j] f(φ)`. -/
private theorem coeff_subst_range (hφ : PowerSeries.constantCoeff φ = 0) (f : ℕ → K) (j : ℕ) :
    coeff j ((PowerSeries.mk f).subst φ) = ∑ s ∈ range (j + 1), powC φ j s * f s := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hφ),
    finsum_eq_sum_of_support_subset (s := range (j + 1))]
  · exact sum_congr rfl fun s _ => by
      rw [PowerSeries.coeff_mk, smul_eq_mul, mul_comm, powC]
  · intro s hs
    rw [coe_range, Set.mem_Iio]
    by_contra c
    refine hs ?_
    have z : coeff j (φ ^ s) = 0 := powC_of_lt hφ (show j < s by omega)
    change _ • _ = _
    rw [z, smul_zero]

/-- Substitution in the third exponent commutes with a convolution. -/
private theorem subst_conv (hφ : PowerSeries.constantCoeff φ = 0) (f g : ℕ → K) (k : ℕ) :
    ∑ r ∈ range (k + 1), powC φ k r * ∑ s ∈ range (r + 1), f s * g (r - s)
      = ∑ j ∈ range (k + 1), (∑ s ∈ range (j + 1), powC φ j s * f s)
          * ∑ u ∈ range (k - j + 1), powC φ (k - j) u * g u := by
  have e : PowerSeries.mk (fun r => ∑ s ∈ range (r + 1), f s * g (r - s))
      = PowerSeries.mk f * PowerSeries.mk g := by
    ext r
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact sum_congr rfl fun s _ => by rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rw [← coeff_subst_range hφ, e,
    PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero' hφ),
    PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun j _ => by rw [coeff_subst_range hφ, coeff_subst_range hφ]

/-- All three exponents substituted. -/
def subXYZ (φ : PowerSeries K) (G : ℕ → ℕ → ℕ → K) (a b k : ℕ) : K :=
  ∑ x ∈ range (a + 1), ∑ y ∈ range (b + 1), ∑ r ∈ range (k + 1),
    powC φ a x * powC φ b y * powC φ k r * G x y r

theorem substXY_transpose (M : ℕ → ℕ → K) (i j : ℕ) :
    substXY φ (fun p q => M q p) i j = substXY φ M j i := by
  unfold substXY
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring

/-- One convolution family of `eq:ordered`. -/
private theorem subXYZ_conv (hφ : PowerSeries.constantCoeff φ = 0) (M₁ M₂ : ℕ → ℕ → K)
    (a b k : ℕ) :
    subXYZ φ (fun x y r => ∑ p ∈ range (r + 1), M₁ x p * M₂ (r - p) y) a b k
      = ∑ p ∈ range (k + 1), substXY φ M₁ a p * substXY φ M₂ (k - p) b := by
  have key : ∀ x y : ℕ, ∑ r ∈ range (k + 1), powC φ a x * powC φ b y * powC φ k r
        * ∑ p ∈ range (r + 1), M₁ x p * M₂ (r - p) y
      = ∑ j ∈ range (k + 1), (powC φ a x * ∑ s ∈ range (j + 1), powC φ j s * M₁ x s)
          * (powC φ b y * ∑ u ∈ range (k - j + 1), powC φ (k - j) u * M₂ u y) := by
    intro x y
    have := subst_conv hφ (fun p => M₁ x p) (fun p => M₂ p y) k
    calc _ = powC φ a x * powC φ b y * ∑ r ∈ range (k + 1), powC φ k r
            * ∑ p ∈ range (r + 1), M₁ x p * M₂ (r - p) y := by
          rw [mul_sum]
          exact sum_congr rfl fun r _ => by ring
      _ = _ := by
          rw [this, mul_sum]
          exact sum_congr rfl fun j _ => by ring
  have rhs : ∀ j : ℕ, substXY φ M₁ a j * substXY φ M₂ (k - j) b
      = ∑ x ∈ range (a + 1), ∑ y ∈ range (b + 1),
          (powC φ a x * ∑ s ∈ range (j + 1), powC φ j s * M₁ x s)
          * (powC φ b y * ∑ u ∈ range (k - j + 1), powC φ (k - j) u * M₂ u y) := by
    intro j
    have e1 : substXY φ M₁ a j
        = ∑ x ∈ range (a + 1), powC φ a x * ∑ s ∈ range (j + 1), powC φ j s * M₁ x s := by
      unfold substXY
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun s _ => by ring
    have e2 : substXY φ M₂ (k - j) b
        = ∑ y ∈ range (b + 1),
            powC φ b y * ∑ u ∈ range (k - j + 1), powC φ (k - j) u * M₂ u y := by
      unfold substXY
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun u _ => by ring
    rw [e1, e2, sum_mul_sum]
  unfold subXYZ
  simp_rw [key, rhs]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

private theorem subXYZ_swap23 (G : ℕ → ℕ → ℕ → K) (a b k : ℕ) :
    subXYZ φ (fun x y r => G x r y) a b k = subXYZ φ G a k b := by
  unfold subXYZ
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun r _ => by ring

private theorem subXYZ_rot (G : ℕ → ℕ → ℕ → K) (a b k : ℕ) :
    subXYZ φ (fun x y r => G y r x) a b k = subXYZ φ G b k a := by
  unfold subXYZ
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun x _ => by ring

private theorem subXYZ_add (G G' : ℕ → ℕ → ℕ → K) (a b k : ℕ) :
    subXYZ φ (fun x y r => G x y r + G' x y r) a b k
      = subXYZ φ G a b k + subXYZ φ G' a b k := by
  simp only [subXYZ, mul_add, sum_add_distrib]

private theorem subXYZ_sub (G G' : ℕ → ℕ → ℕ → K) (a b k : ℕ) :
    subXYZ φ (fun x y r => G x y r - G' x y r) a b k
      = subXYZ φ G a b k - subXYZ φ G' a b k := by
  simp only [subXYZ, mul_sub, sum_sub_distrib]

/-- **`eq:ordered` substituted in all three exponents**: its right side is the same expression
in the transformed `C'` and `X'`. -/
theorem substXY_ordered (hφ : PowerSeries.constantCoeff φ = 0) (C Y : ℕ → ℕ → K)
    (a b k : ℕ) :
    subXYZ φ (fun x y r => linearPart C Y x y r + quadPart Y x y r) a b k
      = linearPart (substXY φ C) (substXY φ Y) a b k + quadPart (substXY φ Y) a b k := by
  -- the three convolution families
  have F1 : ∀ M₁ M₂ : ℕ → ℕ → K,
      subXYZ φ (fun x y r => ∑ p ∈ range (r + 1), M₁ x p * M₂ (r - p) y) a b k
        = ∑ p ∈ range (k + 1), substXY φ M₁ a p * substXY φ M₂ (k - p) b :=
    fun M₁ M₂ => subXYZ_conv hφ M₁ M₂ a b k
  have F2 : ∀ M₁ M₂ : ℕ → ℕ → K,
      subXYZ φ (fun x y r => ∑ p ∈ range (y + 1), M₁ x p * M₂ (y - p) r) a b k
        = ∑ p ∈ range (b + 1), substXY φ M₁ a p * substXY φ M₂ (b - p) k := fun M₁ M₂ =>
    (subXYZ_swap23 (fun x y r => ∑ p ∈ range (r + 1), M₁ x p * M₂ (r - p) y) a b k).trans
      (subXYZ_conv hφ M₁ M₂ a k b)
  have F3 : ∀ M₁ M₂ : ℕ → ℕ → K,
      subXYZ φ (fun x y r => ∑ p ∈ range (x + 1), M₁ (x - p) r * M₂ p y) a b k
        = ∑ p ∈ range (a + 1), substXY φ M₁ (a - p) k * substXY φ M₂ p b := by
    intro M₁ M₂
    have e : (fun x y r => ∑ p ∈ range (x + 1), M₁ (x - p) r * M₂ p y)
        = fun x y r => ∑ p ∈ range (x + 1), (fun i j => M₂ j i) y p * M₁ (x - p) r :=
      funext fun x => funext fun y => funext fun r => sum_congr rfl fun p _ => mul_comm _ _
    rw [e]
    refine (subXYZ_rot (fun y r x => ∑ p ∈ range (x + 1), (fun i j => M₂ j i) y p * M₁ (x - p) r)
      a b k).trans ((subXYZ_conv hφ (fun i j => M₂ j i) M₁ b k a).trans
        (sum_congr rfl fun p _ => ?_))
    rw [substXY_transpose, mul_comm]
  have F2' : subXYZ φ (fun x y r => ∑ p ∈ range (y + 1), Y x p * C r (y - p)) a b k
      = ∑ p ∈ range (b + 1), substXY φ Y a p * substXY φ C k (b - p) := by
    refine (F2 Y (fun i j => C j i)).trans (sum_congr rfl fun p _ => ?_)
    exact congrArg (_ * ·) (substXY_transpose C _ _)
  unfold linearPart quadPart
  simp only [sum_add_distrib, sum_sub_distrib, subXYZ_add, subXYZ_sub, F1, F2, F2', F3]

end Ordered

/-! ## The chain terms -/

section Chain

variable (s : Finset ℕ+) (c : ℕ+ → HField)

/-- The derivation `∑_ℓ c_ℓ ∂_{h_ℓ}`. -/
def dvf (z : HField) : HField := ∑ ℓ ∈ s, c ℓ * dh ℓ z

theorem dvf_zero : dvf s c 0 = 0 := by simp [dvf, dh_zero]

theorem dvf_one : dvf s c 1 = 0 := by simp [dvf, dh_one]

theorem dvf_add (x y : HField) : dvf s c (x + y) = dvf s c x + dvf s c y := by
  simp only [dvf, dh_add, mul_add, sum_add_distrib]

theorem dvf_mul (x y : HField) : dvf s c (x * y) = dvf s c x * y + x * dvf s c y := by
  simp only [dvf, dh_mul, sum_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun ℓ _ => by ring

theorem dvf_sum {ι : Type*} (t : Finset ι) (f : ι → HField) :
    dvf s c (∑ i ∈ t, f i) = ∑ i ∈ t, dvf s c (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [dvf_zero]
  | insert i t hi ih => rw [sum_insert hi, sum_insert hi, dvf_add, ih]

/-- The derivation applied to every coefficient. -/
def dser (f : PowerSeries HField) : PowerSeries HField :=
  PowerSeries.mk fun n => dvf s c (coeff n f)

theorem dser_mul (f g : PowerSeries HField) :
    dser s c (f * g) = dser s c f * g + f * dser s c g := by
  ext n
  simp only [dser, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul, dvf_sum, dvf_mul,
    sum_add_distrib]

theorem dser_one : dser s c 1 = 0 := by
  ext n
  simp only [dser, PowerSeries.coeff_mk, map_zero, PowerSeries.coeff_one]
  split_ifs
  · exact dvf_one s c
  · exact dvf_zero s c

theorem dser_pow (f : PowerSeries HField) (p : ℕ) :
    dser s c (f ^ p) = (p : PowerSeries HField) * f ^ (p - 1) * dser s c f := by
  induction p with
  | zero => simp [dser_one]
  | succ p ih =>
    rw [pow_succ, dser_mul, ih, Nat.add_sub_cancel]
    rcases p with _ | q
    · simp
    · rw [Nat.add_sub_cancel]
      push_cast
      ring

/-- The series `a = φ̇ / φ'` of the chain terms. -/
def chainA (φ : PowerSeries HField) : PowerSeries HField :=
  dser s c φ * (PowerSeries.derivative φ)⁻¹

variable {s c} {φ : PowerSeries HField}

theorem dvf_powC (h1 : coeff 1 φ = 1) (i p : ℕ) :
    dvf s c (powC φ i p)
      = ∑ n ∈ range (i + 1),
          coeff n (chainA s c φ) * (powC φ (i - n + 1) p * ((i - n : ℕ) + 1)) := by
  have d0 : PowerSeries.constantCoeff (PowerSeries.derivative φ) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative, h1]
    simp
  have e : dser s c (φ ^ p) = chainA s c φ * PowerSeries.derivative (φ ^ p) := by
    have inv := PowerSeries.inv_mul_cancel _ d0
    rw [dser_pow, PowerSeries.derivative_pow, chainA]
    linear_combination -((p : PowerSeries HField) * φ ^ (p - 1) * dser s c φ) * inv
  have := congrArg (coeff i) e
  rw [dser, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
  refine this.trans (sum_congr rfl fun n _ => ?_)
  rw [PowerSeries.coeff_derivative]
  rfl

/-- The coefficients of `a` vanish as long as `φ` is the identity. -/
theorem chainA_eq_zero {n : ℕ} (low : ∀ r ≤ n, coeff r φ = coeff r (X : PowerSeries HField)) :
    coeff n (chainA s c φ) = 0 := by
  rw [chainA, PowerSeries.coeff_mul]
  refine sum_eq_zero fun q hq => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hq
  have : coeff q.1 (dser s c φ) = 0 := by
    rw [dser, PowerSeries.coeff_mk, low _ (by omega), PowerSeries.coeff_X]
    split_ifs
    · exact dvf_one s c
    · exact dvf_zero s c
  rw [this, zero_mul]

/-- One chain term: `[u^i] a(u) ∂_u` of `∑_p φ(u)^p Y_p`. -/
private theorem chain_leg (hφ : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (Y : ℕ → HField) (i : ℕ) :
    ∑ p ∈ range (i + 1), dvf s c (powC φ i p) * Y p
      = ∑ n ∈ range (i + 1), coeff n (chainA s c φ) * (((i - n : ℕ) + 1) *
          ∑ p ∈ range (i - n + 1 + 1), powC φ (i - n + 1) p * Y p) := by
  simp_rw [dvf_powC h1, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · have : coeff 0 (chainA s c φ) = 0 :=
      chainA_eq_zero fun r hr => by
        rw [Nat.le_zero.mp hr, PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ,
          PowerSeries.coeff_zero_X]
    simp [this]
  have hn' := mem_range.mp hn
  rw [mul_sum, mul_sum]
  have short : ∑ p ∈ range (i - n + 1 + 1), coeff n (chainA s c φ)
        * (((i - n : ℕ) + 1 : HField) * (powC φ (i - n + 1) p * Y p))
      = ∑ p ∈ range (i + 1), coeff n (chainA s c φ)
        * (((i - n : ℕ) + 1 : HField) * (powC φ (i - n + 1) p * Y p)) := by
    refine sum_subset (range_mono (by omega)) fun p _ hp => ?_
    rw [mem_range] at hp
    rw [powC_of_lt hφ (show i - n + 1 < p by omega)]
    ring
  rw [short]
  exact sum_congr rfl fun p _ => by ring

/-- **The chain terms**: differentiating the transformed entry gives the transform of the
derivatives plus `(a(u) ∂_u + a(v) ∂_v) Y'`. -/
theorem dvf_substXY (hφ : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (Y : ℕ → ℕ → HField) (i l : ℕ) :
    dvf s c (substXY φ Y i l)
      = substXY φ (fun p q => dvf s c (Y p q)) i l
        + ∑ n ∈ range (i + 1), coeff n (chainA s c φ)
            * (((i - n : ℕ) + 1) * substXY φ Y (i - n + 1) l)
        + ∑ n ∈ range (l + 1), coeff n (chainA s c φ)
            * (((l - n : ℕ) + 1) * substXY φ Y i (l - n + 1)) := by
  have split : dvf s c (substXY φ Y i l)
      = substXY φ (fun p q => dvf s c (Y p q)) i l
        + ∑ p ∈ range (i + 1), dvf s c (powC φ i p) * (∑ q ∈ range (l + 1), powC φ l q * Y p q)
        + ∑ q ∈ range (l + 1), dvf s c (powC φ l q)
            * (∑ p ∈ range (i + 1), powC φ i p * Y p q) := by
    have third : ∑ q ∈ range (l + 1), dvf s c (powC φ l q)
          * (∑ p ∈ range (i + 1), powC φ i p * Y p q)
        = ∑ p ∈ range (i + 1), ∑ q ∈ range (l + 1),
            powC φ i p * dvf s c (powC φ l q) * Y p q := by
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun p _ => by ring
    rw [third]
    simp only [substXY, dvf_sum, dvf_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  have swap : ∀ j : ℕ, ∑ q ∈ range (j + 1), powC φ j q * (∑ p ∈ range (i + 1), powC φ i p * Y p q)
      = substXY φ Y i j := by
    intro j
    unfold substXY
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by ring
  have same : ∀ j : ℕ, ∑ p ∈ range (j + 1), powC φ j p * (∑ q ∈ range (l + 1), powC φ l q * Y p q)
      = substXY φ Y j l := by
    intro j
    unfold substXY
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun q _ => by ring
  rw [split, chain_leg hφ h1, chain_leg hφ h1]
  simp only [swap, same]

end Chain

end

end SkewExistenceAyb.OneShort
