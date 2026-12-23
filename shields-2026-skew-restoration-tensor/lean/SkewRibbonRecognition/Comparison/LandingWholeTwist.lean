-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWholeTwist.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWholeTwist.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWholeTwist.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.PowerSeries.Expand
import SkewRibbonRecognition.Comparison.ResponseMap
import SkewRibbonRecognition.Comparison.RowRecordSection
import SkewRibbonRecognition.Comparison.TwoKindCrossing

/-!
# The substitution of a power series for a coordinate, on response series

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`: the
step "replacing `R_0` by `R(u)` in the whole rational compiler is exact through `M`".

For a ring map `ψ : K →+* K'⟦u⟧` (a coefficient substitution that lands in series), the twist
`uTwist ψ : K⟦u⟧ → K'⟦u⟧`, `∑ a_n u^n ↦ ∑ u^n ψ(a_n)`, is a ring map fixing `u` (`uTwistHom`).
Twisting a series in `z` by `expand r ∘ ψ` twists each dissection
`ℋ_d(u) = ∑ h_{n r + d} u^n`, `d < r`, by `ψ` (`respSeries_twist`), so the fixed block, the left
record, the row record and the responses `Λ`, `Θ` of the twisted alphabet are the twists of the
responses (`fixedBlock_transport`, `leftRecord_transport`, `rowRecordAt_transport`,
`ordinaryFP_transport`, `ordinaryFG_transport`).  The coefficients of the twist are
`coeff_uTwist`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Twist

variable {K K' : Type*} [CommRing K] [CommRing K']

/-- The twist of a series by `ψ : K →+* K'⟦u⟧`: `∑ a_n u^n ↦ ∑ u^n ψ(a_n)`. -/
noncomputable def uTwist (ψ : K →+* K'⟦X⟧) (f : K⟦X⟧) : K'⟦X⟧ :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1), coeff (n - m) (ψ (coeff m f))

theorem coeff_uTwist (ψ : K →+* K'⟦X⟧) (f : K⟦X⟧) (n : ℕ) :
    coeff n (uTwist ψ f) = ∑ m ∈ Finset.range (n + 1), coeff (n - m) (ψ (coeff m f)) :=
  coeff_mk _ _

/-- The truncated form: `u^m ψ(a_m)` summed over `m < N` computes the twist below `N`. -/
theorem coeff_uTwist_trunc (ψ : K →+* K'⟦X⟧) (f : K⟦X⟧) {n N : ℕ} (h : n < N) :
    coeff n (uTwist ψ f) = coeff n (∑ m ∈ Finset.range N, X ^ m * ψ (coeff m f)) := by
  rw [coeff_uTwist, map_sum]
  simp only [coeff_X_pow_mul']
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

theorem coeff_mul_congr {R : Type*} [CommRing R] (P Q Q' : R⟦X⟧) (n : ℕ)
    (h : ∀ i ≤ n, coeff i Q = coeff i Q') : coeff n (P * Q) = coeff n (P * Q') := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [h x.2 (by omega)]

theorem uTwist_add (ψ : K →+* K'⟦X⟧) (f g : K⟦X⟧) :
    uTwist ψ (f + g) = uTwist ψ f + uTwist ψ g := by
  ext n
  simp only [coeff_uTwist, map_add, Finset.sum_add_distrib]

theorem uTwist_zero (ψ : K →+* K'⟦X⟧) : uTwist ψ 0 = 0 := by
  ext n; simp [coeff_uTwist]

theorem uTwist_C_mul (ψ : K →+* K'⟦X⟧) (a : K) (g : K⟦X⟧) :
    uTwist ψ (C a * g) = ψ a * uTwist ψ g := by
  ext n
  rw [coeff_mul_congr (ψ a) (uTwist ψ g)
    (∑ m ∈ Finset.range (n + 1), X ^ m * ψ (coeff m g)) n
    (fun i hi => coeff_uTwist_trunc ψ g (by omega)),
    coeff_uTwist_trunc ψ (C a * g) (Nat.lt_succ_self n)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_C_mul, map_mul]
  ring

theorem uTwist_X_mul (ψ : K →+* K'⟦X⟧) (g : K⟦X⟧) :
    uTwist ψ (X * g) = X * uTwist ψ g := by
  ext n
  rcases n with _ | n
  · simp [coeff_uTwist]
  · rw [coeff_succ_X_mul, coeff_uTwist, coeff_uTwist, Finset.sum_range_succ' _ (n + 1)]
    simp only [coeff_zero_X_mul, map_zero, Nat.sub_zero, add_zero, coeff_succ_X_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 2
    omega

theorem uTwist_one (ψ : K →+* K'⟦X⟧) : uTwist ψ 1 = 1 := by
  ext n
  rw [coeff_uTwist, Finset.sum_eq_single 0]
  · simp [coeff_one]
  · intro m _ hm
    simp [coeff_one, hm]
  · simp

theorem uTwist_X_pow_mul (ψ : K →+* K'⟦X⟧) (q : ℕ) (g : K⟦X⟧) :
    uTwist ψ (X ^ q * g) = X ^ q * uTwist ψ g := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ', mul_assoc, uTwist_X_mul, ih, pow_succ', mul_assoc]

theorem uTwist_coeff_congr (ψ : K →+* K'⟦X⟧) (f f' : K⟦X⟧) (n : ℕ)
    (h : ∀ m ≤ n, coeff m f = coeff m f') : coeff n (uTwist ψ f) = coeff n (uTwist ψ f') := by
  rw [coeff_uTwist, coeff_uTwist]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [h m (by simp at hm; omega)]

/-- The twist is multiplicative. -/
theorem uTwist_mul (ψ : K →+* K'⟦X⟧) (f g : K⟦X⟧) :
    uTwist ψ (f * g) = uTwist ψ f * uTwist ψ g := by
  ext n
  set p : K⟦X⟧ := ∑ k ∈ Finset.range (n + 1), C (coeff k f) * X ^ k with hp
  have hpc : ∀ m ≤ n, coeff m p = coeff m f := by
    intro m hm
    rw [hp, map_sum]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
    rw [if_pos (by omega)]
  have h1 : coeff n (uTwist ψ (f * g)) = coeff n (uTwist ψ (p * g)) := by
    refine uTwist_coeff_congr ψ _ _ n fun m hm => ?_
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hpc x.1 (by omega)]
  have key : ∀ q : K⟦X⟧, uTwist ψ (p * q) = (∑ k ∈ Finset.range (n + 1), ψ (coeff k f) * X ^ k) *
      uTwist ψ q := by
    intro q
    have hsum : ∀ (S : Finset ℕ) (F : ℕ → K⟦X⟧),
        uTwist ψ (∑ k ∈ S, F k) = ∑ k ∈ S, uTwist ψ (F k) := fun S F =>
      map_sum (AddMonoidHom.mk' (uTwist ψ) (uTwist_add ψ)) F S
    rw [hp, Finset.sum_mul, hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, uTwist_C_mul, uTwist_X_pow_mul]
    ring
  have hpt : uTwist ψ p = ∑ k ∈ Finset.range (n + 1), ψ (coeff k f) * X ^ k := by
    have := key 1
    rwa [mul_one, uTwist_one, mul_one] at this
  rw [h1, key, ← hpt, mul_comm (uTwist ψ p), mul_comm (uTwist ψ f)]
  exact (coeff_mul_congr (uTwist ψ g) _ _ n fun i hi =>
    uTwist_coeff_congr ψ _ _ i fun m hm => (hpc m (by omega)).symm).symm

/-- The twist as a ring map. -/
noncomputable def uTwistHom (ψ : K →+* K'⟦X⟧) : K⟦X⟧ →+* K'⟦X⟧ where
  toFun := uTwist ψ
  map_one' := uTwist_one ψ
  map_mul' := uTwist_mul ψ
  map_zero' := uTwist_zero ψ
  map_add' := uTwist_add ψ

theorem uTwistHom_apply (ψ : K →+* K'⟦X⟧) (f : K⟦X⟧) : uTwistHom ψ f = uTwist ψ f := rfl

theorem uTwistHom_X (ψ : K →+* K'⟦X⟧) : uTwistHom ψ X = X := by
  have := uTwist_X_mul ψ 1
  rw [mul_one, uTwist_one, mul_one] at this
  exact this

theorem uTwistHom_C (ψ : K →+* K'⟦X⟧) (a : K) : uTwistHom ψ (C a) = ψ a := by
  have := uTwist_C_mul ψ a 1
  rw [mul_one, uTwist_one, mul_one] at this
  exact this

theorem coeff_respSeries (h : ℤ → K) (r : ℕ) (d : ℤ) (n : ℕ) :
    coeff n (respSeries h r d) = h ((n : ℤ) * r + d) := coeff_mk _ _

/-- **The dissection of a twisted series.**  Twisting a series in `z` by `ψ` and `u = z^r`
(`uTwist` of `expand r ∘ ψ`) twists each dissection `ℋ_d(u) = ∑_n h_{n r + d} u^n`, `d < r`, by
`ψ` (`uTwist`). -/
theorem respSeries_twist (ψ : K →+* K'⟦X⟧) (r : ℕ) (hr : r ≠ 0) (f : K⟦X⟧) (d : ℤ)
    (hd : d < r) :
    respSeries (alphabet (uTwist ((PowerSeries.expand r hr).toRingHom.comp ψ) f)) r d
      = uTwist ψ (respSeries (alphabet f) r d) := by
  ext n
  rw [coeff_respSeries, coeff_uTwist]
  have hr0 : 0 < r := Nat.pos_of_ne_zero hr
  simp only [coeff_respSeries]
  by_cases hN : 0 ≤ (n : ℤ) * r + d
  · rw [alphabet, if_pos hN, coeff_uTwist]
    obtain ⟨N, hNz⟩ := Int.eq_ofNat_of_zero_le hN
    rw [hNz, Int.toNat_natCast]
    simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, coeff_expand]
    set g : ℕ → K'  := fun j => if r ∣ N - j then coeff ((N - j) / r) (ψ (coeff j f)) else 0
      with hg
    set G : ℕ → K' := fun m => coeff (n - m) (ψ (alphabet f ((m : ℤ) * r + d))) with hG
    have hGg : ∀ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ => 0 ≤ (m : ℤ) * r + d),
        G m = g (((m : ℤ) * r + d).toNat) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      obtain ⟨hm1, hm0⟩ := hm
      have hm' : m ≤ n := by omega
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hm0
      rw [hj, Int.toNat_natCast]
      have hjN : j ≤ N := by
        have : (m : ℤ) * r ≤ (n : ℤ) * r := by
          have : (m : ℤ) ≤ n := by exact_mod_cast hm'
          exact Int.mul_le_mul_of_nonneg_right this (by positivity)
        omega
      have hNj : N - j = (n - m) * r := by
        zify [hjN, hm']
        linear_combination hNz.symm - hj.symm
      rw [hG, hg]
      simp only
      rw [hNj, if_pos (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ hr0, alphabet, if_pos hm0, hj,
        Int.toNat_natCast]
    have hGz : ∀ m ∈ Finset.range (n + 1), m ∉ (Finset.range (n + 1)).filter
        (fun m : ℕ => 0 ≤ (m : ℤ) * r + d) → G m = 0 := by
      intro m hm hm2
      have hm0 : ¬ 0 ≤ (m : ℤ) * r + d := fun h => hm2 (Finset.mem_filter.mpr ⟨hm, h⟩)
      rw [hG]
      simp only
      rw [alphabet, if_neg hm0, map_zero, map_zero]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hGz,
      Finset.sum_congr rfl hGg]
    have hinj : Set.InjOn (fun m : ℕ => ((m : ℤ) * r + d).toNat)
        ((Finset.range (n + 1)).filter (fun m : ℕ => 0 ≤ (m : ℤ) * r + d) : Finset ℕ) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range] at ha hb hab
      have h1 : ((a : ℤ) * r + d) = (b : ℤ) * r + d := by omega
      have : (a : ℤ) = b := by
        have := Int.eq_of_mul_eq_mul_right (by positivity : (r : ℤ) ≠ 0) (by linarith : (a : ℤ) * r = b * r)
        exact this
      exact_mod_cast this
    rw [← Finset.sum_image (g := fun m : ℕ => ((m : ℤ) * r + d).toNat) (f := g) hinj]
    refine Finset.sum_subset ?_ ?_ |>.symm
    · intro j hj
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_filter, Finset.mem_range] at hm
      rw [Finset.mem_range]
      have : (m : ℤ) * r ≤ (n : ℤ) * r := by
        have : (m : ℤ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
        exact Int.mul_le_mul_of_nonneg_right this (by positivity)
      omega
    · intro j hj hjn
      by_cases hdv : r ∣ N - j
      · exfalso
        obtain ⟨q, hq⟩ := hdv
        rw [Finset.mem_range] at hj
        have hNz' : (N : ℤ) = n * r + d := hNz.symm
        have hq' : (N : ℤ) - j = q * r := by
          have := congrArg (fun x : ℕ => (x : ℤ)) hq
          rw [Nat.cast_sub (by omega)] at this
          rw [this]; push_cast; ring
        have e : ((n : ℤ) - q) * r + d = (j : ℤ) := by linear_combination hNz + hq'
        have hqn : q ≤ n := by
          by_contra hqn
          have h1 : (n + 1) * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
          have h2 : (((n + 1) * r : ℕ) : ℤ) ≤ ((q * r : ℕ) : ℤ) := by exact_mod_cast h1
          push_cast at h2
          nlinarith
        apply hjn
        rw [Finset.mem_image]
        refine ⟨n - q, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          push_cast [hqn]
          omega
        · push_cast [hqn]
          rw [e]; simp
      · rw [if_neg hdv]
  · rw [alphabet, if_neg hN, Finset.sum_eq_zero]
    intro m hm
    have hm' : m ≤ n := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hm
    rw [alphabet, if_neg (by
      have : (m : ℤ) * r ≤ (n : ℤ) * r := by
        have : (m : ℤ) ≤ n := by exact_mod_cast hm'
        exact Int.mul_le_mul_of_nonneg_right this (by positivity)
      omega), map_zero, map_zero]

end Twist

section Transport

variable {K K' : Type*} [CommRing K] [CommRing K'] (θ : K⟦X⟧ →+* K'⟦X⟧) {r : ℕ} {k : ℕ}
  (h : ℤ → K) (h' : ℤ → K')

/-- A ring map on series of the coordinate ring carries the fixed block of one alphabet to that of
another when it carries each dissection. -/
theorem fixedBlock_transport (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c, B₀ b - C₀ c < r)
    (hresp : ∀ d : ℤ, d < (r : ℤ) → respSeries h' r d = θ (respSeries h r d)) :
    fixedBlock h' r B₀ C₀ = (fixedBlock h r B₀ C₀).map θ := by
  ext b c; simp [fixedBlock, hresp _ (hBC b c)]

theorem leftRecord_transport (s : ℤ) (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c, B₀ b - C₀ c < r)
    (hsC : ∀ c, s - C₀ c < r) (hresp : ∀ d : ℤ, d < (r : ℤ) → respSeries h' r d = θ (respSeries h r d))
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (b : Fin k) :
    leftRecord h' r s B₀ C₀ b = θ (leftRecord h r s B₀ C₀ b) := by
  unfold leftRecord
  rw [fixedBlock_transport θ h h' B₀ C₀ hBC hresp, ← map_nonsing_inv θ _ hD]
  simp only [vecMul, dotProduct, map_sum, map_mul, Matrix.map_apply, hresp _ (hsC _)]

theorem rowRecordAt_transport (s : ℤ) (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c, B₀ b - C₀ c < r)
    (hsC : ∀ c, s - C₀ c < r) (hresp : ∀ d : ℤ, d < (r : ℤ) → respSeries h' r d = θ (respSeries h r d))
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (β : ℤ) :
    rowRecordAt h' r s B₀ C₀ β = θ (rowRecordAt h r s B₀ C₀ β) := by
  unfold rowRecordAt
  split_ifs
  · exact leftRecord_transport θ h h' s B₀ C₀ hBC hsC hresp hD _
  · simp

theorem lambdaSeries_transport (hθX : θ X = X) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hBC : ∀ b c, B₀ b - C₀ c < r) (hsC : ∀ c, s - C₀ c < r)
    (hresp : ∀ d : ℤ, d < (r : ℤ) → respSeries h' r d = θ (respSeries h r d))
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (b : ℤ) :
    lambdaSeries h' r s B₀ C₀ b = θ (lambdaSeries h r s B₀ C₀ b) := by
  unfold lambdaSeries lambdaBase
  split_ifs <;> simp [rowRecordAt_transport θ h h' s B₀ C₀ hBC hsC hresp hD, hθX]

theorem ordinaryFP_transport (hθX : θ X = X) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hBC : ∀ b c, B₀ b - C₀ c < r) (hsC : ∀ c, s - C₀ c < r)
    (hresp : ∀ d : ℤ, d < (r : ℤ) → respSeries h' r d = θ (respSeries h r d))
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (i : ℤ) :
    ordinaryFP h' r s δ B₀ C₀ i = θ (ordinaryFP h r s δ B₀ C₀ i) :=
  lambdaSeries_transport θ h h' hθX s B₀ C₀ hBC hsC hresp hD _

theorem ordinaryFG_transport (s δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hBC : ∀ b c, B₀ b - C₀ c < r) (hsC : ∀ c, s - C₀ c < r)
    (hresp : ∀ d : ℤ, d < (r : ℤ) → respSeries h' r d = θ (respSeries h r d))
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (j : ℤ) (hs : s - (j - δ) < r)
    (hB : ∀ b, B₀ b - (j - δ) < r) :
    ordinaryFG h' r s δ B₀ C₀ j = θ (ordinaryFG h r s δ B₀ C₀ j) := by
  unfold ordinaryFG thetaSeries
  rw [hresp _ hs, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [leftRecord_transport θ h h' s B₀ C₀ hBC hsC hresp hD, hresp _ (hB b), map_mul]

end Transport

end SkewRibbonRecognition.Comparison
