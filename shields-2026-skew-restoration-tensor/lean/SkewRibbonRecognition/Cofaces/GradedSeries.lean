-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/GradedSeries.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/GradedSeries.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/GradedSeries.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Series graded by the weights of the returned letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("grade independent
coarse letters by `wt_c(H_i) = i`, holding the neutral fine coordinates fixed"): over a ring map
`f : A → B` and letters `R_1, …, R_M ∈ B`, the set `Sq q` of values at the letters of weighted
homogeneous polynomials of weight `q` over `A`; a series is graded when its `u^q` coefficient lies in
`Sq q`.  Graded series are closed under sums, products, constants from `A` and inverses of a series
with nonzero constant term in `f(A)`.

* `Sq`, `Graded`; `graded_add`, `graded_mul`, `graded_C`, `graded_inv`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries MvPolynomial

section Graded

variable {A B : Type*} [Field A] [Field B] (f : A →+* B) {ι : Type*} (wt : ι → ℕ) (R : ι → B)

/-- Values at the letters of weighted homogeneous polynomials of weight `q`, `wt R_i = i + 1`. -/
def Sq (q : ℕ) : Set B :=
  {y | ∃ P : MvPolynomial ι A, IsWeightedHomogeneous wt P q ∧
    MvPolynomial.eval₂ f R P = y}

variable {f wt R}

theorem Sq_zero (q : ℕ) : (0 : B) ∈ Sq f wt R q :=
  ⟨0, isWeightedHomogeneous_zero A wt q, by simp⟩

theorem Sq_add {q : ℕ} {y z : B} (hy : y ∈ Sq f wt R q) (hz : z ∈ Sq f wt R q) : y + z ∈ Sq f wt R q := by
  obtain ⟨P, hP, rfl⟩ := hy
  obtain ⟨Q, hQ, rfl⟩ := hz
  exact ⟨P + Q, hP.add hQ, by simp⟩

theorem Sq_neg {q : ℕ} {y : B} (hy : y ∈ Sq f wt R q) : -y ∈ Sq f wt R q := by
  obtain ⟨P, hP, rfl⟩ := hy
  refine ⟨-P, ?_, map_neg (MvPolynomial.eval₂Hom f R) P⟩
  have := (isWeightedHomogeneous_C wt (-1 : A)).mul hP
  simpa using this

theorem Sq_mul {i j : ℕ} {y z : B} (hy : y ∈ Sq f wt R i) (hz : z ∈ Sq f wt R j) :
    y * z ∈ Sq f wt R (i + j) := by
  obtain ⟨P, hP, rfl⟩ := hy
  obtain ⟨Q, hQ, rfl⟩ := hz
  exact ⟨P * Q, hP.mul hQ, by simp⟩

theorem Sq_const (a : A) : f a ∈ Sq f wt R 0 :=
  ⟨MvPolynomial.C a, isWeightedHomogeneous_C _ _, by simp⟩

theorem Sq_letter (i : ι) : R i ∈ Sq f wt R (wt i) :=
  ⟨MvPolynomial.X i, isWeightedHomogeneous_X A wt i, by simp⟩

theorem Sq_sum {q : ℕ} {ι : Type*} (S : Finset ι) (g : ι → B) (h : ∀ i ∈ S, g i ∈ Sq f wt R q) :
    ∑ i ∈ S, g i ∈ Sq f wt R q := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Sq_zero q
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact Sq_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Sq_pow {w : ℕ} {y : B} (hy : y ∈ Sq f wt R w) (n : ℕ) : y ^ n ∈ Sq f wt R (n * w) := by
  induction n with
  | zero => simpa using Sq_const (f := f) (wt := wt) (R := R) (1 : A)
  | succ n ih =>
    rw [pow_succ]
    have := Sq_mul ih hy
    rwa [show n * w + w = (n + 1) * w by ring] at this

theorem Sq_prod {ι' : Type*} (S : Finset ι') (y : ι' → B) (w : ι' → ℕ)
    (h : ∀ o ∈ S, y o ∈ Sq f wt R (w o)) : ∏ o ∈ S, y o ∈ Sq f wt R (∑ o ∈ S, w o) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Sq_const (f := f) (wt := wt) (R := R) (1 : A)
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Sq_mul (h a (Finset.mem_insert_self _ _)) (ih fun o ho => h o (Finset.mem_insert_of_mem ho))

/-- A series is graded when its `u^q` coefficient lies in `Sq q`. -/
def Graded (f : A →+* B) (wt : ι → ℕ) (R : ι → B) (F : PowerSeries B) : Prop :=
  ∀ q, PowerSeries.coeff q F ∈ Sq f wt R q

theorem graded_add {F G : PowerSeries B} (hF : Graded f wt R F) (hG : Graded f wt R G) :
    Graded f wt R (F + G) := fun q => by
  rw [map_add]; exact Sq_add (hF q) (hG q)

theorem graded_neg {F : PowerSeries B} (hF : Graded f wt R F) : Graded f wt R (-F) := fun q => by
  rw [map_neg]; exact Sq_neg (hF q)

theorem graded_sub {F G : PowerSeries B} (hF : Graded f wt R F) (hG : Graded f wt R G) :
    Graded f wt R (F - G) := by
  rw [sub_eq_add_neg]; exact graded_add hF (graded_neg hG)

theorem graded_mul {F G : PowerSeries B} (hF : Graded f wt R F) (hG : Graded f wt R G) :
    Graded f wt R (F * G) := fun q => by
  rw [PowerSeries.coeff_mul]
  refine Sq_sum _ _ fun p hp => ?_
  have := Finset.mem_antidiagonal.mp hp
  rw [← this]
  exact Sq_mul (hF p.1) (hG p.2)

theorem graded_C (a : A) : Graded f wt R (PowerSeries.C (f a)) := fun q => by
  rw [PowerSeries.coeff_C]
  split_ifs with h
  · subst h; exact Sq_const a
  · exact Sq_zero q

theorem graded_one : Graded f wt R (1 : PowerSeries B) := by
  have := graded_C (f := f) (wt := wt) (R := R) 1
  simpa using this

theorem graded_sum {ι : Type*} (S : Finset ι) (g : ι → PowerSeries B)
    (h : ∀ i ∈ S, Graded f wt R (g i)) : Graded f wt R (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro q; simpa using Sq_zero q
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact graded_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **The inverse of a graded series with constant term in `f(A)^×` is graded.** -/
theorem graded_inv {F : PowerSeries B} (hF : Graded f wt R F) (a : A)
    (h0 : PowerSeries.constantCoeff F = f a) : Graded f wt R F⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [PowerSeries.coeff_inv]
    have hinv : (PowerSeries.constantCoeff F)⁻¹ = f a⁻¹ := by
      rw [h0, map_inv₀]
    split_ifs with hn
    · subst hn; rw [hinv]; exact Sq_const a⁻¹
    · rw [hinv]
      have hs : ∑ x ∈ Finset.antidiagonal n with x.2 < n,
          PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 F⁻¹ ∈ Sq f wt R n := by
        refine Sq_sum _ _ fun p hp => ?_
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_antidiagonal.mp h1.1
        rw [← h2]
        exact Sq_mul (hF p.1) (ih p.2 h1.2)
      have hneg := Sq_neg hs
      have := Sq_mul (Sq_const (f := f) (wt := wt) (R := R) a⁻¹) hneg
      rw [← Finset.sum_filter]
      simpa [mul_neg, zero_add] using this

/-- **Distinct weight components are independent.**  If the letters are algebraically independent
over `A` (`eval₂` injective), a vanishing sum of elements of `Sq p` over distinct weights has every
summand zero. -/
theorem Sq_sum_eq_zero (hinj : Function.Injective (MvPolynomial.eval₂ f R)) (S : Finset ℕ)
    (y : ℕ → B) (hy : ∀ p ∈ S, y p ∈ Sq f wt R p) (h : ∑ p ∈ S, y p = 0) : ∀ p ∈ S, y p = 0 := by
  classical
  choose! P hP hPy using hy
  have hsum : ∑ p ∈ S, P p = 0 := by
    apply hinj
    have : MvPolynomial.eval₂ f R (∑ p ∈ S, P p) = ∑ p ∈ S, y p := by
      have := map_sum (MvPolynomial.eval₂Hom f R) P S
      simp only [MvPolynomial.coe_eval₂Hom] at this
      rw [this]
      exact Finset.sum_congr rfl fun p hp => hPy p hp
    rw [this, h]; simp
  intro p0 hp0
  have hmem : ∀ p ∈ S, P p ∈ weightedHomogeneousSubmodule A wt p :=
    fun p hp => (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (hP p hp)
  have e : weightedHomogeneousComponent wt p0 (∑ p ∈ S, P p) = P p0 := by
    rw [map_sum, Finset.sum_eq_single p0]
    · rw [weightedHomogeneousComponent_of_mem (hmem p0 hp0), if_pos rfl]
    · intro p hp hne
      rw [weightedHomogeneousComponent_of_mem (hmem p hp), if_neg (Ne.symm hne)]
    · intro hn; exact absurd hp0 hn
  rw [hsum, map_zero] at e
  rw [← hPy p0 hp0, ← e]
  simp

/-- **Components indexed by an order.**  If `y q ∈ Sq (K - q)` for `q ≤ K` and `y q = 0` beyond,
a vanishing sum over `q < N` has every summand zero. -/
theorem Sq_family_eq_zero (hinj : Function.Injective (MvPolynomial.eval₂ f R)) (K N : ℕ)
    (y : ℕ → B) (hy : ∀ q ∈ Finset.range N, q ≤ K → y q ∈ Sq f wt R (K - q))
    (hz : ∀ q ∈ Finset.range N, K < q → y q = 0) (h : ∑ q ∈ Finset.range N, y q = 0) :
    ∀ q ∈ Finset.range N, y q = 0 := by
  classical
  intro q hq
  by_cases hqK : q ≤ K
  · set S := (Finset.range N).filter (· ≤ K) with hS
    have hsum : ∑ q ∈ S, y q = 0 := by
      rw [← h, hS, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q hq => ?_
      by_cases hqK : q ≤ K
      · rw [if_pos hqK]
      · rw [if_neg hqK, hz q hq (by omega)]
    have hinjK : Set.InjOn (fun q => K - q) (S : Set ℕ) := fun a ha b hb hab => by
      have := (Finset.mem_filter.mp ha).2
      have := (Finset.mem_filter.mp hb).2
      simp only at hab
      omega
    have hsum2 : ∑ p ∈ S.image (fun q => K - q), y (K - p) = 0 := by
      rw [Finset.sum_image hinjK]
      rw [← hsum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have := (Finset.mem_filter.mp hq).2
      congr 1
      omega
    have key := Sq_sum_eq_zero hinj (S.image (fun q => K - q)) (fun p => y (K - p))
      (fun p hp => by
        obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hp
        have hq' := Finset.mem_filter.mp hqS
        have e : K - (K - q) = q := by omega
        rw [e]; exact hy q hq'.1 hq'.2) hsum2
    have := key (K - q) (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqK⟩, rfl⟩)
    have e : K - (K - q) = q := by omega
    simpa [e] using this
  · exact hz q hq (by omega)

/-- **A weight-`q` value reads only the letters of weight at most `q`.**  If a ring map `Φ`
carries `f` to `f'` and the letters of weight `≤ q` to `R'`, it carries `Sq q` into the
corresponding set for `f'`, `R'`.  (This justifies transferring the cutoff identity along an
embedding that is the identity only on the low letters.) -/
theorem Sq_map_low {B' : Type*} [Field B'] (f' : A →+* B') (R' : ι → B') (Φ : B →+* B')
    (hf : ∀ a, Φ (f a) = f' a) {q : ℕ} (hR : ∀ i, wt i ≤ q → Φ (R i) = R' i) {y : B}
    (hy : y ∈ Sq f wt R q) : Φ y ∈ Sq f' wt R' q := by
  classical
  obtain ⟨P, hP, rfl⟩ := hy
  refine ⟨P, hP, ?_⟩
  rw [MvPolynomial.eval₂_comp_left Φ f R P, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hP (MvPolynomial.mem_support_iff.mp hd)
  simp only [RingHom.comp_apply, hf]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : wt i ≤ q := by
    rw [Finsupp.weight_apply, Finsupp.sum] at hw
    have h1 : d i • wt i ≤ ∑ j ∈ d.support, d j • wt j :=
      Finset.single_le_sum (f := fun j => d j • wt j) (fun j _ => Nat.zero_le _) hi
    have h2 : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    simp only [smul_eq_mul] at h1 hw
    nlinarith
  simp [hR i hi']

/-- **A weight-`q` polynomial reads only the letters of weight at most `q`.** -/
theorem eval₂_eq_of_low {B' : Type*} [CommRing B'] (g : A →+* B') (R₁ R₂ : ι → B') {q : ℕ}
    {P : MvPolynomial ι A} (hP : IsWeightedHomogeneous wt P q)
    (h : ∀ i, wt i ≤ q → R₁ i = R₂ i) :
    MvPolynomial.eval₂ g R₁ P = MvPolynomial.eval₂ g R₂ P := by
  classical
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hP (MvPolynomial.mem_support_iff.mp hd)
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : wt i ≤ q := by
    rw [Finsupp.weight_apply, Finsupp.sum] at hw
    have h1 : d i • wt i ≤ ∑ j ∈ d.support, d j • wt j :=
      Finset.single_le_sum (f := fun j => d j • wt j) (fun j _ => Nat.zero_le _) hi
    have h2 : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    simp only [smul_eq_mul] at h1 hw
    nlinarith
  rw [h i hi']

end Graded

end SkewRibbonRecognition
