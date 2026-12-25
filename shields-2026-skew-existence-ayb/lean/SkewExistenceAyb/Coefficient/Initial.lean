/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.LastCut.Main

/-!
# Primitive initial forms

The Laurent ordering used for the Gauss valuation in `lem:first-coefficient` of
`shields-2026-skew-existence-ayb.tex`.  A fraction of complete letters has a *unit initial form*
when its initial form, for the squared-index weight, is a ratio of polynomials that are primitive
at every rational prime.  This file closes that property under products, sums with a unique lowest
term and differences of distinct monomial ratios, and applies it to the differences of shifted row
caps and to the first coefficient at a fork.
-/

namespace SkewExistenceAyb.Coefficient

open SkewCofactorIndependence SkewCoframeRigidity.RowCap SkewCoframeRigidity.LastCut MvPolynomial

/-! ## Primitive polynomials and monomials -/

/-- The image of an integer polynomial that does not vanish modulo any prime. -/
def Prim (p : CompleteRing) : Prop :=
  ∃ n : Base.CompleteRing, integerLift n = p ∧
    ∀ ℓ : ℕ, ℓ.Prime → MvPolynomial.map (Int.castRingHom (ZMod ℓ)) n ≠ 0

theorem Prim.ne_zero {p : CompleteRing} (h : Prim p) : p ≠ 0 := by
  obtain ⟨n, rfl, hn⟩ := h
  intro h0
  have : n = 0 := integerLift_injective (by rw [h0, map_zero])
  exact hn 2 Nat.prime_two (by rw [this, map_zero])

theorem Prim.mul {p q : CompleteRing} (hp : Prim p) (hq : Prim q) : Prim (p * q) := by
  obtain ⟨n, rfl, hn⟩ := hp
  obtain ⟨m, rfl, hm⟩ := hq
  refine ⟨n * m, map_mul _ _ _, fun ℓ hℓ => ?_⟩
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  rw [map_mul]
  exact mul_ne_zero (hn ℓ hℓ) (hm ℓ hℓ)

theorem Prim.neg {p : CompleteRing} (hp : Prim p) : Prim (-p) := by
  obtain ⟨n, rfl, hn⟩ := hp
  exact ⟨-n, map_neg _ _, fun ℓ hℓ => by rw [map_neg]; exact neg_ne_zero.mpr (hn ℓ hℓ)⟩

/-- A monomial with coefficient one. -/
def Mono (p : CompleteRing) : Prop := ∃ e : ℕ+ →₀ ℕ, p = monomial e 1

theorem Mono.one : Mono 1 := ⟨0, rfl⟩

theorem Mono.mul {p q : CompleteRing} (hp : Mono p) (hq : Mono q) : Mono (p * q) := by
  obtain ⟨d, rfl⟩ := hp
  obtain ⟨e, rfl⟩ := hq
  exact ⟨d + e, by rw [monomial_mul, one_mul]⟩

theorem Mono.prod {ι : Type*} (s : Finset ι) (f : ι → CompleteRing) (h : ∀ i ∈ s, Mono (f i)) :
    Mono (∏ i ∈ s, f i) :=
  Finset.prod_induction f Mono (fun _ _ => Mono.mul) Mono.one h

theorem Mono.pow {p : CompleteRing} (h : Mono p) (n : ℕ) : Mono (p ^ n) := by
  induction n with
  | zero => simpa using Mono.one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Mono.complete {k : ℤ} (hk : 0 ≤ k) : Mono (SkewCofactorIndependence.complete k) := by
  rcases hk.lt_or_eq with h | rfl
  · refine ⟨Finsupp.single ⟨k.toNat, by omega⟩ 1, ?_⟩
    rw [SkewCofactorIndependence.complete, Base.complete, ite_eq_right h.ne', dite_eq_left h,
      integerLift]
    exact MvPolynomial.map_X _ _
  · rw [complete_zero]
    exact Mono.one

theorem Mono.prim {p : CompleteRing} (h : Mono p) : Prim p := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨monomial e 1, ?_, fun ℓ hℓ => ?_⟩
  · rw [integerLift, map_monomial, map_one]
  · haveI : Fact ℓ.Prime := ⟨hℓ⟩
    rw [map_monomial, map_one, Ne, monomial_eq_zero]
    exact one_ne_zero

theorem Mono.ne_zero {p : CompleteRing} (h : Mono p) : p ≠ 0 := h.prim.ne_zero

/-- Two different monomials differ by a primitive polynomial. -/
theorem Mono.prim_sub {p q : CompleteRing} (hp : Mono p) (hq : Mono q) (h : p ≠ q) :
    Prim (p - q) := by
  classical
  obtain ⟨d, rfl⟩ := hp
  obtain ⟨e, rfl⟩ := hq
  have hde : d ≠ e := fun c => h (by rw [c])
  refine ⟨monomial d 1 - monomial e 1, ?_, fun ℓ hℓ h0 => ?_⟩
  · rw [integerLift, map_sub, map_monomial, map_monomial, map_one]
  · haveI : Fact ℓ.Prime := ⟨hℓ⟩
    rw [map_sub, map_monomial, map_monomial, map_one, sub_eq_zero] at h0
    exact hde (monomial_left_injective one_ne_zero h0)

/-! ## Initial forms of fractions -/

/-- The initial form is a ratio of primitive polynomials. -/
def LU (q : K) : Prop :=
  ∃ a b : CompleteRing, Prim a ∧ Prim b ∧ fracInitial q = toFrac a / toFrac b

/-- The initial form is a ratio of monomials. -/
def LM (q : K) : Prop :=
  ∃ a b : CompleteRing, Mono a ∧ Mono b ∧ fracInitial q = toFrac a / toFrac b

theorem LM.lu {q : K} (h : LM q) : LU q := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  exact ⟨a, b, ha.prim, hb.prim, e⟩

theorem fracInitial_mul (q r : K) : fracInitial (q * r) = fracInitial q * fracInitial r := by
  obtain ⟨p, d, hdp, rfl⟩ := IsFractionRing.div_surjective CompleteRing q
  obtain ⟨a, s, hsa, rfl⟩ := IsFractionRing.div_surjective CompleteRing r
  have hd := nonZeroDivisors.ne_zero hdp
  have hs := nonZeroDivisors.ne_zero hsa
  change fracInitial (toFrac p / toFrac d * (toFrac a / toFrac s))
    = fracInitial (toFrac p / toFrac d) * fracInitial (toFrac a / toFrac s)
  by_cases hp : p = 0
  · have : fracInitial (0 : K) = 0 := by
      have h := fracInitial_div 0 1 one_ne_zero
      simpa [Base.initialForm_zero] using h
    simp [hp, this]
  by_cases ha : a = 0
  · have : fracInitial (0 : K) = 0 := by
      have h := fracInitial_div 0 1 one_ne_zero
      simpa [Base.initialForm_zero] using h
    simp [ha, this]
  have e : toFrac p / toFrac d * (toFrac a / toFrac s) = toFrac (p * a) / toFrac (d * s) := by
    rw [div_mul_div_comm, map_mul, map_mul]
  rw [e, fracInitial_div _ _ (mul_ne_zero hd hs), fracInitial_div _ _ hd, fracInitial_div _ _ hs,
    Base.initialForm_mul hp ha, Base.initialForm_mul hd hs, div_mul_div_comm, map_mul, map_mul]

theorem fracInitial_toFrac {p : CompleteRing} (h : Mono p) : fracInitial (toFrac p) = toFrac p := by
  have h1 : ∀ x : CompleteRing, Mono x → Base.initialForm sqWeight x = x := by
    rintro x ⟨e, rfl⟩
    exact Base.initialForm_eq_of_homogeneous
      (by rw [Ne, monomial_eq_zero]; exact one_ne_zero)
      (isWeightedHomogeneous_monomial sqWeight e 1 rfl)
  have h2 := fracInitial_div p 1 one_ne_zero
  rw [h1 p h, h1 1 Mono.one] at h2
  simpa using h2

theorem LM.toFrac {p : CompleteRing} (h : Mono p) : LM (SkewCoframeRigidity.RowCap.toFrac p) :=
  ⟨p, 1, h, Mono.one, by rw [fracInitial_toFrac h, map_one, div_one]⟩

theorem fracInitial_neg_one : fracInitial (-1 : K) = -1 := by
  have h1 : ∀ x : CompleteRing, x = 1 ∨ x = -1 → Base.initialForm sqWeight x = x := by
    intro x hx
    refine Base.initialForm_eq_of_homogeneous (d := 0) ?_ ?_
    · rcases hx with rfl | rfl <;> simp
    · rcases hx with rfl | rfl
      · exact isWeightedHomogeneous_one ℚ sqWeight
      · have := (isWeightedHomogeneous_C sqWeight (-1 : ℚ))
        rwa [map_neg, C_1] at this
  have h2 := fracInitial_div (-1) 1 one_ne_zero
  rw [h1 _ (Or.inr rfl), h1 _ (Or.inl rfl), map_neg, map_one, div_one] at h2
  exact h2

theorem fracInitial_neg (q : K) : fracInitial (-q) = -fracInitial q := by
  rw [← neg_one_mul, fracInitial_mul, fracInitial_neg_one, neg_one_mul]

theorem LU.neg {q : K} (h : LU q) : LU (-q) := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  exact ⟨-a, b, ha.neg, hb, by rw [fracInitial_neg, e, map_neg, neg_div]⟩

theorem LU.mul {q r : K} (h : LU q) (h' : LU r) : LU (q * r) := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  obtain ⟨c, d, hc, hd, f⟩ := h'
  exact ⟨a * c, b * d, ha.mul hc, hb.mul hd,
    by rw [fracInitial_mul, e, f, map_mul, map_mul, div_mul_div_comm]⟩

/-- Two terms of equal cost with different initial forms: the initial form of the difference is
the difference of the initial forms. -/
theorem fracInitial_sub_of_val_eq {q r : K} (hv : fracVal q = fracVal r)
    (hi : fracInitial q ≠ fracInitial r) :
    fracInitial (q - r) = fracInitial q - fracInitial r := by
  have hq : q ≠ 0 := by
    rintro rfl
    have : r = 0 := fracVal_eq_top_iff.mp (by rw [← hv, fracVal_zero])
    exact hi (by rw [this])
  have hr : r ≠ 0 := by
    rintro rfl
    exact hq (fracVal_eq_top_iff.mp (by rw [hv, fracVal_zero]))
  obtain ⟨p, d, hdp, rfl⟩ := IsFractionRing.div_surjective CompleteRing q
  obtain ⟨a, s, hsa, rfl⟩ := IsFractionRing.div_surjective CompleteRing r
  have hd := nonZeroDivisors.ne_zero hdp
  have hs := nonZeroDivisors.ne_zero hsa
  change _ = fracInitial (toFrac p / toFrac d) - fracInitial (toFrac a / toFrac s)
  change fracVal (toFrac p / toFrac d) = fracVal (toFrac a / toFrac s) at hv
  change fracInitial (toFrac p / toFrac d) ≠ fracInitial (toFrac a / toFrac s) at hi
  change fracInitial (toFrac p / toFrac d - toFrac a / toFrac s) = _
  obtain ⟨h₁, h₂⟩ := common_denom p d a s hd hs
  have hds := mul_ne_zero hd hs
  rw [h₁, h₂] at hv hi ⊢
  rw [← sub_div, ← map_sub]
  rw [fracVal_div _ _ hds, fracVal_div _ _ hds] at hv
  rw [fracInitial_div (p * s) _ hds, fracInitial_div (a * d) _ hds] at hi ⊢
  rw [fracInitial_div (p * s - a * d) _ hds, ← sub_div, ← map_sub]
  congr 2
  have hP : p * s ≠ 0 := by
    intro h0
    apply hq
    rw [h₁, h0, map_zero, zero_div]
  have hA : a * d ≠ 0 := by
    intro h0
    apply hr
    rw [h₂, h0, map_zero, zero_div]
  have hw : Base.leastWeight sqWeight (p * s) = Base.leastWeight sqWeight (a * d) := by
    have h := WithTop.add_right_cancel (WithTop.coe_ne_top) hv
    rw [Base.monomialValuation_eq_coe hP, Base.monomialValuation_eq_coe hA] at h
    exact_mod_cast h
  have hne : Base.initialForm sqWeight (p * s) - Base.initialForm sqWeight (a * d) ≠ 0 := by
    intro h0
    exact hi (by rw [sub_eq_zero.mp h0])
  have hcomp : weightedHomogeneousComponent sqWeight (Base.leastWeight sqWeight (p * s))
      (p * s - a * d)
        = Base.initialForm sqWeight (p * s) - Base.initialForm sqWeight (a * d) := by
    rw [map_sub]
    unfold Base.initialForm
    rw [hw]
  have hlow : ∀ m ∈ (p * s - a * d).support,
      Base.leastWeight sqWeight (p * s) ≤ Finsupp.weight sqWeight m := by
    intro m hm
    classical
    rcases Finset.mem_union.mp (support_sub _ _ _ hm) with h | h
    · exact Base.leastWeight_lowerBound sqWeight (p * s) m (mem_support_iff.mp h)
    · exact hw ▸ Base.leastWeight_lowerBound sqWeight (a * d) m (mem_support_iff.mp h)
  rw [← hcomp] at hne ⊢
  unfold Base.initialForm
  rw [Base.leastWeight_eq_of_component (fun m hm => hlow m (mem_support_iff.mpr hm)) hne]

/-- A summand of strictly lowest cost gives the initial form of a finite sum. -/
theorem fracInitial_sum_of_lowest {ι : Type*} (s : Finset ι) (f : ι → K) (i₀ : ι) (hi₀ : i₀ ∈ s)
    (hne : f i₀ ≠ 0) (h : ∀ i ∈ s, i ≠ i₀ → fracVal (f i₀) < fracVal (f i)) :
    fracInitial (∑ i ∈ s, f i) = fracInitial (f i₀) := by
  classical
  rw [← Finset.add_sum_erase s f hi₀]
  refine (frac_leading_add_of_lt ?_).2
  refine lt_fracVal_sum _ _ _ ?_ fun i hi => h i (Finset.mem_of_mem_erase hi)
    (Finset.ne_of_mem_erase hi)
  exact lt_of_le_of_ne le_top fun c => hne (fracVal_eq_top_iff.mp c)

/-- Terms with monomial initial forms and different initial forms have a primitive difference. -/
theorem LM.lu_sub_of_val_eq {q r : K} (hq : LM q) (hr : LM r) (hv : fracVal q = fracVal r)
    (hi : fracInitial q ≠ fracInitial r) : LU (q - r) := by
  obtain ⟨a, b, ha, hb, e⟩ := hq
  obtain ⟨c, d, hc, hd, f⟩ := hr
  have hbn : SkewCoframeRigidity.RowCap.toFrac b ≠ 0 := toFrac_ne_zero.mpr hb.ne_zero
  have hdn : SkewCoframeRigidity.RowCap.toFrac d ≠ 0 := toFrac_ne_zero.mpr hd.ne_zero
  have hne : a * d ≠ c * b := by
    intro h
    apply hi
    rw [e, f, div_eq_div_iff hbn hdn, ← map_mul, ← map_mul, h]
  refine ⟨a * d - c * b, b * d, (ha.mul hd).prim_sub (hc.mul hb) hne, (hb.mul hd).prim, ?_⟩
  rw [fracInitial_sub_of_val_eq hv hi, e, f, div_sub_div _ _ hbn hdn, map_sub, map_mul, map_mul,
    map_mul, mul_comm (SkewCoframeRigidity.RowCap.toFrac b) (SkewCoframeRigidity.RowCap.toFrac c)]

/-- The difference of two terms with monomial initial forms, when their initial forms differ
whenever their costs agree. -/
theorem LM.lu_sub {q r : K} (hq : LM q) (hr : LM r)
    (h : fracVal q = fracVal r → fracInitial q ≠ fracInitial r) : LU (q - r) := by
  rcases lt_trichotomy (fracVal q) (fracVal r) with hlt | heq | hgt
  · have h' : fracVal q < fracVal (-r) := by rwa [fracVal_neg]
    obtain ⟨a, b, ha, hb, e⟩ := hq
    exact ⟨a, b, ha.prim, hb.prim, by rw [sub_eq_add_neg, (frac_leading_add_of_lt h').2, e]⟩
  · exact hq.lu_sub_of_val_eq hr heq (h heq)
  · have h' : fracVal (-r) < fracVal q := by rwa [fracVal_neg]
    have e1 : q - r = -r + q := by ring
    rw [e1]
    obtain ⟨a, b, ha, hb, e⟩ := hr
    exact ⟨-a, b, ha.prim.neg, hb.prim,
      by rw [(frac_leading_add_of_lt h').2, fracInitial_neg, e, map_neg, neg_div]⟩

/-! ## Row caps -/

theorem lm_ratio {n : ℕ} (J : Flags n) {s : ℤ} (hs : 0 < s) : LM (J.ratio s) := by
  have h0 := J.x_zero_pos
  exact ⟨_, _, Mono.complete (k := J.x 0 + s) (by omega), Mono.complete (k := J.x 0) h0.le,
    J.fracInitial_ratio hs⟩

theorem lm_component (E : Component) {s : ℤ} (hs : 0 < s) : LM (E.ratio s) := by
  cases E with
  | unit => exact LM.toFrac (Mono.complete hs.le)
  | block J => exact lm_ratio J hs

theorem initialForm_mono {x : CompleteRing} (h : Mono x) : Base.initialForm sqWeight x = x := by
  obtain ⟨e, rfl⟩ := h
  exact Base.initialForm_eq_of_homogeneous
    (by rw [Ne, monomial_eq_zero]; exact one_ne_zero)
    (isWeightedHomogeneous_monomial sqWeight e 1 rfl)

theorem lm_factor {m : ℕ} (L : Flags m) {s : ℤ} (hs : 0 < s) :
    ∃ x y : CompleteRing, Mono x ∧ Mono y ∧ L.factor s = toFrac x / toFrac y := by
  have hxc : 0 ≤ L.x 0 + s := by
    have := L.x_zero_pos
    omega
  have hl (i : Fin m) : L.y i.castSucc ≤ L.x i.succ :=
    (L.y_strictMono (show i.castSucc < i.succ from Nat.lt_succ_self i.val)).le.trans
      (L.diag_pos i.succ).le
  refine ⟨SkewCofactorIndependence.complete (L.x 0 + s) *
      (∏ i : Fin m, SkewCofactorIndependence.complete (L.x i.castSucc - L.y i.succ) *
        SkewCofactorIndependence.complete (L.x i.succ - L.y i.castSucc)),
    (∏ i, SkewCofactorIndependence.complete (L.x i - L.y i)) ^ 2, ?_, ?_, ?_⟩
  · refine (Mono.complete hxc).mul (Mono.prod _ _ fun i _ => ?_)
    exact (Mono.complete (sub_nonneg.mpr (L.adjacent i))).mul
      (Mono.complete (sub_nonneg.mpr (hl i)))
  · exact Mono.pow (Mono.prod _ _ fun i _ => Mono.complete (sub_nonneg.mpr (L.diag_pos i).le)) _
  · rw [map_pow]
    rfl

/-- A nonterminal prefix residual has a monomial initial form. -/
theorem lm_residual {n : ℕ} (J : Flags n) {s : ℤ} (hs : 0 < s) {k : ℕ} (hk : k < n) :
    LM (J.ratio s - (J.prefix k hk.le).ratio s) := by
  have e := (J.prefix_residual hs hk).2
  have h1 : 0 ≤ J.x ⟨k, by omega⟩ - J.y ⟨k + 1, by omega⟩ :=
    sub_nonneg.mpr (J.adjacent ⟨k, hk⟩)
  have h2 : 0 ≤ J.x ⟨k + 1, by omega⟩ - J.y ⟨k, by omega⟩ :=
    sub_nonneg.mpr ((J.y_strictMono (show (⟨k, by omega⟩ : Fin (n + 1)) < ⟨k + 1, by omega⟩ from
      Nat.lt_succ_self k)).le.trans (J.diag_pos _).le)
  have h3 : 0 ≤ J.x ⟨k + 1, by omega⟩ - J.y ⟨k + 1, by omega⟩ :=
    sub_nonneg.mpr (J.diag_pos _).le
  obtain ⟨x, y, hx, hy, f⟩ := lm_factor (J.prefix k hk.le) hs
  refine ⟨x * (SkewCofactorIndependence.complete (J.x ⟨k, by omega⟩ - J.y ⟨k + 1, by omega⟩) *
      SkewCofactorIndependence.complete (J.x ⟨k + 1, by omega⟩ - J.y ⟨k, by omega⟩)),
    y * SkewCofactorIndependence.complete (J.x ⟨k + 1, by omega⟩ - J.y ⟨k + 1, by omega⟩),
    hx.mul ((Mono.complete h1).mul (Mono.complete h2)), hy.mul (Mono.complete h3), ?_⟩
  rw [e, Flags.prefixFactor, f, ← map_mul toFrac
    (SkewCofactorIndependence.complete (J.x ⟨k, by omega⟩ - J.y ⟨k + 1, by omega⟩)),
    div_mul_div_comm, ← map_mul toFrac x, ← map_mul toFrac y]

private theorem prefix_zero_eq {n m : ℕ} (J : Flags n) (L : Flags m) (hx : J.x 0 = L.x 0) :
    J.prefix 0 (Nat.zero_le _) = L.prefix 0 (Nat.zero_le _) := by
  apply Flags.ext_xy
  · intro i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact hx
  · intro i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact J.y_zero.trans L.y_zero.symm

/-- Two distinct normalized blocks with the same first row: the difference of their row caps has
a primitive initial form. -/
theorem lu_block_sub {n m : ℕ} (J : Flags n) (L : Flags m) (hx : J.x 0 = L.x 0)
    (hne : ¬ J.SameFlags L) {s : ℤ} (hs : 0 < s) : LU (J.ratio s - L.ratio s) := by
  classical
  let P : ℕ → Prop := fun k => ∃ hn : k ≤ n, ∃ hm : k ≤ m, J.prefix k hn = L.prefix k hm
  have P0 : P 0 := ⟨Nat.zero_le _, Nat.zero_le _, prefix_zero_eq J L hx⟩
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.findGreatest P n := ⟨_, rfl⟩
  have hPk : P k := hk ▸ Nat.findGreatest_spec (P := P) (Nat.zero_le n) P0
  have hkn : k ≤ n := hk ▸ Nat.findGreatest_le n
  obtain ⟨hkn', hkm, hpe⟩ := hPk
  by_cases hkn_eq : k = n
  · have hnm : n < m := by
      rcases Nat.lt_or_ge n m with h | h
      · exact h
      · exfalso
        have hmn : m = n := by omega
        subst hmn
        apply hne
        have : J = L := by
          have := hpe
          subst hkn_eq
          simpa only [Flags.prefix_self] using this
        subst this
        exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    have hp : J.prefix n le_rfl = L.prefix n hnm.le := by
      subst hkn_eq
      exact hpe
    have hJ : J = L.prefix n hnm.le := by rwa [Flags.prefix_self] at hp
    have h : J.ratio s - L.ratio s = -(L.ratio s - (L.prefix n hnm.le).ratio s) := by
      rw [← hJ]; ring
    rw [h]
    exact (lm_residual L hs hnm).lu.neg
  by_cases hkm_eq : k = m
  · have hmn : m < n := by omega
    have hp : L.prefix m le_rfl = J.prefix m hmn.le := by
      subst hkm_eq
      exact hpe.symm
    have hL : L = J.prefix m hmn.le := by rwa [Flags.prefix_self] at hp
    have h : J.ratio s - L.ratio s = J.ratio s - (J.prefix m hmn.le).ratio s := by
      rw [← hL]
    rw [h]
    exact (lm_residual J hs hmn).lu
  have hkn2 : k < n := lt_of_le_of_ne hkn hkn_eq
  have hkm2 : k < m := lt_of_le_of_ne hkm hkm_eq
  have hnP : ¬ P (k + 1) :=
    Nat.findGreatest_is_greatest (P := P) (hk ▸ Nat.lt_succ_self k) (Nat.succ_le_of_lt hkn2)
  have h : J.ratio s - L.ratio s
      = (J.ratio s - (J.prefix k hkn').ratio s) - (L.ratio s - (L.prefix k hkm).ratio s) := by
    rw [show (J.prefix k hkn').ratio s = (L.prefix k hkm).ratio s from by rw [hpe]]
    ring
  rw [h]
  refine (lm_residual J hs hkn2).lu_sub (lm_residual L hs hkm2) fun _ hinit => ?_
  exact hnP ⟨hkn2, hkm2, J.prefix_succ_of_initial_eq L hs hkn2 hkm2 hpe hinit⟩

/-- **Distinct strict components**: the difference of their row caps has a primitive initial
form. -/
theorem lu_component_sub (E E' : Component) (hne : ¬ E.Same E') {s : ℤ} (hs : 0 < s) :
    LU (E.ratio s - E'.ratio s) := by
  have diff : E.firstRow ≠ E'.firstRow → LU (E.ratio s - E'.ratio s) := by
    intro h
    refine (lm_component E hs).lu_sub (lm_component E' hs) fun hv => ?_
    exfalso
    rw [E.valuation_ratio hs, E'.valuation_ratio hs, WithTop.coe_eq_coe] at hv
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    apply h
    have : (E.firstRow : ℝ) = E'.firstRow :=
      mul_left_cancel₀ (show (2 * (s : ℝ)) ≠ 0 by positivity) (by linarith)
    exact_mod_cast this
  by_cases h : E.firstRow = E'.firstRow
  swap
  · exact diff h
  cases E with
  | unit =>
    cases E' with
    | unit => exact absurd trivial hne
    | block L =>
      have := L.x_zero_pos
      simp only [Component.firstRow] at h
      omega
  | block J =>
    cases E' with
    | unit =>
      have := J.x_zero_pos
      simp only [Component.firstRow] at h
      omega
    | block L => exact lu_block_sub J L h hne hs

/-! ## Coefficients of a solution -/

theorem board_lm_initial {n : ℕ} {x y : Fin n → ℤ} (hx : StrictMono x) (hy : StrictMono y)
    (hxy : ∀ i, y i ≤ x i) : Mono (Base.initialForm sqWeight (board x y).det) := by
  rw [board_initial hx hy hxy]
  exact Mono.prod _ _ fun i _ => Mono.complete (sub_nonneg.mpr (hxy i))

/-- Every coefficient of a solution of the coframe equations has a primitive initial form. -/
theorem lu_solves {p : ℕ} (A : Arr p) {g : ℕ → K} (h : A.Solves g) (i : Fin p) : LU (g i) := by
  rw [h.eq_div i]
  obtain ⟨s, hs⟩ := Arr.det_updateCol_eq A i
  rw [hs, Blk.det_sys]
  have hN := board_lm_initial (x := fun l : Fin p => A.x l)
    (y := fun l : Fin p => yRepl A.y i l) A.x_mono (fun _ l h => A.yRepl_lt i h l.isLt)
    (fun l => A.yRepl_le i l.isLt)
  have hD := board_lm_initial (x := fun l : Fin p => A.x l) (y := fun l : Fin p => A.y l)
    A.x_mono A.y_mono (fun l => A.feas l l.isLt)
  have key : LU (toFrac (board (fun l : Fin p => A.x l) (fun l : Fin p => yRepl A.y i l)).det
      / toFrac A.poly.det) := by
    refine ⟨_, _, hN.prim, hD.prim, ?_⟩
    rw [fracInitial_div _ _ (Blk.poly_det_ne_zero A.toBlk)]
    rfl
  rcases Int.units_eq_one_or s with h1 | h1
  · rw [h1]
    simp only [Units.val_one, Int.cast_one, one_mul, neg_div]
    exact key.neg
  · rw [h1]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg]
    exact key

/-- **The first differing coefficient at a fork** has a primitive initial form: the last column of
the common prefix gives the unique term of lowest cost. -/
theorem lu_fork {p p' : ℕ} {A : Arr p} {B : Arr p'} {v : ℕ} {b : ℤ} {E E' : Component}
    {g g' : ℕ → K} (F : Fork A B v b E E') (hA : A.toBlk.Solves g)
    (hB : B.toBlk.Solves g') (hAs : A.Solves g) : LU (g v - g' v) := by
  classical
  obtain ⟨vp, vq⟩ := F.v_le
  obtain ⟨cA, cB⟩ := F.cut_v
  have hvp : v < p := by have := F.size_le; omega
  obtain ⟨Kc, hsep⟩ := Component.shifted_cap_separation E E' F.ne
  set α : ℝ := ((min E.firstRow E'.firstRow : ℤ) : ℝ) with hαdef
  have hα : 0 ≤ α := by
    rw [hαdef]
    exact_mod_cast le_min E.firstRow_nonneg E'.firstRow_nonneg
  let s : ℕ → ℤ := fun i => b - ypred A.y i
  have hs_pos : ∀ i, i ≤ v → 0 < s i := by
    intro i hi
    have hy := F.toForkBase.y_first.1
    simp only [s, ypred]
    split_ifs with h
    · have := A.y_pos v (by omega)
      omega
    · have := A.y_lt (i - 1) v (by omega) (by omega)
      omega
  let f : ℕ → K := fun i => Blk.gpred g i * (E.ratio (s i) - E'.ratio (s i))
  have hdiff : g v - g' v = -∑ i ∈ Finset.range (v + 1), f i := by
    rw [F.coeff_sub hA hB]
  let ν : ℕ → ℝ := fun i => ∑ k ∈ Finset.range i,
    ((((A.x k : ℤ) : ℝ) - (ypred A.y k : ℤ)) ^ 2 - (((A.x k : ℤ) : ℝ) - (A.y k : ℤ)) ^ 2)
  have hvals : ∀ i, i ≤ v → fracVal (Blk.gpred g i) = ((ν i : ℝ) : WithTop ℝ) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have h1 : Blk.gpred g 0 = hh 0 := by simp [Blk.gpred]
      rw [h1]
      have := fracVal_complete (le_refl (0 : ℤ))
      simpa [hh, ν] using this
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h1 : Blk.gpred g (j + 1) = g j := by simp [Blk.gpred]
      rw [h1]
      have hAt : (A.take v vp).toBlk.Solves g := hA.take vp cA
      exact Arr.Solves.fracVal_coeff (A := A.take v vp) hAt ⟨j, by omega⟩
  let w : ℕ → ℝ := fun i => ν i + (((s i : ℤ) : ℝ) ^ 2 + 2 * α * ((s i : ℤ) : ℝ) + Kc)
  have hfv : ∀ i, i ≤ v → fracVal (f i) = ((w i : ℝ) : WithTop ℝ) := by
    intro i hi
    simp only [f]
    rw [fracVal_mul, hvals i hi, hsep (s i) (hs_pos i hi), ← WithTop.coe_add]
  have hstep : ∀ i, i < v → w (i + 1) < w i := by
    intro i hi
    have hZ : ypred A.y i < A.y i := by
      unfold ypred
      split_ifs with h
      · exact A.y_pos i (by omega)
      · exact A.y_lt (i - 1) i (by omega) (by omega)
    have hx := F.rows_lt i hi
    have hZ' : (ypred A.y i : ℝ) < (A.y i : ℝ) := by exact_mod_cast hZ
    have hx' : (A.x i : ℝ) < (b : ℝ) := by exact_mod_cast hx
    have hpr : ypred A.y (i + 1) = A.y i := by simp [ypred]
    have e : w (i + 1) - w i =
        2 * ((A.y i : ℝ) - (ypred A.y i : ℝ)) * ((A.x i : ℝ) - (b : ℝ) - α) := by
      simp only [w, ν, s, Finset.sum_range_succ, hpr]
      push_cast
      ring
    have : 2 * ((A.y i : ℝ) - (ypred A.y i : ℝ)) * ((A.x i : ℝ) - (b : ℝ) - α) < 0 := by
      apply mul_neg_of_pos_of_neg
      · linarith
      · linarith
    linarith
  have hchain := chain_lt w v hstep
  have hne : f v ≠ 0 := by
    intro h0
    have := hfv v le_rfl
    rw [h0, fracVal_zero] at this
    exact WithTop.top_ne_coe this
  have hG : LU (Blk.gpred g v) := by
    rcases Nat.eq_zero_or_pos v with h0 | hpos
    · have h1 : Blk.gpred g v = SkewCoframeRigidity.RowCap.toFrac 1 := by
        simp [Blk.gpred, h0]
      rw [h1]
      exact (LM.toFrac Mono.one).lu
    · have h1 : Blk.gpred g v = g (v - 1) := by
        rw [Blk.gpred, ite_eq_right hpos.ne']
      rw [h1]
      exact lu_solves A hAs ⟨v - 1, by omega⟩
  have hfLU : LU (f v) := hG.mul (lu_component_sub E E' F.ne (hs_pos v le_rfl))
  have hlead : fracInitial (∑ i ∈ Finset.range (v + 1), f i) = fracInitial (f v) := by
    refine fracInitial_sum_of_lowest (Finset.range (v + 1)) f v (by simp) hne ?_
    intro i hi hne'
    have hi' : i < v := by
      have := Finset.mem_range.mp hi
      omega
    rw [hfv v le_rfl, hfv i hi'.le, WithTop.coe_lt_coe]
    exact hchain i hi'
  rw [hdiff]
  refine LU.neg ?_
  obtain ⟨a, c, ha, hc, e⟩ := hfLU
  exact ⟨a, c, ha, hc, hlead.trans e⟩

/-! ## From the initial form to the Gauss valuation -/

theorem divide_of_map_eq_zero {ℓ : ℕ} (m : Base.CompleteRing)
    (hm : MvPolynomial.map (Int.castRingHom (ZMod ℓ)) m = 0) : ∃ m', m = C (ℓ : ℤ) * m' := by
  refine (C_dvd_iff_dvd_coeff (ℓ : ℤ) m).mpr fun i => ?_
  have := DFunLike.congr_fun (congrArg (fun p : MvPolynomial ℕ+ (ZMod ℓ) => p.coeff) hm) i
  simp only [coeff_map] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using this)

theorem exists_lift_initialForm (m : Base.CompleteRing) : ∃ m0 : Base.CompleteRing,
    integerLift m0 = Base.initialForm sqWeight (integerLift m) := by
  have : Base.initialForm sqWeight (integerLift m) ∈ Set.range
      (MvPolynomial.map (σ := ℕ+) (Int.castRingHom ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_coeffs_iff.mp hc
    classical
    unfold Base.initialForm
    rw [coeff_weightedHomogeneousComponent]
    split_ifs
    · rw [integerLift, coeff_map]
      exact ⟨_, rfl⟩
    · exact ⟨0, map_zero _⟩
  obtain ⟨m0, hm0⟩ := this
  exact ⟨m0, hm0⟩

/-- A fraction with primitive initial form over a denominator with monomial initial form has a
primitive numerator. -/
theorem prim_of_lu {q : K} (hq : LU q) {n d : Base.CompleteRing} (hd : integerLift d ≠ 0)
    (hdm : Mono (Base.initialForm sqWeight (integerLift d)))
    (e : q * toFrac (integerLift d) = toFrac (integerLift n)) :
    Prim (integerLift n) ∧ Prim (integerLift d) := by
  have scale : ∀ (r : ℚ), r ≠ 0 → ∀ p : CompleteRing,
      Base.initialForm sqWeight (C r * p) = C r * Base.initialForm sqWeight p := by
    intro r hr p
    by_cases hp : p = 0
    · simp [hp, Base.initialForm_zero]
    have hC : (C r : CompleteRing) ≠ 0 := by rwa [Ne, C_eq_zero]
    rw [Base.initialForm_mul hC hp, Base.initialForm_eq_of_homogeneous hC
      (isWeightedHomogeneous_C sqWeight r)]
  refine ⟨⟨n, rfl, fun ℓ hℓ h0 => ?_⟩, ⟨d, rfl, fun ℓ hℓ h0 => ?_⟩⟩
  swap
  all_goals haveI : Fact ℓ.Prime := ⟨hℓ⟩
  all_goals have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  · -- the denominator
    obtain ⟨d', rfl⟩ := divide_of_map_eq_zero d h0
    have e1 : integerLift (C (ℓ : ℤ) * d') = C (ℓ : ℚ) * integerLift d' := by
      rw [map_mul, integerLift, map_C]
      rfl
    rw [e1, scale _ hℓ0] at hdm
    obtain ⟨m0, hm0⟩ := exists_lift_initialForm d'
    obtain ⟨t, ht⟩ := hdm
    have : C (ℓ : ℤ) * m0 = monomial t 1 := by
      apply integerLift_injective
      rw [map_mul, hm0]
      have h2 : integerLift (monomial t 1) = monomial t 1 := by
        rw [integerLift, map_monomial, map_one]
      rw [h2, ← ht, integerLift, map_C]
      rfl
    have := congrArg (MvPolynomial.map (Int.castRingHom (ZMod ℓ))) this
    rw [map_mul, map_C, map_monomial, map_one] at this
    simp only [eq_intCast, Int.cast_natCast, ZMod.natCast_self, C_0, zero_mul] at this
    exact one_ne_zero (monomial_eq_zero.mp this.symm)
  · -- the numerator
    obtain ⟨n', rfl⟩ := divide_of_map_eq_zero n h0
    obtain ⟨a, b, ha, hb, f⟩ := hq
    have e1 : integerLift (C (ℓ : ℤ) * n') = C (ℓ : ℚ) * integerLift n' := by
      rw [map_mul, integerLift, map_C]
      rfl
    have hbn : toFrac b ≠ 0 := toFrac_ne_zero.mpr hb.ne_zero
    have hdn : toFrac (integerLift d) ≠ 0 := toFrac_ne_zero.mpr hd
    have h1 := congrArg fracInitial e
    have h2 : ∀ x : CompleteRing, fracInitial (toFrac x)
        = toFrac (Base.initialForm sqWeight x) := by
      intro x
      have h := fracInitial_div x 1 one_ne_zero
      rw [Base.initialForm_eq_of_homogeneous one_ne_zero
        (isWeightedHomogeneous_one ℚ sqWeight)] at h
      simpa using h
    rw [fracInitial_mul, h2, h2, f, e1, scale _ hℓ0, div_mul_eq_mul_div, div_eq_iff hbn,
      ← map_mul, ← map_mul] at h1
    have h3 := toFrac_injective h1
    obtain ⟨m0, hm0⟩ := exists_lift_initialForm n'
    obtain ⟨a0, rfl, ha0⟩ := ha
    obtain ⟨b0, rfl, -⟩ := hb
    obtain ⟨t, ht⟩ := hdm
    have h4 : a0 * monomial t 1 = C (ℓ : ℤ) * m0 * b0 := by
      apply integerLift_injective
      have h5 : integerLift (monomial t 1) = monomial t 1 := by
        rw [integerLift, map_monomial, map_one]
      have h6 : integerLift (C (ℓ : ℤ)) = C (ℓ : ℚ) := by
        rw [integerLift, map_C]
        rfl
      rw [map_mul, map_mul, map_mul, h5, h6, hm0, ← ht]
      exact h3
    have := congrArg (MvPolynomial.map (Int.castRingHom (ZMod ℓ))) h4
    rw [map_mul, map_mul, map_mul, map_C, map_monomial, map_one] at this
    simp only [eq_intCast, Int.cast_natCast, ZMod.natCast_self, C_0, zero_mul] at this
    rcases mul_eq_zero.mp this with h7 | h7
    · exact ha0 ℓ hℓ h7
    · exact one_ne_zero (monomial_eq_zero.mp h7)

end SkewExistenceAyb.Coefficient
