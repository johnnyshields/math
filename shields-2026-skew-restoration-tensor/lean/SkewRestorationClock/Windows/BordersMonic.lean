/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersMonic.lean (border matching and window readout)
import SkewRestorationClock.Windows.BordersRoots

/-!
# Matching the monic borders of two products

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): "Compare the products at their greatest such letter, cancel all matching monic
linear factors, and repeat at smaller tops.  Thus the multiset of reduced border monics is
determined."

A border is a triple `(k, c, z)` of a letter `k`, a nonzero coefficient `c` and a rest `z`, both in
the letters below `k`; its form is `c h_k + z` and its reduced monic is `h_k + z / c`.  Two borders
have the same reduced monic modulo `f` when `z c' - z' c ∈ (f)`.

`stage_match`: at one letter `K`, a congruence `P u ≡ ε P' v (mod f)` between products of forms in
`h_K` with constants `u, v` prime to `f` matches the reduced monics of the two families and gives
the congruence `(∏ c) u ≡ ε (∏ c') v` of the leading coefficients.  `monic_matching` repeats this
from the greatest letter down.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open MvPolynomial

section Free

theorem free_mul {K : ℕ+} {x y : Lam} (hx : K ∉ x.vars) (hy : K ∉ y.vars) :
    K ∉ (x * y).vars := fun h => by
  classical
  rcases Finset.mem_union.1 (vars_mul x y h) with h | h
  · exact hx h
  · exact hy h

theorem free_add {K : ℕ+} {x y : Lam} (hx : K ∉ x.vars) (hy : K ∉ y.vars) :
    K ∉ (x + y).vars := fun h => by
  classical
  rcases Finset.mem_union.1 (vars_add_subset x y h) with h | h
  · exact hx h
  · exact hy h

theorem free_sub {K : ℕ+} {x y : Lam} (hx : K ∉ x.vars) (hy : K ∉ y.vars) :
    K ∉ (x - y).vars := fun h => by
  classical
  rcases Finset.mem_union.1 ((vars_sub_subset (p := x) (q := y)) h) with h | h
  · exact hx h
  · exact hy h

theorem free_unit (K : ℕ+) (ε : ℤˣ) : K ∉ (((ε : ℤ) : Lam)).vars := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

theorem free_multiset_prod {K : ℕ+} (s : Multiset Lam) (h : ∀ x ∈ s, K ∉ x.vars) :
    K ∉ s.prod.vars := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact free_mul (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

end Free

section Stage

variable {f : Lam}

/-- **One letter of the comparison.** -/
theorem stage_match (hf : Prime f) (K : ℕ+) (hfK : K ∉ f.vars)
    (S S' : Multiset (Lam × Lam))
    (hS : ∀ t ∈ S, K ∉ t.1.vars ∧ K ∉ t.2.vars ∧ t.1 ∉ Ideal.span {f})
    (hS' : ∀ t ∈ S', K ∉ t.1.vars ∧ K ∉ t.2.vars ∧ t.1 ∉ Ideal.span {f})
    {u v : Lam} (hu : K ∉ u.vars) (hv : K ∉ v.vars) (hu0 : u ∉ Ideal.span {f})
    (hv0 : v ∉ Ideal.span {f}) (ε : ℤˣ)
    (h : (S.map fun t => t.1 * MvPolynomial.X K + t.2).prod * u -
      ((ε : ℤ) : Lam) * (S'.map fun t => t.1 * MvPolynomial.X K + t.2).prod * v ∈
        Ideal.span {f}) :
    Multiset.Rel (fun a b => a.2 * b.1 - b.2 * a.1 ∈ Ideal.span {f}) S S' ∧
      (S.map Prod.fst).prod * u - ((ε : ℤ) : Lam) * (S'.map Prod.fst).prod * v ∈
        Ideal.span {f} := by
  classical
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  obtain ⟨E, _, π, Φ, hΦX, hΦfree, hΦf, hker⟩ := exists_reduction K hf hfK
  have hne : ∀ x, K ∉ x.vars → x ∉ Ideal.span {f} → π x ≠ 0 :=
    fun x hx hn h0 => hn (hker x hx h0)
  -- the image of a family of linear forms
  have himg : ∀ (T : Multiset (Lam × Lam)),
      (∀ t ∈ T, K ∉ t.1.vars ∧ K ∉ t.2.vars ∧ t.1 ∉ Ideal.span {f}) →
      Φ (T.map fun t => t.1 * MvPolynomial.X K + t.2).prod =
        Polynomial.C (π (T.map Prod.fst).prod) *
          ((T.map fun t => -(π t.2 / π t.1)).map fun r => Polynomial.X - Polynomial.C r).prod := by
    intro T hT
    have h1 : Φ (T.map fun t => t.1 * MvPolynomial.X K + t.2).prod =
        (T.map fun t => Polynomial.C (π t.1) *
          (Polynomial.X - Polynomial.C (-(π t.2 / π t.1)))).prod := by
      rw [map_multiset_prod, Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun t ht => ?_)
      obtain ⟨a1, a2, a3⟩ := hT t ht
      have hc := hne _ a1 a3
      simp only [Function.comp_apply, map_add, map_mul, hΦX, hΦfree _ a1, hΦfree _ a2]
      have hcz : π t.1 * (-(π t.2 / π t.1)) = -π t.2 := by field_simp
      rw [mul_sub, ← Polynomial.C_mul, hcz, Polynomial.C_neg]
      ring
    rw [h1, Multiset.prod_map_mul]
    congr 1
    · rw [map_multiset_prod π, map_multiset_prod (Polynomial.C : E →+* Polynomial E),
        Multiset.map_map, Multiset.map_map]
      rfl
    · rw [Multiset.map_map]
      rfl
  have hPc : ∀ T : Multiset (Lam × Lam),
      (∀ t ∈ T, K ∉ t.1.vars ∧ K ∉ t.2.vars ∧ t.1 ∉ Ideal.span {f}) →
      K ∉ (T.map Prod.fst).prod.vars ∧ (T.map Prod.fst).prod ∉ Ideal.span {f} := by
    intro T hT
    refine ⟨free_multiset_prod _ ?_, ?_⟩
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
      exact (hT t ht).1
    · rw [hprime.multiset_prod_mem_iff_exists_mem]
      rintro ⟨x, hx, hxm⟩
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
      exact (hT t ht).2.2 hxm
  obtain ⟨hPf, hP0⟩ := hPc S hS
  obtain ⟨hPf', hP0'⟩ := hPc S' hS'
  have hΦh := hΦf _ h
  have hεE : ((ε : ℤ) : E) ≠ 0 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hπu := hne u hu hu0
  have hπv := hne v hv hv0
  have hπP := hne _ hPf hP0
  have hπP' := hne _ hPf' hP0'
  simp only [map_sub, map_mul, map_intCast, himg S hS, himg S' hS', hΦfree u hu, hΦfree v hv] at hΦh
  have key : Polynomial.C (π (S.map Prod.fst).prod * π u) *
        ((S.map fun t => -(π t.2 / π t.1)).map fun r => Polynomial.X - Polynomial.C r).prod =
      Polynomial.C (((ε : ℤ) : E) * π (S'.map Prod.fst).prod * π v) *
        ((S'.map fun t => -(π t.2 / π t.1)).map fun r => Polynomial.X - Polynomial.C r).prod := by
    have h2 : ((ε : ℤ) : Polynomial E) = Polynomial.C ((ε : ℤ) : E) :=
      (map_intCast (Polynomial.C : E →+* Polynomial E) _).symm
    rw [sub_eq_zero, h2] at hΦh
    simp only [Polynomial.C_mul]
    linear_combination hΦh
  obtain ⟨hlead, hroots⟩ := root_matching _ _ (mul_ne_zero hπP hπu) key
  refine ⟨?_, ?_⟩
  · have hr := Multiset.rel_eq.2 hroots
    rw [Multiset.rel_map] at hr
    refine hr.mono fun a ha b hb hab => ?_
    obtain ⟨a1, a2, a3⟩ := hS a ha
    obtain ⟨b1, b2, b3⟩ := hS' b hb
    have hca := hne _ a1 a3
    have hcb := hne _ b1 b3
    refine hker _ (free_sub (free_mul a2 b1) (free_mul b2 a1)) ?_
    simp only [map_sub, map_mul]
    field_simp at hab
    linear_combination (-1 : E) * hab
  · refine hker _ (free_sub (free_mul hPf hu)
      (free_mul (free_mul (free_unit K ε) hPf') hv)) ?_
    simp only [map_sub, map_mul, map_intCast]
    linear_combination hlead

end Stage

section Match

variable {f : Lam}

/-- A border: a letter `k`, a coefficient `c` and a rest `z`; its form is `c h_k + z`. -/
abbrev Border : Type := ℕ+ × Lam × Lam

/-- The form `c h_k + z` of a border. -/
noncomputable def Border.form (t : Border) : Lam := t.2.1 * MvPolynomial.X t.1 + t.2.2

/-- The coefficient and the rest lie in the letters below `k`, the prime in the letters below `k`,
and the coefficient is prime to `f`. -/
structure Border.Valid (f : Lam) (t : Border) : Prop where
  c_lt : ∀ u ∈ t.2.1.vars, u < t.1
  z_lt : ∀ u ∈ t.2.2.vars, u < t.1
  f_lt : ∀ u ∈ f.vars, u < t.1
  c_ne : t.2.1 ∉ Ideal.span {f}

/-- Two borders have the same letter and the same reduced monic modulo `f`. -/
def Border.Related (f : Lam) (a b : Border) : Prop :=
  a.1 = b.1 ∧ a.2.2 * b.2.1 - b.2.2 * a.2.1 ∈ Ideal.span {f}

theorem Border.free_form {t : Border} (ht : t.Valid f) {K : ℕ+} (hK : t.1 < K) :
    K ∉ t.form.vars := by
  classical
  intro h
  have h1 := vars_add_subset (t.2.1 * MvPolynomial.X t.1) t.2.2 h
  rcases Finset.mem_union.1 h1 with h1 | h1
  · rcases Finset.mem_union.1 (vars_mul _ _ h1) with h2 | h2
    · exact absurd (ht.c_lt K h2) (not_lt.2 hK.le)
    · rw [vars_X] at h2
      have := Finset.mem_singleton.1 h2
      exact absurd hK (by rw [this]; exact lt_irrefl _)
  · exact absurd (ht.z_lt K h1) (not_lt.2 hK.le)

theorem stage_match_border (hf : Prime f) (K : ℕ+) (hfK : K ∉ f.vars) (S S' : Multiset Border)
    (hS : ∀ t ∈ S, t.1 = K ∧ K ∉ t.2.1.vars ∧ K ∉ t.2.2.vars ∧ t.2.1 ∉ Ideal.span {f})
    (hS' : ∀ t ∈ S', t.1 = K ∧ K ∉ t.2.1.vars ∧ K ∉ t.2.2.vars ∧ t.2.1 ∉ Ideal.span {f})
    {u v : Lam} (hu : K ∉ u.vars) (hv : K ∉ v.vars) (hu0 : u ∉ Ideal.span {f})
    (hv0 : v ∉ Ideal.span {f}) (ε : ℤˣ)
    (h : (S.map Border.form).prod * u - ((ε : ℤ) : Lam) * (S'.map Border.form).prod * v ∈
        Ideal.span {f}) :
    Multiset.Rel (Border.Related f) S S' ∧
      (S.map fun t => t.2.1).prod * u - ((ε : ℤ) : Lam) * (S'.map fun t => t.2.1).prod * v ∈
        Ideal.span {f} := by
  have hform : ∀ T : Multiset Border, (∀ t ∈ T, t.1 = K) →
      T.map Border.form = (T.map fun t => (t.2.1, t.2.2)).map
        fun p => p.1 * MvPolynomial.X K + p.2 := by
    intro T hT
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun t ht => ?_
    change t.2.1 * MvPolynomial.X t.1 + t.2.2 = t.2.1 * MvPolynomial.X K + t.2.2
    rw [hT t ht]
  rw [hform S fun t ht => (hS t ht).1, hform S' fun t ht => (hS' t ht).1] at h
  have hS2 : ∀ p ∈ S.map (fun t : Border => (t.2.1, t.2.2)),
      K ∉ p.1.vars ∧ K ∉ p.2.vars ∧ p.1 ∉ Ideal.span {f} := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hp
    exact (hS t ht).2
  have hS2' : ∀ p ∈ S'.map (fun t : Border => (t.2.1, t.2.2)),
      K ∉ p.1.vars ∧ K ∉ p.2.vars ∧ p.1 ∉ Ideal.span {f} := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hp
    exact (hS' t ht).2
  obtain ⟨hr, hc⟩ := stage_match hf K hfK _ _ hS2 hS2' hu hv hu0 hv0 ε h
  refine ⟨?_, ?_⟩
  · rw [Multiset.rel_map] at hr
    refine hr.mono fun a ha b hb hab => ⟨?_, hab⟩
    rw [(hS a ha).1, (hS' b hb).1]
  · have e : ∀ T : Multiset Border,
        (T.map fun t => (t.2.1, t.2.2)).map Prod.fst = T.map fun t => t.2.1 := fun T => by
      rw [Multiset.map_map]; rfl
    rw [e, e] at hc
    exact hc

/-- **The multiset of reduced border monics is determined.**  If the products of the forms of two
families of valid borders agree up to a sign modulo the prime `f` after clearing the leading
coefficients, the two families are matched border by border: same letter, same reduced monic. -/
theorem monic_matching (hf : Prime f) (ε : ℤˣ) :
    ∀ (n : ℕ) (S S' : Multiset Border), S.card + S'.card = n →
      (∀ t ∈ S, t.Valid f) → (∀ t ∈ S', t.Valid f) →
      (S.map Border.form).prod ∉ Ideal.span {f} →
      (S.map Border.form).prod * (S'.map fun t => t.2.1).prod -
        ((ε : ℤ) : Lam) * (S'.map Border.form).prod * (S.map fun t => t.2.1).prod ∈
          Ideal.span {f} →
      Multiset.Rel (Border.Related f) S S' := by
  classical
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S S' hn hV hV' hP0 hH
  by_cases hemp : S + S' = 0
  · have h1 : S = 0 := by
      have := Multiset.card_eq_zero.2 hemp
      rw [Multiset.card_add] at this
      exact Multiset.card_eq_zero.1 (by omega)
    have h2 : S' = 0 := by
      have := Multiset.card_eq_zero.2 hemp
      rw [Multiset.card_add] at this
      exact Multiset.card_eq_zero.1 (by omega)
    rw [h1, h2]
    exact Multiset.Rel.zero
  obtain ⟨t₀, ht₀⟩ := Multiset.exists_mem_of_ne_zero hemp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (S + S').toFinset (fun t => t.1)
    ⟨t₀, Multiset.mem_toFinset.2 ht₀⟩
  rw [Multiset.mem_toFinset] at hm
  have hmax' : ∀ t ∈ S + S', t.1 ≤ m.1 := fun t ht => hmax t (Multiset.mem_toFinset.2 ht)
  set K := m.1 with hK
  have hmV : m.Valid f := by
    rcases Multiset.mem_add.1 hm with h | h
    · exact hV m h
    · exact hV' m h
  have hfK : K ∉ f.vars := fun h => lt_irrefl _ (hmV.f_lt K h)
  -- the partition by the top letter
  set SK := S.filter (fun t => t.1 = K) with hSK
  set Sr := S.filter (fun t => ¬ t.1 = K) with hSr
  set SK' := S'.filter (fun t => t.1 = K) with hSK'
  set Sr' := S'.filter (fun t => ¬ t.1 = K) with hSr'
  have hSsplit : S = SK + Sr := (Multiset.filter_add_not _ S).symm
  have hSsplit' : S' = SK' + Sr' := (Multiset.filter_add_not _ S').symm
  have hrlt : ∀ t ∈ Sr, t.1 < K := by
    intro t ht
    rw [hSr, Multiset.mem_filter] at ht
    exact lt_of_le_of_ne (hmax' t (Multiset.mem_add.2 (Or.inl ht.1))) ht.2
  have hrlt' : ∀ t ∈ Sr', t.1 < K := by
    intro t ht
    rw [hSr', Multiset.mem_filter] at ht
    exact lt_of_le_of_ne (hmax' t (Multiset.mem_add.2 (Or.inr ht.1))) ht.2
  have hcfree : ∀ T : Multiset Border, (∀ t ∈ T, t.Valid f) → (∀ t ∈ T, t.1 ≤ K) →
      K ∉ (T.map fun t : Border => t.2.1).prod.vars := by
    intro T hT hle
    refine free_multiset_prod _ ?_
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
    intro hv
    exact absurd ((hT t ht).c_lt K hv) (not_lt.2 (hle t ht))
  have hcne : ∀ T : Multiset Border, (∀ t ∈ T, t.Valid f) →
      (T.map fun t : Border => t.2.1).prod ∉ Ideal.span {f} := by
    intro T hT
    rw [hprime.multiset_prod_mem_iff_exists_mem]
    rintro ⟨x, hx, hxm⟩
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
    exact (hT t ht).c_ne hxm
  have hSle : ∀ t ∈ S, t.1 ≤ K := fun t ht => hmax' t (Multiset.mem_add.2 (Or.inl ht))
  have hSle' : ∀ t ∈ S', t.1 ≤ K := fun t ht => hmax' t (Multiset.mem_add.2 (Or.inr ht))
  -- products
  set PK := (SK.map Border.form).prod with hPK
  set Pr := (Sr.map Border.form).prod with hPr
  set PK' := (SK'.map Border.form).prod with hPK'
  set Pr' := (Sr'.map Border.form).prod with hPr'
  set CK := (SK.map fun t => t.2.1).prod with hCK
  set Cr := (Sr.map fun t => t.2.1).prod with hCr
  set CK' := (SK'.map fun t => t.2.1).prod with hCK'
  set Cr' := (Sr'.map fun t => t.2.1).prod with hCr'
  have hPsplit : (S.map Border.form).prod = PK * Pr := by
    conv_lhs => rw [hSsplit]
    rw [Multiset.map_add, Multiset.prod_add]
  have hPsplit' : (S'.map Border.form).prod = PK' * Pr' := by
    conv_lhs => rw [hSsplit']
    rw [Multiset.map_add, Multiset.prod_add]
  have hCsplit : (S.map fun t => t.2.1).prod = CK * Cr := by
    conv_lhs => rw [hSsplit]
    rw [Multiset.map_add, Multiset.prod_add]
  have hCsplit' : (S'.map fun t => t.2.1).prod = CK' * Cr' := by
    conv_lhs => rw [hSsplit']
    rw [Multiset.map_add, Multiset.prod_add]
  have hCne : CK * Cr ∉ Ideal.span {f} := by
    rw [← hCsplit]; exact hcne S hV
  have hCne' : CK' * Cr' ∉ Ideal.span {f} := by
    rw [← hCsplit']; exact hcne S' hV'
  have hPr0 : Pr ∉ Ideal.span {f} := fun h => hP0 (by
    rw [hPsplit]; exact Ideal.mul_mem_left _ _ h)
  have hH' : PK * Pr * (CK' * Cr') - ((ε : ℤ) : Lam) * (PK' * Pr') * (CK * Cr) ∈
      Ideal.span {f} := by
    rw [← hPsplit, ← hPsplit', ← hCsplit, ← hCsplit']; exact hH
  have hP0' : PK' * Pr' ∉ Ideal.span {f} := by
    intro h
    have h1 : ((ε : ℤ) : Lam) * (PK' * Pr') * (CK * Cr) ∈ Ideal.span {f} :=
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)
    have h2 : PK * Pr * (CK' * Cr') ∈ Ideal.span {f} := by
      have := Ideal.add_mem _ hH' h1
      rwa [sub_add_cancel] at this
    rcases hprime.mem_or_mem h2 with h3 | h3
    · exact hP0 (by rw [hPsplit]; exact h3)
    · exact hCne' h3
  have hPr0' : Pr' ∉ Ideal.span {f} := fun h => hP0' (Ideal.mul_mem_left _ _ h)
  -- the constants of the top comparison
  have hu : K ∉ (Pr * (CK' * Cr')).vars := by
    refine free_mul (free_multiset_prod _ ?_) ?_
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
      have htS : t ∈ S := (Multiset.mem_filter.1 ht).1
      exact Border.free_form (hV t htS) (hrlt t ht)
    · rw [← hCsplit']; exact hcfree S' hV' hSle'
  have hv : K ∉ (Pr' * (CK * Cr)).vars := by
    refine free_mul (free_multiset_prod _ ?_) ?_
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
      have htS : t ∈ S' := (Multiset.mem_filter.1 ht).1
      exact Border.free_form (hV' t htS) (hrlt' t ht)
    · rw [← hCsplit]; exact hcfree S hV hSle
  have hu0 : Pr * (CK' * Cr') ∉ Ideal.span {f} := fun h =>
    (hprime.mem_or_mem h).elim hPr0 hCne'
  have hv0 : Pr' * (CK * Cr) ∉ Ideal.span {f} := fun h =>
    (hprime.mem_or_mem h).elim hPr0' hCne
  have hSKv : ∀ t ∈ SK, t.1 = K ∧ K ∉ t.2.1.vars ∧ K ∉ t.2.2.vars ∧ t.2.1 ∉ Ideal.span {f} := by
    intro t ht
    obtain ⟨htS, htK⟩ := Multiset.mem_filter.1 ht
    have hv := hV t htS
    refine ⟨htK, fun h => ?_, fun h => ?_, hv.c_ne⟩
    · exact lt_irrefl _ (htK ▸ hv.c_lt K h)
    · exact lt_irrefl _ (htK ▸ hv.z_lt K h)
  have hSKv' : ∀ t ∈ SK', t.1 = K ∧ K ∉ t.2.1.vars ∧ K ∉ t.2.2.vars ∧
      t.2.1 ∉ Ideal.span {f} := by
    intro t ht
    obtain ⟨htS, htK⟩ := Multiset.mem_filter.1 ht
    have hv := hV' t htS
    refine ⟨htK, fun h => ?_, fun h => ?_, hv.c_ne⟩
    · exact lt_irrefl _ (htK ▸ hv.c_lt K h)
    · exact lt_irrefl _ (htK ▸ hv.z_lt K h)
  have hstage : PK * (Pr * (CK' * Cr')) - ((ε : ℤ) : Lam) * PK' * (Pr' * (CK * Cr)) ∈
      Ideal.span {f} := by
    have : PK * (Pr * (CK' * Cr')) - ((ε : ℤ) : Lam) * PK' * (Pr' * (CK * Cr)) =
        PK * Pr * (CK' * Cr') - ((ε : ℤ) : Lam) * (PK' * Pr') * (CK * Cr) := by ring
    rw [this]; exact hH'
  obtain ⟨hr, hc⟩ := stage_match_border hf K hfK SK SK' hSKv hSKv' hu hv hu0 hv0 ε hstage
  -- the leading coefficients give the congruence of the rest
  have hCKne : CK ∉ Ideal.span {f} := hcne SK (fun t ht => hV t (Multiset.mem_filter.1 ht).1)
  have hCKne' : CK' ∉ Ideal.span {f} := hcne SK' (fun t ht => hV' t (Multiset.mem_filter.1 ht).1)
  have hbr : Pr * Cr' - ((ε : ℤ) : Lam) * Pr' * Cr ∈ Ideal.span {f} := by
    have h1 : (CK * CK') * (Pr * Cr' - ((ε : ℤ) : Lam) * Pr' * Cr) ∈ Ideal.span {f} := by
      have : (CK * CK') * (Pr * Cr' - ((ε : ℤ) : Lam) * Pr' * Cr) =
          CK * (Pr * (CK' * Cr')) - ((ε : ℤ) : Lam) * CK' * (Pr' * (CK * Cr)) := by ring
      rw [this]; exact hc
    rcases hprime.mem_or_mem h1 with h2 | h2
    · exact absurd h2 (fun h3 => (hprime.mem_or_mem h3).elim hCKne hCKne')
    · exact h2
  -- cardinalities
  have hcard := Multiset.card_eq_card_of_rel hr
  have hmem : m ∈ SK + SK' := by
    rcases Multiset.mem_add.1 hm with h | h
    · exact Multiset.mem_add.2 (Or.inl (Multiset.mem_filter.2 ⟨h, rfl⟩))
    · exact Multiset.mem_add.2 (Or.inr (Multiset.mem_filter.2 ⟨h, rfl⟩))
  have hpos : 0 < SK.card + SK'.card := by
    rw [← Multiset.card_add]
    exact Multiset.card_pos_iff_exists_mem.2 ⟨m, hmem⟩
  have hnS : S.card = SK.card + Sr.card := by
    conv_lhs => rw [hSsplit]
    rw [Multiset.card_add]
  have hnS' : S'.card = SK'.card + Sr'.card := by
    conv_lhs => rw [hSsplit']
    rw [Multiset.card_add]
  have hrest := ih (Sr.card + Sr'.card) (by omega) Sr Sr' rfl
    (fun t ht => hV t (Multiset.mem_filter.1 ht).1)
    (fun t ht => hV' t (Multiset.mem_filter.1 ht).1) hPr0 hbr
  have hfull := hr.add hrest
  rw [← hSsplit, ← hSsplit'] at hfull
  exact hfull

end Match

end SkewRestorationClock.Windows
