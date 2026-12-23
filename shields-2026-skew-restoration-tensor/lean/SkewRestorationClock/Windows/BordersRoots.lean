/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersRoots.lean (border matching and window readout)
import Mathlib

/-!
# Products of monic linear factors determine their roots, and one letter of `Λ` modulo a prime

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): "Each factor is monic linear in `h_{k_i}` over the smaller letters ... Compare the
products at their greatest such letter, cancel all matching monic linear factors."

* `root_matching`: over a field, `C a * ∏ (X - C r_i) = C a' * ∏ (X - C r'_j)` with `a ≠ 0` gives
  `a = a'` and equal multisets of roots.
* `Lam` is `Λ = ℚ[h_n : n ∈ ℕ+]` and `ev0 K` sets the letter `h_K` to zero.  For `f` prime and free
  of `h_K`, `exists_reduction` is the reduction modulo `f` to the polynomial ring `E[T]` over the
  fraction field `E` of `ℚ[h_n, n ≠ K] / (f)`, with `h_K ↦ T`: a polynomial of `Λ` free of `h_K` is
  sent to a constant, which vanishes only on multiples of `f`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open Polynomial

section Roots

variable {E : Type*} [Field E]

/-- **The roots of a product of monic linear factors.** -/
theorem root_matching (s s' : Multiset E) {a a' : E} (ha : a ≠ 0)
    (h : C a * (s.map fun r => X - C r).prod = C a' * (s'.map fun r => X - C r).prod) :
    a = a' ∧ s = s' := by
  have hm : (s.map fun r => X - C r).prod.Monic :=
    monic_multiset_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hm' : (s'.map fun r => X - C r).prod.Monic :=
    monic_multiset_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hlead : a = a' := by
    have := congrArg leadingCoeff h
    rwa [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C, hm.leadingCoeff,
      hm'.leadingCoeff, mul_one, mul_one] at this
  subst hlead
  refine ⟨rfl, ?_⟩
  have h2 := mul_left_cancel₀ (C_ne_zero.2 ha) h
  have h3 := congrArg Polynomial.roots h2
  rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at h3

end Roots

section Reduce

open MvPolynomial

/-- The ring `Λ = ℚ[h_n : n ∈ ℕ+]`. -/
abbrev Lam : Type := MvPolynomial ℕ+ ℚ

/-- The letters other than `h_K`. -/
abbrev OthK (K : ℕ+) : Type := {n : ℕ+ // n ≠ K}

/-- Setting the letter `h_K` to zero. -/
noncomputable def ev0 (K : ℕ+) : Lam →ₐ[ℚ] MvPolynomial (OthK K) ℚ :=
  aeval fun u => if h : u = K then 0 else X ⟨u, h⟩

theorem ev0_rename (K : ℕ+) (q : MvPolynomial (OthK K) ℚ) :
    ev0 K (rename Subtype.val q) = q := by
  have h : (ev0 K).comp (rename (Subtype.val : OthK K → ℕ+)) = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro u
    simp [ev0, u.2]
  exact congrArg (fun φ => φ q) h

theorem eq_rename_ev0 (K : ℕ+) {x : Lam} (hx : K ∉ x.vars) :
    x = rename Subtype.val (ev0 K x) := by
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range x (Subtype.val : OthK K → ℕ+)
    Subtype.val_injective (by
      intro n hn
      exact ⟨⟨n, fun h => hx (h ▸ hn)⟩, rfl⟩)
  rw [ev0_rename]

theorem prime_ev0 (K : ℕ+) {f : Lam} (hf : Prime f) (hfK : K ∉ f.vars) : Prime (ev0 K f) := by
  have hfe := eq_rename_ev0 K hfK
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    apply hf.ne_zero
    rw [hfe, h0, map_zero]
  · intro hu
    apply hf.not_isUnit
    rw [hfe]
    exact hu.map _
  · intro a b hab
    obtain ⟨g, hg⟩ := hab
    have h1 : f ∣ rename Subtype.val a * rename Subtype.val b := by
      refine ⟨rename Subtype.val g, ?_⟩
      rw [← map_mul, hg, map_mul]
      congr 1
      exact (eq_rename_ev0 K hfK).symm
    rcases hf.dvd_or_dvd h1 with ⟨w, hw⟩ | ⟨w, hw⟩
    · left
      refine ⟨ev0 K w, ?_⟩
      have := congrArg (ev0 K) hw
      rwa [ev0_rename, map_mul] at this
    · right
      refine ⟨ev0 K w, ?_⟩
      have := congrArg (ev0 K) hw
      rwa [ev0_rename, map_mul] at this

/-- **Reduction modulo a prime `f` at the letter `h_K`.**  For `f` prime and free of `h_K` there
are a field `E`, a ring map `π : Λ → E` and a ring map `Φ : Λ → E[T]` with `Φ h_K = T`,
`Φ x = C (π x)` for `x` free of `h_K`, `Φ` vanishing on multiples of `f`, and `π x = 0` only for
multiples of `f` among the `x` free of `h_K`. -/
theorem exists_reduction (K : ℕ+) {f : Lam} (hf : Prime f) (hfK : K ∉ f.vars) :
    ∃ (E : Type) (_ : Field E) (π : Lam →+* E) (Φ : Lam →+* E[X]),
      Φ (MvPolynomial.X K) = Polynomial.X ∧
      (∀ x, K ∉ x.vars → Φ x = Polynomial.C (π x)) ∧
      (∀ g ∈ Ideal.span {f}, Φ g = 0) ∧
      (∀ x, K ∉ x.vars → π x = 0 → x ∈ Ideal.span {f}) := by
  classical
  set f' := ev0 K f with hf'
  have hfe : f = rename Subtype.val f' := eq_rename_ev0 K hfK
  have hprime : Prime f' := prime_ev0 K hf hfK
  have : (Ideal.span {f'}).IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
  let D := MvPolynomial (OthK K) ℚ ⧸ Ideal.span {f'}
  have : IsDomain D := Ideal.Quotient.isDomain _
  let E := FractionRing D
  let ψ : MvPolynomial (OthK K) ℚ →ₐ[ℚ] E :=
    (IsScalarTower.toAlgHom ℚ D E).comp (Ideal.Quotient.mkₐ ℚ (Ideal.span {f'}))
  let π : Lam →+* E := (ψ : MvPolynomial (OthK K) ℚ →+* E).comp (ev0 K : Lam →+* _)
  let Φa : Lam →ₐ[ℚ] E[X] :=
    aeval fun u => if h : u = K then Polynomial.X else Polynomial.C (ψ (MvPolynomial.X ⟨u, h⟩))
  have hΦren : ∀ q : MvPolynomial (OthK K) ℚ, Φa (rename Subtype.val q) = Polynomial.C (ψ q) := by
    intro q
    have h : Φa.comp (rename (Subtype.val : OthK K → ℕ+)) =
        (Polynomial.CAlgHom : E →ₐ[ℚ] E[X]).comp ψ := by
      apply MvPolynomial.algHom_ext
      intro u
      simp [Φa, u.2]
    exact congrArg (fun φ => φ q) h
  have hΦfree : ∀ x, K ∉ x.vars → Φa x = Polynomial.C (π x) := by
    intro x hx
    conv_lhs => rw [eq_rename_ev0 K hx]
    rw [hΦren]
    rfl
  have hψf : ψ f' = 0 := by
    change algebraMap D E (Ideal.Quotient.mk _ f') = 0
    rw [(Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.mem_span_singleton_self f'), map_zero]
  refine ⟨E, inferInstance, π, Φa, ?_, hΦfree, ?_, ?_⟩
  · simp [Φa]
  · intro g hg
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hg
    rw [← hw, map_mul]
    have h1 : Φa f = Polynomial.C (π f) := hΦfree f hfK
    have h2 : π f = 0 := hψf
    change Φa w * Φa f = 0
    rw [h1, h2, map_zero, mul_zero]
  · intro x hx h0
    have h1 : ψ (ev0 K x) = 0 := h0
    have h2 : Ideal.Quotient.mk (Ideal.span {f'}) (ev0 K x) = 0 := by
      have : algebraMap D E (Ideal.Quotient.mk _ (ev0 K x)) = 0 := h1
      exact (map_eq_zero_iff (algebraMap D E) (IsFractionRing.injective D E)).1 this
    have h3 : ev0 K x ∈ Ideal.span {f'} := Ideal.Quotient.eq_zero_iff_mem.1 h2
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 h3
    have hx' : x = rename Subtype.val g * f := by
      calc x = rename Subtype.val (ev0 K x) := eq_rename_ev0 K hx
        _ = rename Subtype.val (g * f') := by rw [hg]
        _ = rename Subtype.val g * f := by rw [map_mul, ← hfe]
    exact Ideal.mem_span_singleton'.2 ⟨_, hx'.symm⟩

end Reduce

end SkewRestorationClock.Windows
