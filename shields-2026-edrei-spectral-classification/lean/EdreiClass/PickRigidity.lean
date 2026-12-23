/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.PickEdrei

/-!
# Reducing the atomic Pick representation to a growth statement

`AtomicPickData.hrepr` carries the canonical representation

`R(z) = γz + ∑ᵢ mᵢ z/(xᵢ - z) + ∑ⱼ nⱼ z/(z + yⱼ)`

of `subsec:maximality-Pick` as a hypothesis, and everything downstream of `thm:Pick-Edrei`'s
forward direction is conditional on it.  The paper obtains it from the Nevanlinna canonical
representation of a Pick function, which Mathlib does not carry — the `Herglotz` declarations at
the pin are the Poisson *kernel* and the `Nevanlinna` ones are value-distribution theory, a
homonym.

What this module does is remove the representation as a *primitive* assumption and replace it
with the one analytic fact it is a packaging of: **the difference `R - edreiR` is entire and
bounded**.  Liouville then forces it constant, and vanishing at the origin forces the constant
to be `0`.  The residues are what make the difference entire — each atom's principal part
cancels — and the growth is what makes it bounded; those are the two things the Nevanlinna
representation supplies, and after this module they are what a proof would have to supply,
rather than the identity itself.

This is a reduction, not a closure: `hrepr` is not derived from Pick-ness here.  What changes is
that the remaining gap is a named growth statement about one explicit difference, rather than an
assumed identity about `f`.

* `eq_of_entire_bounded_sub` — the Liouville step, stated for an arbitrary pair.
* `atomicPickData_of_entire_bounded_sub` — the bundle built from the difference condition
  instead of from `hrepr`.
* `eqOn_edreiProduct_of_entire_bounded_sub` — `thm:Pick-Edrei`'s forward direction under that
  condition.

Sorry-free.
-/

open Filter Set Topology Bornology

namespace EdreiClass

namespace PickEdrei

variable {a b : ℕ} {γ : ℝ} {x : Fin a → ℝ} {m : Fin a → ℕ} {y : Fin b → ℝ} {n : Fin b → ℕ}

/-- **The Liouville step.**  Two functions agreeing at the origin whose difference extends to a
bounded entire function agree wherever the extension does. -/
theorem eq_of_entire_bounded_sub {R S : ℂ → ℂ} {d : ℂ → ℂ} (hd : Differentiable ℂ d)
    (hbd : IsBounded (range d)) (h0 : d 0 = 0) {U : Set ℂ}
    (hagree : ∀ z ∈ U, d z = R z - S z) : ∀ z ∈ U, R z = S z := by
  intro z hz
  have hconst : d z = d 0 := hd.apply_eq_apply_of_bounded hbd z 0
  rw [h0] at hconst
  have := hagree z hz
  rw [hconst] at this
  linear_combination -this

/-- The bundle, built from the difference condition rather than from the representation.

The four structural fields are unchanged; `hrepr` is replaced by the existence of a bounded
entire `d` agreeing with `pickTransform f - edreiR` off the atoms and vanishing at the origin. -/
theorem atomicPickData_of_entire_bounded_sub {f : ℂ → ℂ} (hγ : 0 ≤ γ) (hx : ∀ i, 0 < x i)
    (hy : ∀ j, 0 < y j) (hf0 : f 0 = 1)
    (hdiff : DifferentiableOn ℂ f (atomSet x y)ᶜ)
    (hne : ∀ z ∈ (atomSet x y)ᶜ, f z ≠ 0)
    {d : ℂ → ℂ} (hd : Differentiable ℂ d) (hbd : IsBounded (range d)) (h0 : d 0 = 0)
    (hagree : ∀ z ∈ (atomSet x y)ᶜ, d z = pickTransform f z - edreiR γ x m y n z) :
    AtomicPickData f γ x m y n where
  hγ := hγ
  hx := hx
  hy := hy
  hf0 := hf0
  hdiff := hdiff
  hne := hne
  hrepr := eq_of_entire_bounded_sub hd hbd h0 hagree

/-- **`thm:Pick-Edrei`, the forward direction, on the growth condition instead of on the
representation.**  A real meromorphic `f` with `f(0) = 1`, holomorphic and nonvanishing off the
atoms, whose `pickTransform` differs from `edreiR` by a bounded entire function vanishing at the
origin, is the normalized Schoenberg--Edrei factorization there. -/
theorem eqOn_edreiProduct_of_entire_bounded_sub {f : ℂ → ℂ} (hγ : 0 ≤ γ) (hx : ∀ i, 0 < x i)
    (hy : ∀ j, 0 < y j) (hf0 : f 0 = 1)
    (hdiff : DifferentiableOn ℂ f (atomSet x y)ᶜ)
    (hne : ∀ z ∈ (atomSet x y)ᶜ, f z ≠ 0)
    {d : ℂ → ℂ} (hd : Differentiable ℂ d) (hbd : IsBounded (range d)) (h0 : d 0 = 0)
    (hagree : ∀ z ∈ (atomSet x y)ᶜ, d z = pickTransform f z - edreiR γ x m y n z) :
    Set.EqOn f (edreiProduct γ x m y n) (atomSet x y)ᶜ :=
  eqOn_edreiProduct_of_atomicPickData
    (atomicPickData_of_entire_bounded_sub hγ hx hy hf0 hdiff hne hd hbd h0 hagree)

/-! ### Closing the reduction onto the Hadamard quotient

The bounded-entire condition is itself reducible, and to something explicit.  Hadamard
factorization at exponential type — `NoEscape.exists_poly_exp` — puts a meromorphic `f` whose
divisor is that of `edreiProduct` in the form `f = e^{cz}·edreiProduct`.  For such an `f` the
difference is not merely bounded, it is **computed**:

`pickTransform f - edreiR = -cz`,

because the logarithmic derivative of `e^{cz}` is the constant `c` and `pickTransform` multiplies
by `-z`.  The difference is then automatically entire and zero at the origin, and the whole
condition collapses to `c = 0` — which `c_eq_zero_of_isBounded` shows the boundedness *is*, so
the earlier reduction is tight rather than lossy.

`thm:Pick-Edrei`'s forward direction therefore rests on the Hadamard quotient form and the
vanishing of its exponent, both concrete, rather than on the Nevanlinna representation. -/

/-- The logarithmic derivative of `e^{cz}` is the constant `c`. -/
theorem logDeriv_exp_linear (c z : ℂ) : logDeriv (fun w : ℂ => Complex.exp (c * w)) z = c := by
  have h1 : HasDerivAt (fun w : ℂ => c * w) c z := by
    simpa using (hasDerivAt_id z).const_mul c
  have hd : HasDerivAt (fun w : ℂ => Complex.exp (c * w)) (Complex.exp (c * z) * c) z :=
    h1.cexp
  rw [logDeriv_apply, hd.deriv]
  field_simp [Complex.exp_ne_zero]

/-- **The difference is computed for the Hadamard quotient form.** -/
theorem pickTransform_exp_mul (g : ℂ → ℂ) (c : ℂ) {z : ℂ}
    (hg : g z ≠ 0) (hgd : DifferentiableAt ℂ g z) :
    pickTransform (fun w => Complex.exp (c * w) * g w) z = -(c * z) + pickTransform g z := by
  have hed : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (c * w)) z := by fun_prop
  have hene : Complex.exp (c * z) ≠ 0 := Complex.exp_ne_zero _
  rw [pickTransform, pickTransform, logDeriv_fun_mul z hene hg hed hgd, logDeriv_exp_linear]
  ring

/-- With `f = e^{cz}·edreiProduct`, the difference from `edreiR` is exactly `-cz`. -/
theorem sub_edreiR_of_exp_mul (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (c : ℂ) :
    ∀ z ∈ (atomSet x y)ᶜ,
      (fun w : ℂ => -(c * w)) z
        = pickTransform (fun w => Complex.exp (c * w) * edreiProduct γ x m y n w) z
          - edreiR γ x m y n z := by
  intro z hz
  obtain ⟨hzx, hzy⟩ := mem_compl_atomSet_iff.mp hz
  have hne : edreiProduct γ x m y n z ≠ 0 := edreiProduct_ne_zero hx hy hzx hzy
  have hd : DifferentiableAt ℂ (edreiProduct γ x m y n) z :=
    (differentiableOn_compl_atomSet_edreiProduct hy).differentiableAt
      (isOpen_compl_atomSet.mem_nhds hz)
  rw [pickTransform_exp_mul _ c hne hd, pickTransform_edreiProduct hx hy hzx hzy]
  ring

/-- **The boundedness condition is exactly `c = 0`.**  `z ↦ -cz` has unbounded range for
`c ≠ 0`, so the earlier reduction loses nothing. -/
theorem c_eq_zero_of_isBounded {c : ℂ} (hbd : IsBounded (range fun z : ℂ => -(c * z))) :
    c = 0 := by
  by_contra hc
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).mp hbd
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨t, ht⟩ := exists_nat_gt ((C + 1) / ‖c‖)
  have hmem : ‖-(c * ((t : ℝ) : ℂ))‖ ≤ C := hC _ ⟨((t : ℝ) : ℂ), rfl⟩
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg t)] at hmem
  have : (C + 1) / ‖c‖ * ‖c‖ < (t : ℝ) * ‖c‖ := by
    exact mul_lt_mul_of_pos_right ht hcn
  rw [div_mul_cancel₀ _ (ne_of_gt hcn)] at this
  linarith

/-- **`thm:Pick-Edrei`'s forward direction from the Hadamard quotient.**  With the exponent
vanishing, the quotient form *is* the factorization. -/
theorem eqOn_edreiProduct_of_exp_mul
    {c : ℂ} (hc : c = 0) :
    Set.EqOn (fun w : ℂ => Complex.exp (c * w) * edreiProduct γ x m y n w)
      (edreiProduct γ x m y n) (atomSet x y)ᶜ := by
  subst hc
  intro z _
  simp

/-! ### The Hadamard quotient form itself

`NoEscape.exists_poly_exp` factors an entire function of exponential type with finitely many
zeros as a polynomial times `e^{cz+c₀}`.  Applied to the numerator and the denominator of a
meromorphic `f` whose divisor is that of `edreiProduct`, it delivers the two factors as the atom
products up to an exponential; this is the step that turns those two factorizations into the
quotient form the previous section consumes.  It is division, not analysis. -/

/-- **The Hadamard quotient form.**  When the two entire factors are the atom products up to an
exponential, the quotient is `e^{cz}` times `edreiProduct`. -/
theorem exp_mul_edreiProduct_of_factors {f A C : ℂ → ℂ} {c : ℂ} {U : Set ℂ}
    (hf : ∀ z ∈ U, f z = A z / C z)
    (hA : ∀ z, A z = Complex.exp (c * z) * edreiNumer γ x m z)
    (hC : ∀ z, C z = edreiDenom y n z) :
    ∀ z ∈ U, f z = Complex.exp (c * z) * edreiProduct γ x m y n z := by
  intro z hz
  rw [hf z hz, hA z, hC z, edreiProduct, mul_div_assoc]

/-- **`thm:Pick-Edrei`'s forward direction from the Hadamard factors.**  With the two factors in
Hadamard form and the exponent vanishing, `f` is the normalized factorization. -/
theorem eqOn_edreiProduct_of_factors {f A C : ℂ → ℂ} {c : ℂ}
    (hf : ∀ z ∈ (atomSet x y)ᶜ, f z = A z / C z)
    (hA : ∀ z, A z = Complex.exp (c * z) * edreiNumer γ x m z)
    (hC : ∀ z, C z = edreiDenom y n z) (hc : c = 0) :
    Set.EqOn f (edreiProduct γ x m y n) (atomSet x y)ᶜ := by
  intro z hz
  rw [exp_mul_edreiProduct_of_factors hf hA hC z hz, hc]
  simp

/-! ### Non-vacuity

The condition is satisfiable, and by the intended witness: for `f = edreiProduct` itself the
difference is identically zero, which is entire, bounded and zero at the origin.  So the
hypothesis class is not empty and the reduction is not vacuous. -/

theorem entire_bounded_sub_edreiProduct (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    ∀ z ∈ (atomSet x y)ᶜ,
      (fun _ : ℂ => (0 : ℂ)) z = pickTransform (edreiProduct γ x m y n) z - edreiR γ x m y n z := by
  intro z hz
  obtain ⟨hzx, hzy⟩ := mem_compl_atomSet_iff.mp hz
  rw [pickTransform_edreiProduct hx hy hzx hzy]
  ring

theorem isBounded_range_zero : IsBounded (range (fun _ : ℂ => (0 : ℂ))) := by
  simp [Set.range_const]

/-- The intended witness satisfies the reduced hypotheses. -/
theorem eqOn_edreiProduct_self (hγ : 0 ≤ γ) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    Set.EqOn (edreiProduct γ x m y n) (edreiProduct γ x m y n) (atomSet x y)ᶜ :=
  eqOn_edreiProduct_of_entire_bounded_sub hγ hx hy (edreiProduct_zero γ x m y n)
    (differentiableOn_compl_atomSet_edreiProduct hy)
    (fun z hz => by
      obtain ⟨hzx, hzy⟩ := mem_compl_atomSet_iff.mp hz
      exact edreiProduct_ne_zero hx hy hzx hzy)
    (differentiable_const 0) isBounded_range_zero rfl
    (entire_bounded_sub_edreiProduct hx hy)

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.PickEdrei.eq_of_entire_bounded_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_of_entire_bounded_sub

/-- info: 'EdreiClass.PickEdrei.atomicPickData_of_entire_bounded_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms atomicPickData_of_entire_bounded_sub

/--
info: 'EdreiClass.PickEdrei.eqOn_edreiProduct_of_entire_bounded_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eqOn_edreiProduct_of_entire_bounded_sub

/-- info: 'EdreiClass.PickEdrei.pickTransform_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pickTransform_exp_mul

/-- info: 'EdreiClass.PickEdrei.sub_edreiR_of_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sub_edreiR_of_exp_mul

/-- info: 'EdreiClass.PickEdrei.c_eq_zero_of_isBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms c_eq_zero_of_isBounded

/-- info: 'EdreiClass.PickEdrei.exp_mul_edreiProduct_of_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exp_mul_edreiProduct_of_factors

/-- info: 'EdreiClass.PickEdrei.eqOn_edreiProduct_of_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eqOn_edreiProduct_of_factors

end PickEdrei

end EdreiClass
