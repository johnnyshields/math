/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.RingTheory.PowerSeries.LagrangeInversion
import ExtSinc.PencilRecurrence

/-!
# The reversed inverse and the exact rank-one power sums

Formalizes `../shields-2026-exterior-sinc-hierarchies.tex`, §10 «Exact identities at exterior
rank one» (`sec:scalar`): `lem:reversed-inverse`, `eq:scalar-moments`, and
`eq:exact-power-sums`.

Write `h = 1 - f` with `h = X u`, `u` of unit constant term `d₁`, and let `χ = X q` be the
formal inverse, `h(χ(w)) = w`.  Put `v = u⁻¹`, so that `v` is the power series the paper writes
as the formal quotient `V(t) = t/h(t)`, and `p = q⁻¹`.

Everything here is stated through **logarithmic derivatives** rather than through formal
logarithms.  The paper's `ℓ[w^ℓ]log G` is `[w^{ℓ-1}](G' G⁻¹)` for any `G` of constant term one,
and the pinned Mathlib carries `PowerSeries.logOf` with no `logOf_mul` and no chain rule, so the
logarithm would have to be built before it could be used.  The logarithmic derivative needs
neither, and the two statements are equivalent term by term.

## Main results

* `coeff_pow_eq_coeff_reversed` — **`lem:reversed-inverse`, `eq:reversed-inverse-congruence`**:
  `[t^n]h^{n-j} = [w^j](p^{n+1} χ')`, the residue substitution `w = h(t)`, `t = χ(w)`.  The right
  side is the paper's `w^{n+1}χ'(w)/χ(w)^{n+1}` with the `X^{n+1}` of `χ^{n+1} = X^{n+1}q^{n+1}`
  canceled, so that both sides are honest power series.
* `coeff_logDeriv_q_eq` — **`eq:scalar-moments`**: `m_ℓ = [w^{ℓ-1}](q' p) = [t^ℓ] v^ℓ`, which is
  the paper's `m_ℓ = ℓ[w^ℓ]log(d₁χ(w)/w) = [t^ℓ](t/(1-f(t)))^ℓ`.
* `coeff_logDeriv_prod_one_sub` — Newton's identity in logarithmic-derivative form:
  for `Q̃ = ∏_j (1 - ρ_j X)`, `[w^{ℓ-1}](Q̃' Q̃⁻¹) = -∑_j ρ_j^ℓ`.
* `power_sum_eq` — **`eq:exact-power-sums`**: `∑_j ρ_{n,j}^ℓ = n m_ℓ + γ_ℓ` for `1 ≤ ℓ ≤ n`.

## Implementation notes

`PowerSeries.intOf` is a formal antiderivative over a `ℚ`-algebra; Mathlib has none at the pinned
revision.  It is used once, to name the series `H` with `H' = u'v` whose composition with `χ` is
the paper's `-log(d₁χ(w)/w)`.  `H` itself never appears in a statement.

Sorry-free.
-/

open scoped BigOperators
open PowerSeries Shields

namespace ExtSinc

/-! ### A formal antiderivative

Over a `ℚ`-algebra every power series has a primitive with zero constant term.  This is the one
ingredient the Lagrange step needs that Mathlib does not carry. -/

section Antiderivative

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The formal antiderivative: `[X^n] ∫F = (1/n)[X^{n-1}]F` for `n ≥ 1`, and `0` at `n = 0`. -/
noncomputable def intOf (F : A⟦X⟧) : A⟦X⟧ :=
  mk fun n => if n = 0 then 0 else (algebraMap ℚ A ((n : ℚ)⁻¹)) * coeff (n - 1) F

@[simp] theorem constantCoeff_intOf (F : A⟦X⟧) : constantCoeff (intOf F) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, intOf, coeff_mk, ite_eq_left rfl]

/-- `∫F` is a primitive of `F`. -/
@[simp] theorem derivative_intOf (F : A⟦X⟧) : d⁄dX (intOf F) = F := by
  ext n
  rw [coeff_derivative, intOf, coeff_mk, ite_eq_right (Nat.succ_ne_zero n)]
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hunit : ((n : A) + 1) * algebraMap ℚ A (((n + 1 : ℕ) : ℚ))⁻¹ = 1 := by
    have hcast : ((n : A) + 1) = algebraMap ℚ A ((n + 1 : ℕ) : ℚ) := by
      push_cast
      ring
    rw [hcast, ← map_mul, mul_inv_cancel₀ hne, map_one]
  simp only [Nat.add_sub_cancel]
  calc ((algebraMap ℚ A) (((n + 1 : ℕ) : ℚ))⁻¹ * coeff n F) * ((n : A) + 1)
      = (((n : A) + 1) * algebraMap ℚ A (((n + 1 : ℕ) : ℚ))⁻¹) * coeff n F := by ring
    _ = coeff n F := by rw [hunit, one_mul]

end Antiderivative

/-! ### The residue substitution (`lem:reversed-inverse`)

`Shields.coeff_subst_mul_inv_pow_mul_derivative` is the change-of-variables identity of formal
residue calculus.  Run with the *inverse* series in the substituting slot, it turns a `t`-side
coefficient of a power of `h` into a `w`-side coefficient, which is exactly the step the paper
performs as `Res_{t=0} → Res_{w=0}`. -/

section Residue

variable {A : Type*} [CommRing A] [IsAddTorsionFree A] {u q p : A⟦X⟧}

/-- **Paper §10 `lem:reversed-inverse`, `eq:reversed-inverse-congruence`.**  With `h = Xu` and
`χ = Xq` its compositional inverse, and `p = q⁻¹`,

    [t^n] h^{n-j}  =  [w^j] (p^{n+1} · χ'),      0 ≤ j ≤ n.

The paper writes the right side as `[w^j](w^{n+1}χ'(w)/χ(w)^{n+1})`; since `χ = Xq`, the factor
`χ^{n+1} = X^{n+1}q^{n+1}` cancels the `w^{n+1}`, leaving `p^{n+1}χ'`.  The left side is
`d₁^n [w^j]Q̃_n` by `coeff_reversedPencil`, so this is the congruence of the lemma. -/
theorem coeff_pow_eq_coeff_reversed (hqp : q * p = 1)
    (hinv : (X * u).subst (X * q) = X) {n j : ℕ} (hj : j ≤ n) :
    coeff n ((X * u) ^ (n - j)) = coeff j (p ^ (n + 1) * d⁄dX (X * q)) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + j := ⟨n - j, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hcov := coeff_subst_mul_inv_pow_mul_derivative hqp ((X * u) ^ i) (i + j)
  have hq : HasSubst (X * q : A⟦X⟧) := hasSubst_X_mul q
  rw [subst_pow hq, hinv] at hcov
  rw [← hcov, mul_assoc, add_comm i j, coeff_X_pow_mul]

end Residue

/-! ### The rank-one moments (`eq:scalar-moments`)

`m_ℓ = ℓ[w^ℓ]log(d₁χ(w)/w)` is `[w^{ℓ-1}](q'q⁻¹)`, since `d₁χ(w)/w = d₁q(w)` has constant term
one and a constant factor does not move a logarithmic derivative.  Lagrange--Bürmann at
`H' = u'v` identifies it with `[t^ℓ]v^ℓ`, the second expression of `eq:scalar-moments`. -/

section MomentsRat

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Cancellation of `ℓ` in a `ℚ`-algebra, stated so that it also holds in the trivial ring:
the scalar is inverted rather than canceled against a nonvanishing hypothesis. -/
private theorem succ_cancel (m : ℕ) {a b : A}
    (h : ((m : ℚ) + 1) • a = ((m : ℚ) + 1) • b) : a = b := by
  have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
  calc a = (((m : ℚ) + 1)⁻¹ * ((m : ℚ) + 1)) • a := by
        rw [inv_mul_cancel₀ hne, one_smul]
    _ = (((m : ℚ) + 1)⁻¹) • (((m : ℚ) + 1) • b) := by rw [mul_smul, h]
    _ = b := by rw [← mul_smul, inv_mul_cancel₀ hne, one_smul]

/-- `v'v^{ℓ-1}` integrates to `v^ℓ/ℓ`, so its `t^{ℓ-1}` coefficient is `[t^ℓ]v^ℓ`.  Canceling the
`ℓ` is where the `ℚ`-algebra hypothesis is used. -/
theorem coeff_deriv_mul_pow (v : A⟦X⟧) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    coeff (ℓ - 1) (d⁄dX v * v ^ (ℓ - 1)) = coeff ℓ (v ^ ℓ) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hpow : d⁄dX (v ^ (m + 1)) = ((m + 1 : ℕ) : A⟦X⟧) * (d⁄dX v * v ^ m) := by
    rw [derivative_pow]
    simp only [Nat.add_sub_cancel]
    ring
  have h := coeff_derivative (v ^ (m + 1)) m
  rw [hpow] at h
  have hnat : ((m + 1 : ℕ) : A⟦X⟧) = C ((m + 1 : ℕ) : A) := by
    rw [← map_natCast (C : A →+* A⟦X⟧)]
  rw [hnat, coeff_C_mul] at h
  refine succ_cancel m ?_
  have hsmul : ∀ x : A, ((m : ℚ) + 1) • x = ((m + 1 : ℕ) : A) * x := by
    intro x
    rw [Algebra.smul_def, map_add, map_natCast, map_one]
    push_cast
    ring
  rw [hsmul, hsmul, h]
  push_cast
  ring

end MomentsRat

section Transport

variable {A : Type*} [CommRing A] {u v q p : A⟦X⟧}

/-! #### Transporting `u` and `v` along the inverse

`p = u ∘ χ` and `q = v ∘ χ`: substituting the inverse into `h/X` and its reciprocal produces the
reciprocal pair on the `w` side.  Both are read off `h ∘ χ = X` after canceling the regular
element `X`. -/

/-- `u ∘ χ = p`: the reciprocal of `q` is `h/X` read along the inverse. -/
theorem subst_u_eq (hqp : q * p = 1) (hinv : (X * u).subst (X * q) = X) :
    u.subst (X * q) = p := by
  have hq : HasSubst (X * q : A⟦X⟧) := hasSubst_X_mul q
  have hmul : (X * q) * u.subst (X * q) = X := by
    have hsm := subst_mul (a := (X * q : A⟦X⟧)) hq X u
    rw [subst_X hq] at hsm
    rw [← hsm, hinv]
  have hq' : X * (q * u.subst (X * q)) = X * 1 := by
    rw [mul_one, ← mul_assoc]; exact hmul
  have hone : q * u.subst (X * q) = 1 := X_mul_cancel hq'
  calc u.subst (X * q) = 1 * u.subst (X * q) := (one_mul _).symm
    _ = (p * q) * u.subst (X * q) := by rw [mul_comm p q, hqp]
    _ = p * (q * u.subst (X * q)) := mul_assoc _ _ _
    _ = p := by rw [hone, mul_one]

/-- `v ∘ χ = q`: the companion of `subst_u_eq`, since substitution is a ring map. -/
theorem subst_v_eq (huv : u * v = 1) (hqp : q * p = 1)
    (hinv : (X * u).subst (X * q) = X) : v.subst (X * q) = q := by
  have hq : HasSubst (X * q : A⟦X⟧) := hasSubst_X_mul q
  have hprod : p * v.subst (X * q) = 1 := by
    rw [← subst_u_eq hqp hinv, ← subst_mul hq, huv, ← coe_substAlgHom hq, map_one]
  calc v.subst (X * q) = 1 * v.subst (X * q) := (one_mul _).symm
    _ = (q * p) * v.subst (X * q) := by rw [hqp]
    _ = q * (p * v.subst (X * q)) := mul_assoc _ _ _
    _ = q := by rw [hprod, mul_one]

end Transport

section Moments

variable {A : Type*} [CommRing A] [Algebra ℚ A] [IsAddTorsionFree A] {u v q p : A⟦X⟧}

/-! #### The moment identity -/

/-- **Paper §10 `eq:scalar-moments`.**  The rank-one moment, in both of the paper's forms:

    m_ℓ = ℓ[w^ℓ] log(d₁χ(w)/w) = [w^{ℓ-1}](q' q⁻¹)  =  [t^ℓ] (t/h(t))^ℓ = [t^ℓ] v^ℓ.

The left side is the logarithmic derivative of `d₁q = d₁χ(w)/w`, a series of constant term one; a
constant factor does not move a logarithmic derivative, so `d₁` does not appear.  Lagrange--Bürmann
is applied at the primitive of `u'v`, whose composition with `χ` has derivative `-q'p`. -/
theorem coeff_logDeriv_q_eq (huv : u * v = 1) (hqp : q * p = 1)
    (hg : (X * q).subst (X * u) = X) (hinv : (X * u).subst (X * q) = X)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    coeff (ℓ - 1) (d⁄dX q * p) = coeff ℓ (v ^ ℓ) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set H : A⟦X⟧ := intOf (d⁄dX u * v) with hH
  have hHd : d⁄dX H = d⁄dX u * v := derivative_intOf _
  have hq : HasSubst (X * q : A⟦X⟧) := hasSubst_X_mul q
  have hq0 : constantCoeff (X * q : A⟦X⟧) = 0 := by simp
  -- Lagrange--Bürmann at `H`
  have hlag := lagrange_burmann huv hq0 hg H m
  -- the right-hand side is `-[t^{m+1}] v^{m+1}`
  have hrhs : coeff m (d⁄dX H * v ^ (m + 1)) = -coeff (m + 1) (v ^ (m + 1)) := by
    have hfac : d⁄dX H * v ^ (m + 1) = -(d⁄dX v * v ^ m) := by
      have hsq := sq_mul_derivative_of_mul_eq_one huv
      calc d⁄dX H * v ^ (m + 1) = (v ^ 2 * d⁄dX u) * v ^ m := by
            rw [hHd]; ring
        _ = -(d⁄dX v * v ^ m) := by rw [hsq]; ring
    have hstep := coeff_deriv_mul_pow (A := A) v (ℓ := m + 1) (Nat.le_add_left 1 m)
    simp only [Nat.add_sub_cancel] at hstep
    rw [hfac, map_neg, hstep]
  -- the left-hand side is `-[w^{m}](q' p)`
  have hchain : d⁄dX (H.subst (X * q)) = -(d⁄dX q * p) := by
    have hsub : d⁄dX (H.subst (X * q)) = (d⁄dX H).subst (X * q) * d⁄dX (X * q) :=
      derivative_subst hq
    have hHsub : (d⁄dX H).subst (X * q) = (d⁄dX u).subst (X * q) * q := by
      rw [hHd, subst_mul hq, subst_v_eq huv hqp hinv]
    have hp : d⁄dX p = (d⁄dX u).subst (X * q) * d⁄dX (X * q) := by
      rw [← subst_u_eq hqp hinv, derivative_subst hq]
    have hqp' : q * d⁄dX p + p * d⁄dX q = 0 := by
      have h1 : d⁄dX (q * p) = 0 := by rw [hqp]; simp
      rw [Derivation.leibniz] at h1
      simpa [smul_eq_mul] using h1
    calc d⁄dX (H.subst (X * q))
        = ((d⁄dX u).subst (X * q) * q) * d⁄dX (X * q) := by rw [hsub, hHsub]
      _ = q * d⁄dX p := by rw [hp]; ring
      _ = -(d⁄dX q * p) := by linear_combination hqp'
  have hlhs : (m + 1) • coeff (m + 1) (H.subst (X * q)) = -coeff m (d⁄dX q * p) := by
    have := congrArg (coeff m) hchain
    rw [coeff_derivative, map_neg] at this
    rw [← this, nsmul_eq_mul]
    push_cast
    ring
  rw [hlhs, hrhs] at hlag
  exact neg_injective hlag

end Moments

/-! ### Logarithmic derivatives

`F' S` with `F S = 1` is the logarithmic derivative.  It turns products into sums, which is the
only property the assembly uses, and it is what stands in for the paper's formal logarithms. -/

section LogDeriv

variable {A : Type*} [CommRing A]

/-- **Logarithmic derivatives add over products.** -/
theorem logDeriv_mul {F S G T : A⟦X⟧} (hF : F * S = 1) (hG : G * T = 1) :
    d⁄dX (F * G) * (S * T) = d⁄dX F * S + d⁄dX G * T := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  linear_combination (d⁄dX G * T) * hF + (d⁄dX F * S) * hG

/-- Logarithmic derivatives add over a finite product. -/
theorem logDeriv_prod {ι : Type*} (s : Finset ι) (F S : ι → A⟦X⟧)
    (h : ∀ i ∈ s, F i * S i = 1) :
    d⁄dX (∏ i ∈ s, F i) * (∏ i ∈ s, S i) = ∑ i ∈ s, d⁄dX (F i) * S i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      have hprod : (∏ i ∈ s, F i) * (∏ i ∈ s, S i) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i hi => h i (Finset.mem_insert_of_mem hi)
      rw [logDeriv_mul (h a (Finset.mem_insert_self a s)) hprod,
        ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

/-- The geometric series `∑ r^m X^m`, the inverse of `1 - rX`. -/
noncomputable def geom (r : A) : A⟦X⟧ := mk fun m => r ^ m

theorem one_sub_mul_geom (r : A) : (1 - C r * X) * geom r = 1 := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [geom]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul,
      geom, coeff_mk, coeff_mk, coeff_one, ite_eq_right (Nat.succ_ne_zero m)]
    ring

/-- **Newton's identity, in logarithmic-derivative form.**  For `Q̃ = ∏_i (1 - ρ_i X)`,

    [X^{ℓ-1}](Q̃' Q̃⁻¹)  =  -∑_i ρ_i^ℓ,

which is the paper's `log Q̃(w) = -∑_ℓ (w^ℓ/ℓ) ∑_i ρ_i^ℓ` differentiated. -/
theorem coeff_logDeriv_prod_one_sub {ι : Type*} (s : Finset ι) (ρ : ι → A)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    coeff (ℓ - 1) (d⁄dX (∏ i ∈ s, (1 - C (ρ i) * X)) * ∏ i ∈ s, geom (ρ i))
      = -∑ i ∈ s, ρ i ^ ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [logDeriv_prod s _ _ fun i _ => one_sub_mul_geom (ρ i), map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : d⁄dX (1 - C (ρ i) * X) = -C (ρ i) := by
    rw [map_sub, derivative_one, Derivation.leibniz]
    simp [smul_eq_mul]
  rw [hd, neg_mul, map_neg, coeff_C_mul, geom, coeff_mk]
  ring

end LogDeriv

/-! ### Transferring a logarithmic derivative across a congruence

Two series agreeing through degree `m` have logarithmic derivatives agreeing through degree
`m - 1`: the derivative loses one order, and the inverses inherit the congruence.  This is what
carries `eq:reversed-inverse-congruence` — an identity only *through degree `n`* — into an
identity between power sums, and it is what bounds `eq:exact-power-sums` to `ℓ ≤ n`. -/

section Transfer

variable {A : Type*} [CommRing A]

/-- A congruence passes to the inverses: `F = G + X^{m+1}E` with both invertible gives
`S = T - X^{m+1}(TES)`. -/
theorem inv_sub_of_congr {F G S T E : A⟦X⟧} {m : ℕ}
    (hFG : F = G + X ^ (m + 1) * E) (hFS : F * S = 1) (hGT : G * T = 1) :
    S = T - X ^ (m + 1) * (T * E * S) := by
  have hT : T * F = 1 + X ^ (m + 1) * (T * E) := by
    rw [hFG]
    linear_combination hGT
  calc S = (T * F) * S - X ^ (m + 1) * (T * E) * S := by rw [hT]; ring
    _ = T - X ^ (m + 1) * (T * E * S) := by
        rw [mul_assoc, hFS, mul_one]
        ring

/-- **The transfer.**  If `F = G + X^{m+1}E` and both are invertible, their logarithmic
derivatives agree in every degree below `m`. -/
theorem coeff_logDeriv_congr {F G S T E : A⟦X⟧} {m : ℕ}
    (hFG : F = G + X ^ (m + 1) * E) (hFS : F * S = 1) (hGT : G * T = 1)
    {k : ℕ} (hk : k < m) :
    coeff k (d⁄dX F * S) = coeff k (d⁄dX G * T) := by
  have hkill : ∀ Z : A⟦X⟧, coeff k (X ^ m * Z) = 0 := fun Z =>
    (X_pow_dvd_iff.mp (Dvd.intro Z rfl)) k hk
  have hdF : d⁄dX F = d⁄dX G + X ^ m * (((m : A⟦X⟧) + 1) * E + X * d⁄dX E) := by
    rw [hFG, map_add, Derivation.leibniz, derivative_pow]
    simp only [smul_eq_mul, Nat.add_sub_cancel, derivative_X, mul_one]
    push_cast
    ring
  rw [hdF, inv_sub_of_congr hFG hFS hGT]
  have hexp : (d⁄dX G + X ^ m * (((m : A⟦X⟧) + 1) * E + X * d⁄dX E))
        * (T - X ^ (m + 1) * (T * E * S))
      = d⁄dX G * T
        + X ^ m * ((((m : A⟦X⟧) + 1) * E + X * d⁄dX E) * T
            - X * (d⁄dX G * (T * E * S))
            - X ^ (m + 1) * ((((m : A⟦X⟧) + 1) * E + X * d⁄dX E) * (T * E * S))) := by
    ring
  rw [hexp, map_add, hkill, add_zero]

end Transfer

/-! ### The exact power sums (`eq:exact-power-sums`)

Assembling the three pieces.  `lem:reversed-inverse` says the reversed array agrees with
`p^{n+1}χ'` through degree `n`; `coeff_logDeriv_congr` carries that to the logarithmic
derivatives through degree `n-1`; Newton reads the left side as `-∑ρ^ℓ` and `logDeriv_mul`
splits the right side into `(n+1)` copies of the moment and one copy of `χ''/χ'`.  The bound
`ℓ ≤ n` is exactly the degree the congruence survives to. -/

section PowerSums

variable {A : Type*} [CommRing A]

/-- Logarithmic derivatives multiply the exponent on a power. -/
theorem logDeriv_pow {F S : A⟦X⟧} (hFS : F * S = 1) (k : ℕ) :
    d⁄dX (F ^ k) * S ^ k = k • (d⁄dX F * S) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk : (F ^ k) * (S ^ k) = 1 := by rw [← mul_pow, hFS, one_pow]
      rw [pow_succ, pow_succ, logDeriv_mul hk hFS, ih, succ_nsmul]

/-- A power series whose coefficients vanish through degree `m` is `X^{m+1}` times another. -/
theorem exists_eq_X_pow_mul {F : A⟦X⟧} {m : ℕ} (h : ∀ j ≤ m, coeff j F = 0) :
    ∃ E, F = X ^ (m + 1) * E := by
  have hdvd : (X : A⟦X⟧) ^ (m + 1) ∣ F :=
    X_pow_dvd_iff.mpr fun j (hj : j < m + 1) => h j (by omega)
  obtain ⟨E, hE⟩ := hdvd
  exact ⟨E, hE⟩

/-- **Paper §10 `thm:scalar-exact`, `eq:exact-power-sums`.**  For `1 ≤ ℓ ≤ n`,

    ∑_i ρ_i^ℓ  =  n · m_ℓ + γ_ℓ,
    m_ℓ = [w^{ℓ-1}](q' p),        γ_ℓ = m_ℓ - [w^{ℓ-1}](χ'' · (χ')⁻¹),

with `χ = Xq` the inverse of `h = Xu`, `p = q⁻¹` and `Y = (χ')⁻¹`.  The hypothesis `hQ` is the
reversed array in factored form: its `w^j` coefficient is `[t^n]h^{n-j}`, which is
`lem:reversed-inverse`'s first identity read off `pencil_geometric`, and it factors over the
`ρ_i`, which is `thm:odd-staircase`'s simple real zeros.  The constant `c = d₁^n` is carried
cleared, so `hc` is its invertibility.

The bound `ℓ ≤ n` is not an artifact: the congruence holds only through degree `n`, and
`coeff_logDeriv_congr` spends one order of it on the derivative. -/
theorem power_sum_eq {ι : Type*} {s : Finset ι} {ρ : ι → A}
    {u q p Y : A⟦X⟧} {c c' : A} {n : ℕ}
    (hc : c * c' = 1) (hqp : q * p = 1) (hY : d⁄dX (X * q) * Y = 1)
    (hQ : ∀ j ≤ n, coeff j (C c * ∏ i ∈ s, (1 - C (ρ i) * X)) = coeff n ((X * u) ^ (n - j)))
    (hinv : (X * u).subst (X * q) = X) [IsAddTorsionFree A]
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    ∑ i ∈ s, ρ i ^ ℓ
      = n * coeff (ℓ - 1) (d⁄dX q * p)
        + (coeff (ℓ - 1) (d⁄dX q * p) - coeff (ℓ - 1) (d⁄dX (d⁄dX (X * q)) * Y)) := by
  set Q : A⟦X⟧ := ∏ i ∈ s, (1 - C (ρ i) * X) with hQdef
  set F : A⟦X⟧ := C c * Q with hF
  set G : A⟦X⟧ := p ^ (n + 1) * d⁄dX (X * q) with hG
  -- the congruence, from `lem:reversed-inverse`
  obtain ⟨E, hE⟩ : ∃ E, F - G = X ^ (n + 1) * E := by
    refine exists_eq_X_pow_mul fun j hj => ?_
    rw [map_sub, hQ j hj, hG, coeff_pow_eq_coeff_reversed hqp hinv hj, sub_self]
  -- the two inverses
  have hS : F * (C c' * ∏ i ∈ s, geom (ρ i)) = 1 := by
    have hprod : Q * ∏ i ∈ s, geom (ρ i) = 1 := by
      rw [hQdef, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => one_sub_mul_geom (ρ i)
    calc F * (C c' * ∏ i ∈ s, geom (ρ i)) = (C c * C c') * (Q * ∏ i ∈ s, geom (ρ i)) := by
          rw [hF]; ring
      _ = 1 := by rw [hprod, ← map_mul, hc, map_one, mul_one]
  have hT : G * (q ^ (n + 1) * Y) = 1 := by
    have hpq : p ^ (n + 1) * q ^ (n + 1) = 1 := by
      rw [← mul_pow, mul_comm p q, hqp, one_pow]
    calc G * (q ^ (n + 1) * Y) = (p ^ (n + 1) * q ^ (n + 1)) * (d⁄dX (X * q) * Y) := by
          rw [hG]; ring
      _ = 1 := by rw [hpq, hY, mul_one]
  -- transfer
  have hkey := coeff_logDeriv_congr (E := E) (m := n)
    (by linear_combination hE) hS hT (k := ℓ - 1) (by omega)
  -- the left side is Newton's identity
  have hleft : coeff (ℓ - 1) (d⁄dX F * (C c' * ∏ i ∈ s, geom (ρ i))) = -∑ i ∈ s, ρ i ^ ℓ := by
    have hfac : d⁄dX F * (C c' * ∏ i ∈ s, geom (ρ i))
        = C (c * c') * (d⁄dX Q * ∏ i ∈ s, geom (ρ i)) := by
      rw [hF, Derivation.leibniz]
      simp only [smul_eq_mul, derivative_C, mul_zero, add_zero, map_mul]
      ring
    rw [hfac, hc, map_one, one_mul, hQdef, coeff_logDeriv_prod_one_sub s ρ hℓ1]
  -- the right side splits
  have hright : coeff (ℓ - 1) (d⁄dX G * (q ^ (n + 1) * Y))
      = -((n : A) + 1) * coeff (ℓ - 1) (d⁄dX q * p)
        + coeff (ℓ - 1) (d⁄dX (d⁄dX (X * q)) * Y) := by
    have hpq1 : p * q = 1 := by rw [mul_comm]; exact hqp
    have hpq : p ^ (n + 1) * q ^ (n + 1) = 1 := by rw [← mul_pow, hpq1, one_pow]
    have hqp' : d⁄dX p * q = -(d⁄dX q * p) := by
      have h1 : d⁄dX (q * p) = 0 := by rw [hqp]; simp
      rw [Derivation.leibniz] at h1
      simp only [smul_eq_mul] at h1
      linear_combination h1
    rw [hG, logDeriv_mul hpq hY, map_add, logDeriv_pow hpq1 (n + 1), map_nsmul, hqp',
      map_neg, nsmul_eq_mul]
    push_cast
    ring
  rw [hleft, hright] at hkey
  linear_combination -hkey

end PowerSums

/-! ### The bridge to the paper's symbol

`h = 1 - f` is `hSeries d`, and it has zero constant term, so it is `X u` with
`constantCoeff u = d₁`.  That is the `u` every result above is stated over. -/

section Bridge

variable {A : Type*} [CommRing A]

/-- **Paper §10 `sec:scalar`.**  The paper's `h = 1 - f` is `X u` with `u` of constant term `d₁`,
which is the shape the inversion results take.  Invertibility of `d₁` is then invertibility of
`constantCoeff u`, so `Shields.exists_compInverse` supplies `χ`. -/
theorem exists_hSeries_eq_X_mul (d : ℕ → A) :
    ∃ u : A⟦X⟧, hSeries d = X * u ∧ constantCoeff u = d 1 := by
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr (constantCoeff_hSeries d)
  refine ⟨u, hu, ?_⟩
  have h1 := coeff_one_hSeries d
  rw [hu] at h1
  rw [← coeff_zero_eq_constantCoeff_apply]
  simpa using h1

/-- **Non-vacuity.**  The hypotheses of `power_sum_eq` are simultaneously satisfiable: the
degenerate symbol `h(t) = t` is its own inverse, and the reversed array is the empty product.
This certifies consistency only — it fixes `∑ ρ^ℓ = 0` and both constants at `0`, so it is not a
witness that the identity has content.  A nontrivial instance, `h(t) = t/(1-t)` at `n = 2`, where
`ρ = -1` and `m_ℓ = (-1)^ℓ`, `γ_ℓ = -(-1)^ℓ`, is checked in
`../scripts/check_scalar_power_sums.py`. -/
theorem power_sum_eq_degenerate {A : Type*} [CommRing A] [IsAddTorsionFree A] (n : ℕ)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    ∑ _i ∈ (∅ : Finset ℕ), (0 : A) ^ ℓ
      = n * coeff (ℓ - 1) (d⁄dX (1 : A⟦X⟧) * 1)
        + (coeff (ℓ - 1) (d⁄dX (1 : A⟦X⟧) * 1)
            - coeff (ℓ - 1) (d⁄dX (d⁄dX (X * (1 : A⟦X⟧))) * 1)) := by
  refine power_sum_eq (u := 1) (Y := 1) (c := 1) (c' := 1) (ρ := fun _ => 0)
    (by ring) (by ring) (by simp) (fun j _ => ?_) (by simp) hℓ1 hℓn
  simp only [Finset.prod_empty, mul_one, map_one]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  · rw [coeff_one, ite_eq_right (by omega), coeff_X_pow, ite_eq_right (by omega)]

end Bridge

/-! ### Axiom footprint -/

/-- info: 'ExtSinc.coeff_pow_eq_coeff_reversed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_pow_eq_coeff_reversed

/-- info: 'ExtSinc.coeff_logDeriv_q_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_logDeriv_q_eq

/-- info: 'ExtSinc.coeff_logDeriv_prod_one_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_logDeriv_prod_one_sub

/-- info: 'ExtSinc.coeff_logDeriv_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_logDeriv_congr

/-- info: 'ExtSinc.power_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms power_sum_eq

/-- info: 'ExtSinc.power_sum_eq_degenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms power_sum_eq_degenerate

/-- info: 'ExtSinc.derivative_intOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms derivative_intOf

/-- info: 'ExtSinc.exists_hSeries_eq_X_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_hSeries_eq_X_mul


end ExtSinc
