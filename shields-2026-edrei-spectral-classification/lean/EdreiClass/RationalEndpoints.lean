/-
# `thm:rational-orders`: the endpoint factorization at every rank below the cutoff

Formalizes `shields-2026-edrei-spectral-classification.tex`,
`subsec:rational-orders`: `thm:rational-orders` and its display
`eq:rational-factor`, proved in Appendix B as `prop:app-endpoint-orders`,
`prop:app-order-one` and `eq:app-full-factor`.

`eq:rational-factor` reads, for `n ≥ k` and `k ≤ R = max(a,b)`,

  `𝒟_{n,k}(p) = p^{k+δ₀(n,k)} (1-p)^{δ₁(n,k)} 𝒟̂_{n,k}(p)`,
  `𝒟̂_{n,k}(0) 𝒟̂_{n,k}(1) ≠ 0`,

with only one excess exponent able to be nonzero.  `δ₀` and `δ₁` are the
definitions `eq:delta0` and `eq:delta1`, which `Packing` carries.

The two strata are proved separately upstream and neither of them alone is the
theorem.

* `RationalFactor.staircasePoly_factor` is the numerator-dominant half, `b ≤ a`
  and `k ≤ a = R`, at every parity.
* `RationalFactor.staircasePoly_factor_dual` is the denominator-dominant half,
  but it carries `eq:D-duality` as a hypothesis; `RationalFactor.duality_of_coeff`
  over `HEInvolution.coeff_pencilInv_duality` discharges it from the two
  symbols alone.

`staircasePoly_factor_uncond` is the two together under the single hypothesis
`k ≤ max a b` the theorem states, and `rational_orders` adds the exclusivity of
the last sentence and the nonnegativity that makes the `Int.toNat` in the
exponents faithful.  `candMinor_rational_factor` is the same identity in the
`eq:candD` coordinates the paper writes `𝒟_{n,k}(p)` in, and
`rootMultiplicity_zero`, `rootMultiplicity_one` are the two valuations
`prop:app-endpoint-orders` and `prop:app-order-one` state as `ord`.

What is new here is only the assembly.  `RationalSigns.exists_residual_at`
already reaches both strata, but through the *sign* refinement, which needs `k`
odd and `k < R`; `eq:rational-factor` needs neither, and the even ranks and the
terminal rank `k = R` are exactly where `prop:app-even-positive` and
`thm:terminal-rank` consume it.

`eq:rational-cutoff`, the theorem's second display, is `TerminalCutoff`.

Re-derived independently of the Lean in
`../../zero-reconstruction-edrei/scripts/check_rational_factor.py`: the
factorization by exact division over `ℚ` at both strata, both parities and
`k = R`, with the exponents shown to be the exact multiplicities and not merely
lower bounds; the exclusivity; the cutoff on both sides of `k = R`; and the
order shift of `eq:D-duality`.

Sorry-free.
-/
import EdreiClass.RationalSigns

open scoped BigOperators

namespace EdreiClass

namespace RationalEndpoints

/-! ## Nonnegativity of the two excess exponents

`eq:delta0` is a sum of `ℤ`-valued ceilings whose numerators genuinely go
negative — at `a = 2`, `b = 0`, `k = 1`, `n = 1` the numerator is `-1` — so that
the shift carrying `eq:app-order-raw` to `eq:app-order-delta` holds with no sign
hypothesis.  On the staircase domain the sum is nonnegative all the same, which
is what lets the exponents be read as `ℕ` through `Int.toNat`. -/

section Nonneg

/-- A ceiling over `ℤ` is nonnegative once its numerator exceeds `-r`. -/
theorem ceilDivInt_nonneg {x r : ℤ} (hr : 0 < r) (hx : -r < x) :
    0 ≤ Packing.ceilDivInt x r := by
  have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hlt : (-1 : ℚ) < (x : ℚ) / (r : ℚ) := by
    rw [lt_div_iff₀ hrQ]
    have hxQ : ((-r : ℤ) : ℚ) < (x : ℚ) := by exact_mod_cast hx
    push_cast at hxQ
    linarith
  have hc : (-1 : ℤ) < ⌈(x : ℚ) / (r : ℚ)⌉ := Int.lt_ceil.2 (by push_cast; exact hlt)
  unfold Packing.ceilDivInt
  omega

/-- **`eq:delta0` is nonnegative on the staircase domain.**  Every ceiling of
`eq:delta0` has argument `n - a - j + 1 > -(a-b)` once `k ≤ n`: the worst index
`j = k - b` would need `n ≤ k - 1`.  Unconditional in `a` and `b`, where
`RationalSturm.delta1_nonneg` asks for a strict inequality at the rank. -/
theorem delta0_nonneg (n k a b : ℕ) (hkn : k ≤ n) : 0 ≤ Packing.delta0 n k a b := by
  rw [Packing.delta0]
  split
  · rename_i h
    obtain ⟨hba, hbk⟩ := h
    refine Finset.sum_nonneg fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    refine ceilDivInt_nonneg (by omega) ?_
    have hjk : (j : ℤ) ≤ (k : ℤ) - b := by
      have : j ≤ k - b := hj.2
      omega
    have hkZ : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hkn
    omega
  · exact le_rfl

/-- The transposed reading of `delta0_nonneg`. -/
theorem delta1_nonneg (n k a b : ℕ) (hkn : k ≤ n) : 0 ≤ Packing.delta1 n k a b := by
  have h := delta0_nonneg n k b a hkn
  rwa [Packing.delta0] at h

end Nonneg

/-! ## `eq:rational-factor` -/

section Factor

/-- **`eq:rational-factor`.**  For a finite rational symbol `eq:rational-f` with
positive alphabets, every `n ≥ k` and every rank `k ≤ R = max(a,b)`, the
staircase polynomial carries exactly the two structural endpoint factors
`eq:delta0` and `eq:delta1` predict, and the residual vanishes at neither
endpoint.

No parity is assumed and the terminal rank `k = R` is included, which is what
separates this from `RationalSigns.exists_residual_at`: that statement refines
the two nonvanishings into signs, and the sign of `𝒟̂_{n,k}(0)` is read off a
leading coefficient that is a fixed-sign sum only at odd `k`.

The proof is the case split of the appendix.  On `b ≤ a` it is
`prop:app-endpoint-orders` at `p = 0` against `thm:hook` at `p = 1`,
`RationalFactor.staircasePoly_factor`.  On `a < b` it is `prop:app-order-one`:
the dual symbol exchanges `a` and `b`, so `eq:D-duality` carries the `p = 0`
factorization of the dual to the `p = 1` factorization here, and the duality is
supplied rather than assumed. -/
theorem staircasePoly_factor_uncond {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd' : ∀ j, d' j = superHom a b j α β)
    {n k : ℕ} (hkn : k ≤ n) (hkR : k ≤ max a b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    ∃ Q : Polynomial ℝ,
      staircasePoly d k n = Polynomial.X ^ (k + (Packing.delta0 n k a b).toNat)
          * ((1 : Polynomial ℝ) - Polynomial.X) ^ (Packing.delta1 n k a b).toNat * Q
        ∧ Q.eval 0 ≠ 0 ∧ Q.eval 1 ≠ 0 := by
  have hd0 : d 0 = 1 := by rw [hd 0, superHom_zero]
  have hd0' : d' 0 = 1 := by rw [hd' 0, superHom_zero]
  by_cases hba : b ≤ a
  · have hka : k ≤ a := by
      rw [max_eq_left hba] at hkR
      exact hkR
    exact RationalFactor.staircasePoly_factor hd hd0 (Lk := n) (L := n + k) rfl hkn le_rfl
      hba hka hβ hα
  · have hab : a ≤ b := by omega
    have hkb : k ≤ b := by
      rw [max_eq_right hab] at hkR
      exact hkR
    have hdual := RationalFactor.duality_of_coeff d d' hkn
      fun m hm => HEInvolution.coeff_pencilInv_duality hd hd' hm
    exact RationalFactor.staircasePoly_factor_dual hd' hd0' (Lk := n) (L := n + k) rfl hkn
      le_rfl hab hkb hβ hα hdual

/-- **`thm:rational-orders`, first display, with its last sentence.**  The
factorization `eq:rational-factor`, the nonvanishing of the residual at both
endpoints, the exclusivity of the two excess exponents, and their nonnegativity,
which is what makes the `Int.toNat` in the exponents lossless. -/
theorem rational_orders {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd' : ∀ j, d' j = superHom a b j α β)
    {n k : ℕ} (hkn : k ≤ n) (hkR : k ≤ max a b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    ∃ Q : Polynomial ℝ,
      staircasePoly d k n = Polynomial.X ^ (k + (Packing.delta0 n k a b).toNat)
          * ((1 : Polynomial ℝ) - Polynomial.X) ^ (Packing.delta1 n k a b).toNat * Q
        ∧ Q.eval 0 ≠ 0 ∧ Q.eval 1 ≠ 0
        ∧ (Packing.delta0 n k a b = 0 ∨ Packing.delta1 n k a b = 0)
        ∧ 0 ≤ Packing.delta0 n k a b ∧ 0 ≤ Packing.delta1 n k a b := by
  obtain ⟨Q, hQ, h0, h1⟩ := staircasePoly_factor_uncond hd hd' hkn hkR hβ hα
  exact ⟨Q, hQ, h0, h1, Packing.delta0_delta1_exclusive n k a b,
    delta0_nonneg n k a b hkn, delta1_nonneg n k a b hkn⟩

/-- **`eq:rational-factor` in the `eq:candD` coordinates.**  The paper writes the
identity for the determinant `𝒟_{n,k}(p)` itself; `staircasePoly` is that
determinant read as a polynomial. -/
theorem candMinor_rational_factor {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd' : ∀ j, d' j = superHom a b j α β)
    {n k : ℕ} (hkn : k ≤ n) (hkR : k ≤ max a b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    ∃ Q : Polynomial ℝ,
      (∀ p : ℝ, candMinor p d k n
          = p ^ (k + (Packing.delta0 n k a b).toNat)
            * (1 - p) ^ (Packing.delta1 n k a b).toNat * Q.eval p)
        ∧ Q.eval 0 ≠ 0 ∧ Q.eval 1 ≠ 0 := by
  have hd0 : d 0 = 1 := by rw [hd 0, superHom_zero]
  obtain ⟨Q, hQ, h0, h1⟩ := staircasePoly_factor_uncond hd hd' hkn hkR hβ hα
  refine ⟨Q, fun p => ?_, h0, h1⟩
  rw [← RationalSturm.eval_staircasePoly_eq_candMinor d k n hd0, hQ]
  simp

end Factor

/-! ## The two valuations

`prop:app-endpoint-orders` and `prop:app-order-one` state the content of
`eq:rational-factor` as orders of vanishing.  Over `ℝ` that is
`Polynomial.rootMultiplicity`. -/

section Order

/-- `(1-X)^e` has a zero of order exactly `e` at `1`.  The reflected linear
factor differs from `X - 1` by the unit `(-1)^e`. -/
theorem rootMultiplicity_one_sub_X_pow (e : ℕ) :
    (((1 : Polynomial ℝ) - Polynomial.X) ^ e).rootMultiplicity 1 = e := by
  have hrw : ((1 : Polynomial ℝ) - Polynomial.X) ^ e
      = Polynomial.C ((-1 : ℝ) ^ e) * (Polynomial.X - Polynomial.C 1) ^ e := by
    rw [Polynomial.C_pow, ← mul_pow]
    congr 1
    rw [Polynomial.C_neg, Polynomial.C_1]
    ring
  have hc : ((-1 : ℝ) ^ e) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hne : Polynomial.C ((-1 : ℝ) ^ e) * (Polynomial.X - Polynomial.C 1) ^ e ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 1))
  rw [hrw, Polynomial.rootMultiplicity_mul hne,
    Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, hc]),
    Polynomial.rootMultiplicity_X_sub_C_pow, Nat.zero_add]

/-- The order of a factorization `eq:app-full-factor` at `p = 0`. -/
theorem rootMultiplicity_zero_of_factor {P Q : Polynomial ℝ} {e0 e1 : ℕ}
    (hfac : P = Polynomial.X ^ e0 * ((1 : Polynomial ℝ) - Polynomial.X) ^ e1 * Q)
    (h0 : Q.eval 0 ≠ 0) : P.rootMultiplicity 0 = e0 := by
  have hQ : Q ≠ 0 := fun hz => h0 (by rw [hz, Polynomial.eval_zero])
  have hrest : ((1 : Polynomial ℝ) - Polynomial.X) ^ e1 * Q ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ fun hz => ?_) hQ
    have := congrArg (Polynomial.eval (0 : ℝ)) hz
    simp at this
  have hroot : ¬ (((1 : Polynomial ℝ) - Polynomial.X) ^ e1 * Q).IsRoot 0 := by
    simpa [Polynomial.IsRoot] using h0
  have hX : (Polynomial.X : Polynomial ℝ) = Polynomial.X - Polynomial.C 0 := by simp
  rw [hfac, mul_assoc,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hrest),
    Polynomial.rootMultiplicity_eq_zero hroot, Nat.add_zero, hX,
    Polynomial.rootMultiplicity_X_sub_C_pow]

/-- The order of a factorization `eq:app-full-factor` at `p = 1`. -/
theorem rootMultiplicity_one_of_factor {P Q : Polynomial ℝ} {e0 e1 : ℕ}
    (hfac : P = Polynomial.X ^ e0 * ((1 : Polynomial ℝ) - Polynomial.X) ^ e1 * Q)
    (h1 : Q.eval 1 ≠ 0) : P.rootMultiplicity 1 = e1 := by
  have hQ : Q ≠ 0 := fun hz => h1 (by rw [hz, Polynomial.eval_zero])
  have hfac' : P = ((1 : Polynomial ℝ) - Polynomial.X) ^ e1 * (Polynomial.X ^ e0 * Q) := by
    rw [hfac]; ring
  have hrest : (Polynomial.X : Polynomial ℝ) ^ e0 * Q ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hQ
  have hone : ((1 : Polynomial ℝ) - Polynomial.X) ^ e1 ≠ 0 := by
    refine pow_ne_zero _ fun hz => ?_
    have := congrArg (Polynomial.eval (0 : ℝ)) hz
    simp at this
  have hroot : ¬ ((Polynomial.X : Polynomial ℝ) ^ e0 * Q).IsRoot 1 := by
    simpa [Polynomial.IsRoot] using h1
  rw [hfac', Polynomial.rootMultiplicity_mul (mul_ne_zero hone hrest),
    Polynomial.rootMultiplicity_eq_zero hroot, Nat.add_zero,
    rootMultiplicity_one_sub_X_pow]

/-- **`prop:app-endpoint-orders`, `eq:app-order-delta`.**  The order of vanishing
of `𝒟_{n,k}` at `p = 0` is `k + δ₀(n,k)`. -/
theorem rootMultiplicity_zero {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd' : ∀ j, d' j = superHom a b j α β)
    {n k : ℕ} (hkn : k ≤ n) (hkR : k ≤ max a b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    (staircasePoly d k n).rootMultiplicity 0 = k + (Packing.delta0 n k a b).toNat := by
  obtain ⟨Q, hQ, h0, -⟩ := staircasePoly_factor_uncond hd hd' hkn hkR hβ hα
  exact rootMultiplicity_zero_of_factor hQ h0

/-- **`prop:app-order-one`, `eq:app-order-one`.**  The order of vanishing of
`𝒟_{n,k}` at `p = 1` is `δ₁(n,k)`. -/
theorem rootMultiplicity_one {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd' : ∀ j, d' j = superHom a b j α β)
    {n k : ℕ} (hkn : k ≤ n) (hkR : k ≤ max a b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    (staircasePoly d k n).rootMultiplicity 1 = (Packing.delta1 n k a b).toNat := by
  obtain ⟨Q, hQ, -, h1⟩ := staircasePoly_factor_uncond hd hd' hkn hkR hβ hα
  exact rootMultiplicity_one_of_factor hQ h1

end Order

/-! ## Axiom footprint -/

section AxiomGuards

/-- info: 'EdreiClass.RationalEndpoints.delta0_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms delta0_nonneg

/-- info: 'EdreiClass.RationalEndpoints.staircasePoly_factor_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircasePoly_factor_uncond

/-- info: 'EdreiClass.RationalEndpoints.rational_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rational_orders

/-- info: 'EdreiClass.RationalEndpoints.candMinor_rational_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms candMinor_rational_factor

/-- info: 'EdreiClass.RationalEndpoints.rootMultiplicity_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rootMultiplicity_zero

/-- info: 'EdreiClass.RationalEndpoints.rootMultiplicity_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rootMultiplicity_one

end AxiomGuards

end RationalEndpoints

end EdreiClass
