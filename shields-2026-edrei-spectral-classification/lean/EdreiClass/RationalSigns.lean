/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.HEInvolution

/-!
# The residual endpoint signs and the residual degree

Formalizes `shields-2026-edrei-spectral-classification.tex`, §10 «Rational hook
compactification» (`sec:rational`, `thm:rational-sturm`, `eq:rational-factor`)
and Appendix B «Rational endpoint-order combinatorics»
(`app:rational-combinatorics`, `prop:app-order-one`, `prop:app-residual-degree`).

`EdreiClass.RationalFactor` and `EdreiClass.HEInvolution` prove
`eq:rational-factor` on both strata, and the two residual endpoint signs on
`b ≤ a` only.  This module supplies the two missing sides — the signs on `a < b`
and the residual degree on both strata — so that four of the nine fields of
`RationalSturm.IsRationalStaircase` are discharged for a concrete rational
symbol rather than assumed.

* **The signs on `a < b`,** `staircasePoly_factor_signs_denomDominant`.  The
  dual transport of `RationalFactor.factor_of_duality` carries the
  factorization and the endpoint non-vanishing; the signs follow from the same
  duality once the exponents are counted.  Reflection exchanges the two residual
  values, `𝒟̂(0)` reading off the dual's `𝒟̂(1)` and conversely, and multiplies
  by the constant `(-1)^{k(n+1)}` of `lem:scalar-duality`.  Two facts close the
  bookkeeping: `δ₀(n,k,a,b) = 0` on this stratum, so the dual's own signs are
  `𝒟̂^∨(1) > 0` and `(-1)^{m} 𝒟̂^∨(0) > 0`; and `δ₁ + m = n - k`
  (`RationalSturm.delta1_add_residualDegree`), which with `k` odd makes
  `δ₁ + m + k(n+1)` even.  Both target signs therefore reduce to the single
  parity identity `neg_one_pow_dual_cancel`.

* **The degree,** `natDegree_staircasePoly`.  `prop:app-residual-degree` gets
  `deg 𝒟_{n,k} = n` by perturbing the symbol to `e^{εz}D(z)`, reading the strict
  hierarchy at `ε > 0`, and arguing that a coefficientwise limit with roots
  confined to `[0,1]` cannot lose its leading degree.  That route needs a
  compactness argument about root loci.  The leading coefficient is available
  directly from `eq:app-Laplace` instead: the basis polynomial
  `p^{|I_C|}(1-p)^{|C|}` has degree exactly `n` with leading coefficient
  `(-1)^{|C|}`, so

  `[p^n] 𝒟_{n,k} = ∑_C (-1)^{(k+1)|C|} Δ_C`,

  which at **odd** `k` is `∑_C Δ_C`, a sum of the nonnegative amplitudes of
  `lem:app-Laplace`.  It vanishes only if every amplitude does, and then
  `𝒟_{n,k}` vanishes identically.  So `deg 𝒟_{n,k} = n` for every odd `k` and
  every nonzero `𝒟_{n,k}`, with no perturbation and no limit — and with no
  hypothesis `k < R`.  `RationalOrders.residualDeg_eq_natDegree` then turns the
  factorization into `eq:app-residual-degree`.

* **Four fields, discharged,** `exists_residual_family`: at every odd
  `k < R = max a b`, for a rational symbol `eq:rational-f` with positive
  alphabets, there is a residual family satisfying `factor`, `degree`,
  `sign_zero` and `sign_one` of `RationalSturm.IsRationalStaircase` at every
  `n ≥ k`, on **both** strata.  `isRationalStaircase_of_symbol` assembles the
  structure: `odd_rank`, `rank_lt` and `toda` come free, so the only fields left
  in the type are `even_lo` and `even_hi`, which are `prop:app-even-positive`
  and rest on the hook minor `Hook` records as open.

Conventions are re-derived independently of the Lean in
`scripts/verify_rational_signs_dual.py`: `eq:D-duality` in cleared form with the
constant of `lem:scalar-duality`, `δ₀ = 0` and `δ₁ + m = n - k` on `a < b`, the
two residual signs there, `deg 𝒟_{n,k} = n` and `deg 𝒟̂_{n,k} = m_{n,k}` on both
strata, and the identification of the leading coefficient at odd `k` with the
total Laplace amplitude.

Sorry-free.
-/

open scoped BigOperators

namespace EdreiClass

namespace RationalSigns

/-! ## Two arithmetic facts

The residual degree `eq:residual-degree` sees the two degrees symmetrically,
because `eq:delta0` and `eq:delta1` are exchanged by the swap and their sum is
not.  And on the denominator-dominant stratum the sign the reflection introduces
is canceled by the residual degree, which is the whole of the sign bookkeeping
below.
-/

/-- `eq:residual-degree` is symmetric in the two degrees: the swap exchanges
`eq:delta0` with `eq:delta1` and leaves their sum alone. -/
theorem residualDegreeInt_swap (n k a b : ℕ) :
    RationalSturm.residualDegreeInt n k b a = RationalSturm.residualDegreeInt n k a b := by
  simp only [RationalSturm.residualDegreeInt, RationalSturm.delta1_eq_delta0_swap]
  ring

/-- `eq:residual-degree` as a natural number is symmetric in the two degrees. -/
theorem residualDegree_swap (n k a b : ℕ) :
    RationalSturm.residualDegree n k b a = RationalSturm.residualDegree n k a b := by
  rw [RationalSturm.residualDegree, RationalSturm.residualDegree, residualDegreeInt_swap]

/-- **The parity identity behind the dual signs.**  At odd `k` the sign
`(-1)^{k(n+1)}` of `lem:scalar-duality` is canceled by `(-1)^{n-k}`, which is
what `δ₁ + m_{n,k}` equals on the denominator-dominant stratum. -/
theorem neg_one_pow_dual_cancel {k n s : ℕ} (hk : Odd k) (hs : s + k = n) :
    (-1 : ℝ) ^ s * (-1 : ℝ) ^ (k * (n + 1)) = 1 := by
  have heven : Even (s + k * (n + 1)) := by
    rw [Nat.even_iff]
    have h1 : k % 2 = 1 := Nat.odd_iff.mp hk
    have h2 : k * (n + 1) % 2 = k % 2 * ((n + 1) % 2) % 2 := Nat.mul_mod k (n + 1) 2
    rw [h1, one_mul] at h2
    omega
  rw [← pow_add, heven.neg_one_pow]

/-! ## `prop:app-order-one`: the two residual signs on `a < b`

`RationalFactor.staircasePoly_factor_dual` moves `eq:app-full-factor` across
`eq:D-duality` and stops at the endpoint non-vanishing.  The same reflection
moves the signs: `𝒟̂_{n,k}(0)` is the dual residual read at `1`, times the
constant of `lem:scalar-duality`, and conversely.
-/

/-- **`eq:rational-factor` with the residual endpoint signs on the
denominator-dominant stratum.**  For a finite rational symbol `eq:rational-f`
with `a < b` and odd rank `k < b = R`, the staircase polynomial factors as
`eq:app-full-factor` and its residual carries the two signs `thm:rational-sturm`
runs on — the same two statements `RationalFactor.staircasePoly_factor_signs`
proves on `b ≤ a`.  Nothing is assumed beyond positivity of the two alphabets. -/
theorem staircasePoly_factor_signs_denomDominant {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd' : ∀ j, d' j = superHom a b j α β)
    {n k L Lk : ℕ} (hL : Lk + k = L) (hkn : k ≤ n) (hnL : n ≤ Lk) (hab : a < b) (hkb : k < b)
    (hk : Odd k) (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    ∃ Q : Polynomial ℝ,
      staircasePoly d k n = Polynomial.X ^ (k + (Packing.delta0 n k a b).toNat)
          * ((1 : Polynomial ℝ) - Polynomial.X) ^ (Packing.delta1 n k a b).toNat * Q
        ∧ 0 < (-1 : ℝ) ^ ((Packing.delta1 n k a b).toNat
            + RationalSturm.residualDegree n k a b) * Q.eval 0
        ∧ 0 < (-1 : ℝ) ^ (Packing.delta1 n k a b).toNat * Q.eval 1 := by
  have hd0' : d' 0 = 1 := by rw [hd' 0, superHom_zero]
  have hkR : k < max a b := by omega
  have hδ0 : Packing.delta0 n k a b = 0 := by rw [Packing.delta0, ite_eq_right (by omega)]
  have hswap0 : Packing.delta1 n k b a = Packing.delta0 n k a b := rfl
  have hswap1 : Packing.delta0 n k b a = Packing.delta1 n k a b := rfl
  obtain ⟨Q', hQ', hs0', hs1'⟩ :=
    RationalFactor.staircasePoly_factor_signs hd' hd0' hL hkn hnL hab.le hkb.le hk hα hβ
  rw [hswap0, hswap1, hδ0, Int.toNat_zero] at hQ'
  rw [hswap0, hδ0, Int.toNat_zero, Nat.zero_add, residualDegree_swap] at hs0'
  rw [hswap0, hδ0, Int.toNat_zero, pow_zero, one_mul] at hs1'
  have hdual := RationalFactor.duality_of_coeff d d' hkn
    fun m hm => HEInvolution.coeff_pencilInv_duality hd hd' hm
  have hcancel : (-1 : ℝ) ^ ((Packing.delta1 n k a b).toNat
      + RationalSturm.residualDegree n k a b) * (-1 : ℝ) ^ (k * (n + 1)) = 1 := by
    refine neg_one_pow_dual_cancel hk ?_
    have h := RationalSturm.delta1_add_residualDegree n k a b hab hkR hkn
    omega
  have heval0 : (Polynomial.C ((-1 : ℝ) ^ (k * (n + 1))) * reflectHom Q').eval 0
      = (-1 : ℝ) ^ (k * (n + 1)) * Q'.eval 1 := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_reflectHom]
    norm_num
  have heval1 : (Polynomial.C ((-1 : ℝ) ^ (k * (n + 1))) * reflectHom Q').eval 1
      = (-1 : ℝ) ^ (k * (n + 1)) * Q'.eval 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_reflectHom]
    norm_num
  refine ⟨Polynomial.C ((-1 : ℝ) ^ (k * (n + 1))) * reflectHom Q', ?_, ?_, ?_⟩
  · rw [hδ0, Int.toNat_zero]
    exact RationalFactor.factor_of_duality hdual hQ'
  · rw [heval0, ← mul_assoc, hcancel, one_mul]
    exact hs1'
  · rw [heval1]
    have hsq : (-1 : ℝ) ^ RationalSturm.residualDegree n k a b
        * (-1 : ℝ) ^ RationalSturm.residualDegree n k a b = 1 := by
      rw [← pow_add]
      exact (Even.add_self _).neg_one_pow
    have hprod : (0 : ℝ) < ((-1 : ℝ) ^ ((Packing.delta1 n k a b).toNat
        + RationalSturm.residualDegree n k a b) * (-1 : ℝ) ^ (k * (n + 1)))
        * ((-1 : ℝ) ^ RationalSturm.residualDegree n k a b * Q'.eval 0) := by
      rw [hcancel, one_mul]
      exact hs0'
    have hrw : ((-1 : ℝ) ^ ((Packing.delta1 n k a b).toNat
        + RationalSturm.residualDegree n k a b) * (-1 : ℝ) ^ (k * (n + 1)))
        * ((-1 : ℝ) ^ RationalSturm.residualDegree n k a b * Q'.eval 0)
        = (-1 : ℝ) ^ (Packing.delta1 n k a b).toNat
          * ((-1 : ℝ) ^ (k * (n + 1)) * Q'.eval 0) := by
      linear_combination ((-1 : ℝ) ^ (Packing.delta1 n k a b).toNat
        * (-1 : ℝ) ^ (k * (n + 1)) * Q'.eval 0) * hsq
    rwa [hrw] at hprod

/-! ## `prop:app-residual-degree`: the total degree from `eq:app-Laplace`

The basis polynomial `p^i(1-p)^{n-i}` of `eq:app-Laplace` has degree exactly `n`
with leading coefficient `(-1)^{n-i}`.  At odd `k` that sign cancels the Laplace
sign `(-1)^{k(n-i)}` exactly, so the leading coefficient of `𝒟_{n,k}` is the
total amplitude — nonnegative term by term, and zero only when the determinant
vanishes identically.
-/

/-- The top coefficient of `(1-p)^m`. -/
theorem coeff_one_sub_X_pow_self (m : ℕ) :
    (((1 : Polynomial ℝ) - Polynomial.X) ^ m).coeff m = (-1 : ℝ) ^ m := by
  have hmon : ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ m).Monic :=
    (Polynomial.monic_X_sub_C (1 : ℝ)).pow m
  have hdeg : ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ m).natDegree = m := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hc : ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ m).coeff m = 1 := by
    have h := hmon.coeff_natDegree
    rwa [hdeg] at h
  have h : ((1 : Polynomial ℝ) - Polynomial.X) ^ m
      = Polynomial.C ((-1 : ℝ) ^ m) * (Polynomial.X - Polynomial.C 1) ^ m := by
    rw [Polynomial.C_pow, ← mul_pow]
    congr 1
    rw [Polynomial.C_neg, Polynomial.C_1]
    ring
  rw [h, Polynomial.coeff_C_mul, hc, mul_one]

/-- At its own total degree the basis polynomial of `eq:app-Laplace` has
coefficient `(-1)^{|C|}`. -/
theorem coeff_basis_top (i m : ℕ) :
    ((Polynomial.X ^ i * (1 - Polynomial.X) ^ m : Polynomial ℝ)).coeff (i + m)
      = (-1 : ℝ) ^ m := by
  rw [mul_comm (Polynomial.X ^ i : Polynomial ℝ), show i + m = m + i from Nat.add_comm i m,
    Polynomial.coeff_mul_X_pow, coeff_one_sub_X_pow_self]

/-- No term of `eq:app-Laplace` exceeds degree `n`. -/
theorem natDegree_staircasePoly_le (d : ℕ → ℝ) (k n : ℕ) (hd0 : d 0 = 1) :
    (staircasePoly d k n).natDegree ≤ n := by
  rw [RationalFactor.staircasePoly_eq_sum d k n hd0]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun st _ => ?_
  have hcard : st.1.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ st.1)
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X, Polynomial.natDegree_pow,
    natDegree_one_sub_X, mul_one, mul_one]
  omega

/-- **The leading coefficient of `eq:app-Laplace` at odd rank.**  The Laplace
sign `(-1)^{k|C|}` and the leading coefficient `(-1)^{|C|}` of the basis
polynomial cancel exactly when `k` is odd, so the coefficient of `p^n` in
`𝒟_{n,k}` is the total amplitude of `eq:app-DeltaC`. -/
theorem coeff_staircasePoly_top {d : ℕ → ℝ} {k n : ℕ} (hd0 : d 0 = 1) (hk : Odd k) :
    (staircasePoly d k n).coeff n
      = ∑ st : Finset (Fin n) × Finset (Fin n), RationalOrders.amp d k n st.1 st.2 := by
  rw [RationalFactor.staircasePoly_eq_sum d k n hd0, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun st _ => ?_
  have hcard : st.1.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ st.1)
  have hb : ((Polynomial.X ^ st.1.card * (1 - Polynomial.X) ^ (n - st.1.card)
      : Polynomial ℝ)).coeff n = (-1 : ℝ) ^ (n - st.1.card) := by
    have h := coeff_basis_top st.1.card (n - st.1.card)
    rwa [show st.1.card + (n - st.1.card) = n by omega] at h
  have hone : (-1 : ℝ) ^ (k * (n - st.1.card)) * (-1 : ℝ) ^ (n - st.1.card) = 1 := by
    rw [← pow_add]
    refine Even.neg_one_pow ?_
    rw [Nat.even_iff]
    have h1 : k % 2 = 1 := Nat.odd_iff.mp hk
    have h2 : k * (n - st.1.card) % 2 = k % 2 * ((n - st.1.card) % 2) % 2 :=
      Nat.mul_mod k (n - st.1.card) 2
    rw [h1, one_mul] at h2
    omega
  rw [Polynomial.coeff_C_mul, hb]
  calc (-1 : ℝ) ^ (k * (n - st.1.card)) * RationalOrders.amp d k n st.1 st.2
        * (-1 : ℝ) ^ (n - st.1.card)
      = ((-1 : ℝ) ^ (k * (n - st.1.card)) * (-1 : ℝ) ^ (n - st.1.card))
        * RationalOrders.amp d k n st.1 st.2 := by ring
    _ = RationalOrders.amp d k n st.1 st.2 := by rw [hone, one_mul]

/-- **`prop:app-residual-degree`, the total degree.**  At odd rank a nonzero
`𝒟_{n,k}` has degree exactly `n`.  The paper obtains this by perturbing the
symbol and passing to a coefficientwise limit with bounded roots; here it is the
leading coefficient of `eq:app-Laplace` read directly, which is a sum of the
nonnegative amplitudes of `lem:app-Laplace` and so vanishes only when every
amplitude does — that is, only when `𝒟_{n,k}` vanishes identically.  The rank is
not required to be below `R`. -/
theorem natDegree_staircasePoly {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd0 : d 0 = 1) {n k L Lk : ℕ} (hL : Lk + k = L)
    (hkn : k ≤ n) (hnL : n ≤ Lk) (hk : Odd k) (hβ : ∀ i, i < b → 0 ≤ β i)
    (hα : ∀ i, i < a → 0 ≤ α i) (hne : staircasePoly d k n ≠ 0) :
    (staircasePoly d k n).natDegree = n := by
  refine le_antisymm (natDegree_staircasePoly_le d k n hd0) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_staircasePoly_top hd0 hk]
  intro hzero
  refine hne ?_
  have hnn : ∀ st : Finset (Fin n) × Finset (Fin n),
      0 ≤ RationalOrders.amp d k n st.1 st.2 :=
    fun st => RationalFactor.amp_nonneg hd hL hkn hnL hβ hα st.1 st.2
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun st _ => hnn st).mp hzero
  rw [RationalFactor.staircasePoly_eq_sum d k n hd0]
  refine Finset.sum_eq_zero fun st hst => ?_
  rw [hall st hst, mul_zero, map_zero, zero_mul]

/-- **`eq:app-residual-degree`.**  Once the total degree is `n` and the two
excess exponents of `eq:delta0` and `eq:delta1` are nonnegative, the residual of
`eq:app-full-factor` has degree `m_{n,k}`.  This is
`RationalOrders.residualDeg_eq_natDegree` in the `(1-p)` normalization the
factorization is stated in. -/
theorem natDegree_residual_of_factor {P Q : Polynomial ℝ} {n k a b : ℕ}
    (hfac : P = Polynomial.X ^ (k + (Packing.delta0 n k a b).toNat)
      * ((1 : Polynomial ℝ) - Polynomial.X) ^ (Packing.delta1 n k a b).toNat * Q)
    (hQ : Q ≠ 0) (hdeg : P.natDegree = n)
    (h0 : 0 ≤ Packing.delta0 n k a b) (h1 : 0 ≤ Packing.delta1 n k a b) :
    Q.natDegree = RationalSturm.residualDegree n k a b := by
  set e1 : ℕ := (Packing.delta1 n k a b).toNat with he1def
  have hsign : ((1 : Polynomial ℝ) - Polynomial.X) ^ e1
      = Polynomial.C ((-1 : ℝ) ^ e1) * (Polynomial.X - Polynomial.C 1) ^ e1 := by
    rw [Polynomial.C_pow, ← mul_pow]
    congr 1
    rw [Polynomial.C_neg, Polynomial.C_1]
    ring
  have hc : ((-1 : ℝ) ^ e1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac' : P = Polynomial.X ^ (k + (Packing.delta0 n k a b).toNat)
      * (Polynomial.X - Polynomial.C 1) ^ e1 * (Polynomial.C ((-1 : ℝ) ^ e1) * Q) := by
    rw [hfac, hsign]
    ring
  have hQ' : Polynomial.C ((-1 : ℝ) ^ e1) * Q ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hQ
  have he0 : ((k + (Packing.delta0 n k a b).toNat : ℕ) : ℤ)
      = (k : ℤ) + Packing.delta0 n k a b := by
    push_cast
    rw [Int.toNat_of_nonneg h0]
  have he1 : ((e1 : ℕ) : ℤ) = Packing.delta1 n k a b := by
    rw [he1def, Int.toNat_of_nonneg h1]
  have hres := RationalOrders.residualDeg_eq_natDegree hfac' hQ' hdeg he0 he1
  rw [Polynomial.natDegree_C_mul hc] at hres
  have hint : (Q.natDegree : ℤ) = RationalSturm.residualDegreeInt n k a b := by
    rw [RationalSturm.residualDegreeInt_eq_residualDeg]
    exact hres
  rw [RationalSturm.residualDegree, ← hint, Int.toNat_natCast]

/-! ## The four endpoint fields of `IsRationalStaircase`

At every odd rank below `R` the factorization, the residual degree and the two
residual signs hold on both strata.  What is left in the type of
`thm:rational-sturm` is `prop:app-even-positive` at the flanking even ranks.
-/

/-- **`eq:app-full-factor`, `eq:app-residual-degree` and the two residual signs,
at one size and on either stratum.**  For a finite rational symbol
`eq:rational-f` with positive alphabets and odd rank `k < R = max a b`, the
staircase polynomial factors, the residual has degree `m_{n,k}`, and the two
endpoint signs are the ones `thm:rational-sturm` runs on.  Nothing is assumed. -/
theorem exists_residual_at {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd' : ∀ j, d' j = superHom a b j α β)
    {n k : ℕ} (hkn : k ≤ n) (hk : Odd k) (hkR : k < max a b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    ∃ Q : Polynomial ℝ,
      staircasePoly d k n = Polynomial.X ^ (k + (Packing.delta0 n k a b).toNat)
          * ((1 : Polynomial ℝ) - Polynomial.X) ^ (Packing.delta1 n k a b).toNat * Q
        ∧ Q.natDegree = RationalSturm.residualDegree n k a b
        ∧ 0 < (-1 : ℝ) ^ ((Packing.delta1 n k a b).toNat
            + RationalSturm.residualDegree n k a b) * Q.eval 0
        ∧ 0 < (-1 : ℝ) ^ (Packing.delta1 n k a b).toNat * Q.eval 1 := by
  have hd0 : d 0 = 1 := by rw [hd 0, superHom_zero]
  have hβ' : ∀ i, i < b → 0 ≤ β i := fun i hi => (hβ i hi).le
  have hα' : ∀ i, i < a → 0 ≤ α i := fun i hi => (hα i hi).le
  have main : ∃ Q : Polynomial ℝ,
      (staircasePoly d k n = Polynomial.X ^ (k + (Packing.delta0 n k a b).toNat)
          * ((1 : Polynomial ℝ) - Polynomial.X) ^ (Packing.delta1 n k a b).toNat * Q)
        ∧ 0 < (-1 : ℝ) ^ ((Packing.delta1 n k a b).toNat
            + RationalSturm.residualDegree n k a b) * Q.eval 0
        ∧ 0 < (-1 : ℝ) ^ (Packing.delta1 n k a b).toNat * Q.eval 1
        ∧ 0 ≤ Packing.delta0 n k a b ∧ 0 ≤ Packing.delta1 n k a b := by
    by_cases hba : b ≤ a
    · have hka : k ≤ a := by omega
      obtain ⟨Q, hQ, hs0, hs1⟩ := RationalFactor.staircasePoly_factor_signs hd hd0
        (Lk := n) (L := n + k) rfl hkn le_rfl hba hka hk hβ hα
      exact ⟨Q, hQ, hs0, hs1,
        RationalFactor.delta0_nonneg hd (Lk := n) (L := n + k) rfl hkn le_rfl hba hka hβ hα,
        le_of_eq (RationalSturm.delta1_eq_zero_of_le n k a b hba).symm⟩
    · have hab : a < b := by omega
      have hkb : k < b := by omega
      obtain ⟨Q, hQ, hs0, hs1⟩ := staircasePoly_factor_signs_denomDominant hd hd'
        (Lk := n) (L := n + k) rfl hkn le_rfl hab hkb hk hβ hα
      refine ⟨Q, hQ, hs0, hs1, ?_, RationalSturm.delta1_nonneg n k a b hkb hkn⟩
      rw [Packing.delta0, ite_eq_right (by omega)]
  obtain ⟨Q, hQ, hs0, hs1, h0, h1⟩ := main
  have hQ0 : Q ≠ 0 := fun hz => RationalFactor.ne_of_gt_mul hs1 (by rw [hz, Polynomial.eval_zero])
  have hPne : staircasePoly d k n ≠ 0 := by
    rw [hQ]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (pow_ne_zero _ fun hz => by
        have hd := congrArg Polynomial.natDegree hz
        rw [natDegree_one_sub_X, Polynomial.natDegree_zero] at hd
        exact one_ne_zero hd)) hQ0
  exact ⟨Q, hQ, natDegree_residual_of_factor hQ hQ0
    (natDegree_staircasePoly hd hd0 (Lk := n) (L := n + k) rfl hkn le_rfl hk hβ' hα' hPne) h0 h1,
    hs0, hs1⟩

/-- **Four fields of `RationalSturm.IsRationalStaircase`, discharged.**  For a
finite rational symbol `eq:rational-f` with positive alphabets and odd rank
`k < R = max a b`, a residual family exists satisfying `eq:app-full-factor`,
`eq:app-residual-degree` and the two residual endpoint signs at every `n ≥ k`.
This covers **both** strata: `b ≤ a` through
`RationalFactor.staircasePoly_factor_signs` and `a < b` through
`staircasePoly_factor_signs_denomDominant`. -/
theorem exists_residual_family {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd' : ∀ j, d' j = superHom a b j α β)
    {k : ℕ} (hk : Odd k) (hkR : k < max a b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    ∃ Dh : ℕ → Polynomial ℝ,
      (∀ n, k ≤ n → staircasePoly d k n
          = Polynomial.X ^ (k + (Packing.delta0 n k a b).toNat)
            * ((1 : Polynomial ℝ) - Polynomial.X) ^ (Packing.delta1 n k a b).toNat * Dh n)
        ∧ (∀ n, k ≤ n → (Dh n).natDegree = RationalSturm.residualDegree n k a b)
        ∧ (∀ n, k ≤ n → 0 < (-1 : ℝ) ^ ((Packing.delta1 n k a b).toNat
            + RationalSturm.residualDegree n k a b) * (Dh n).eval 0)
        ∧ (∀ n, k ≤ n → 0 < (-1 : ℝ) ^ (Packing.delta1 n k a b).toNat * (Dh n).eval 1) := by
  classical
  choose! Dh hfac hdeg hs0 hs1 using fun (n : ℕ) (hn : k ≤ n) =>
    exists_residual_at hd hd' hn hk hkR hβ hα
  exact ⟨Dh, hfac, hdeg, hs0, hs1⟩

/-- **`RationalSturm.IsRationalStaircase` for a concrete rational symbol.**  On
either stratum, at every odd rank `k < R = max a b`, seven of the nine fields
are discharged outright: `odd_rank` and `rank_lt` are the hypotheses, `toda` is
`eq:Toda-new` for the staircase determinants themselves, and `factor`, `degree`,
`sign_zero`, `sign_one` come from `exists_residual_family`.

The two that remain are `even_lo` and `even_hi`, `prop:app-even-positive` at the
flanking even ranks.  They stay in the type because `prop:app-even-positive`
reduces to the hook minor `Δ_{n,m} ≠ 0`, which `Hook` records as open below the
terminal rank; `RationalSturm.evenRankPositive_staircasePoly` and
`RationalSturm.evenRankPositive_rank_zero` are where they are filled. -/
theorem isRationalStaircase_of_symbol {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd' : ∀ j, d' j = superHom a b j α β)
    {k : ℕ} (hk : Odd k) (hkR : k < max a b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i)
    (hlo : RationalSturm.EvenRankPositive (staircasePoly d (k - 1)) k)
    (hhi : RationalSturm.EvenRankPositive (staircasePoly d (k + 1)) (k + 1)) :
    ∃ Dh : ℕ → Polynomial ℝ,
      RationalSturm.IsRationalStaircase (staircasePoly d k) (staircasePoly d (k - 1))
        (staircasePoly d (k + 1)) Dh k a b := by
  obtain ⟨Dh, hfac, hdeg, hs0, hs1⟩ := exists_residual_family hd hd' hk hkR hβ hα
  have hk1 : 1 ≤ k := by
    obtain ⟨j, hj⟩ := hk
    omega
  refine ⟨Dh, ?_⟩
  exact
    { odd_rank := hk
      rank_lt := hkR
      toda := fun n hn => RationalSturm.toda_staircasePoly d hk1 (by omega)
      even_lo := hlo
      even_hi := hhi
      factor := hfac
      degree := hdeg
      sign_zero := hs0
      sign_one := hs1 }

/-- **At rank `1` a single field is left.**  `RationalSturm.evenRankPositive_rank_zero`
discharges `even_lo` at the flanking rank `0` for every symbol, so on a rational
symbol of terminal rank `R > 1` the whole of `thm:rational-sturm`'s input at
`k = 1` is `prop:app-even-positive` at rank `2`.  `EvenRank` proves that too, so
`EvenRank.exists_isRationalStaircase` supersedes this at every odd `k`; the statement is kept
for the sharper `k = 1` hypothesis set. -/
theorem exists_isRationalStaircase_rank_one {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd' : ∀ j, d' j = superHom a b j α β)
    (hR : 1 < max a b) (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i)
    (hhi : RationalSturm.EvenRankPositive (staircasePoly d 2) 2) :
    ∃ Dh : ℕ → Polynomial ℝ,
      RationalSturm.IsRationalStaircase (staircasePoly d 1) (staircasePoly d 0)
        (staircasePoly d 2) Dh 1 a b :=
  isRationalStaircase_of_symbol hd hd' odd_one hR hβ hα
    (RationalSturm.evenRankPositive_rank_zero d 1) hhi

/-- **The denominator-dominant branch is reachable.**  A symbol of
`eq:rational-f` with no numerator roots and denominator `(1-β₀t)(1-β₁t)` has
`a = 0`, `b = 2` and terminal rank `R = 2`, so the odd rank `k = 1` lies below it
on the stratum `a < b`.  Every hypothesis of `exists_residual_family` holds
there, so the branch `staircasePoly_factor_signs_denomDominant` supplies is a
statement about a nonempty class of symbols. -/
theorem exists_residual_family_denomDominant_witness (β : ℕ → ℝ)
    (hβ : ∀ i, i < 2 → 0 < β i) :
    ∃ Dh : ℕ → Polynomial ℝ,
      (∀ n, 1 ≤ n → staircasePoly (fun j => superHom 2 0 j β fun _ => 0) 1 n
          = Polynomial.X ^ (1 + (Packing.delta0 n 1 0 2).toNat)
            * ((1 : Polynomial ℝ) - Polynomial.X) ^ (Packing.delta1 n 1 0 2).toNat * Dh n)
        ∧ (∀ n, 1 ≤ n → (Dh n).natDegree = RationalSturm.residualDegree n 1 0 2)
        ∧ (∀ n, 1 ≤ n → 0 < (-1 : ℝ) ^ ((Packing.delta1 n 1 0 2).toNat
            + RationalSturm.residualDegree n 1 0 2) * (Dh n).eval 0)
        ∧ (∀ n, 1 ≤ n → 0 < (-1 : ℝ) ^ (Packing.delta1 n 1 0 2).toNat * (Dh n).eval 1) :=
  exists_residual_family (d := fun j => superHom 2 0 j β fun _ => 0)
    (d' := fun j => superHom 0 2 j (fun _ => 0) β) (b := 2) (a := 0) (β := β) (α := fun _ => 0)
    (fun _ => rfl) (fun _ => rfl) odd_one (by norm_num) hβ
    (fun i hi => absurd hi (Nat.not_lt_zero i))

/-! ## Axiom footprint -/

section AxiomGuards

/-- info: 'EdreiClass.RationalSigns.neg_one_pow_dual_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms neg_one_pow_dual_cancel

/--
info: 'EdreiClass.RationalSigns.staircasePoly_factor_signs_denomDominant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms staircasePoly_factor_signs_denomDominant

/-- info: 'EdreiClass.RationalSigns.coeff_staircasePoly_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_staircasePoly_top

/-- info: 'EdreiClass.RationalSigns.natDegree_staircasePoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms natDegree_staircasePoly

/-- info: 'EdreiClass.RationalSigns.natDegree_residual_of_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms natDegree_residual_of_factor

/-- info: 'EdreiClass.RationalSigns.exists_residual_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_residual_at

/-- info: 'EdreiClass.RationalSigns.exists_residual_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_residual_family

/-- info: 'EdreiClass.RationalSigns.isRationalStaircase_of_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isRationalStaircase_of_symbol

/--
info: 'EdreiClass.RationalSigns.exists_isRationalStaircase_rank_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isRationalStaircase_rank_one

/--
info: 'EdreiClass.RationalSigns.exists_residual_family_denomDominant_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_residual_family_denomDominant_witness

end AxiomGuards

end RationalSigns

end EdreiClass
