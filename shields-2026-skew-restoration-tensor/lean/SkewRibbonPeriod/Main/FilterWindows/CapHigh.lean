-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/CapHigh.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/CapHigh.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/CapHigh.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.HighEquations
import SkewRibbonPeriod.Main.FilterWindows.ReturnDerivatives
import SkewRibbonPeriod.Main.FilterWindows.BlockSolve

/-!
# The cap-high equations of a clocked zero

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:base-residuals`, `eq:cap-high`).

For the actual source with first-window coframes `R⁰`, `L⁰`, return corrections `ρ = srcU`,
`ζ = srcV` and `m = a + c < 2a`, the vector `ξ` solving `B_R^t ξ = (obsRead λ L⁰ (m - C_j))_j`
(the weighted `x_R`) and the vector `η` solving `B_L η = (obsRead λ R⁰ (m - N + I_i))_i` (`y_L`)
turn the differentiated observer identity into coefficient equations in the `c + 1` shared-high
variables `h_a, …, h_{a+c}`:

`cap_high_sum`: for every `t ≥ a`,
`0 = (t - λ)([z^{m-t}] R⁰L⁰ - ∑_j ρ_j [z^{m-C_j-t}] L⁰ - ∑_i ζ_i [z^{m-N+I_i-t}] R⁰)
     - ∑_i ξ_i [z^{I_i - t}] R⁰ - ∑_j η_j [z^{N-C_j-t}] L⁰`.

`capHigh`: with `U = ∑ ρ_j z^{C_j - a}`, `V = ∑ ζ_i z^{N-I_i-a}`, `X = ∑ ξ_i z^{c-(I_i-a)}`,
`Y = ∑ η_j z^{c-(N-C_j-a)}` and `r`, `l` the degree-`c` heads of `R⁰`, `L⁰` this is, at every
coefficient `s ≤ c`, `(a + c - λ - s)[z^s](rl - lU - rV) = [z^s](rX + lY)`
(`eq:cap-high`: `A(a,λ;z) ≡ 0 (mod z^{c+1})`).

**Differs from the paper's route.**  The cross terms `lU`, `rV` stay as explicit polynomials in
the return corrections rather than being absorbed into `x_R^0`, `y_L^0`, and `x_R`, `y_L` are
given by their defining linear systems (solvable by `returnR_solve`, `returnL_solve`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Finset

/-- The Laurent coefficient: `[z^k] P`, zero for `k < 0`. -/
noncomputable def lcoeff (P : Polynomial LamK) (k : ℤ) : LamK :=
  if 0 ≤ k then P.coeff k.toNat else 0

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

theorem lcoeff_rightBase (hC : ∀ j, 0 ≤ C j) (a k : ℤ) :
    lcoeff (rightBase I C a) k = (if k = 0 then 1 else 0) -
      ∑ j ∈ univ.filter (fun j => C j < a ∧ C j = k), srcU I C j := by
  unfold lcoeff rightBase
  by_cases hk : 0 ≤ k
  · rw [if_pos hk, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff]
    have : (if k.toNat = 0 then (1 : LamK) else 0) = if k = 0 then 1 else 0 := by
      congr 1; apply propext; omega
    rw [this]; congr 1
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    have hc := hC j
    by_cases h2 : C j = k
    · have : k.toNat = (C j).toNat := by omega
      simp [this, h2]
    · have : ¬ k.toNat = (C j).toNat := by omega
      simp [this, h2]
  · rw [if_neg hk, if_neg (by omega), zero_sub, eq_comm, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := (Finset.mem_filter.mp hj).2.2
    have := hC j
    omega

theorem lcoeff_leftBase (hI : ∀ i, I i ≤ N) (a k : ℤ) :
    lcoeff (leftBase I C N a) k = (if k = 0 then 1 else 0) -
      ∑ i ∈ univ.filter (fun i => N - a < I i ∧ N - I i = k), srcV I C N i := by
  unfold lcoeff leftBase
  by_cases hk : 0 ≤ k
  · rw [if_pos hk, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff]
    have : (if k.toNat = 0 then (1 : LamK) else 0) = if k = 0 then 1 else 0 := by
      congr 1; apply propext; omega
    rw [this]; congr 1
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    have hc := hI i
    by_cases h2 : N - I i = k
    · have : k.toNat = (N - I i).toNat := by omega
      simp [this, h2]
    · have : ¬ k.toNat = (N - I i).toNat := by omega
      simp [this, h2]
  · rw [if_neg hk, if_neg (by omega), zero_sub, eq_comm, neg_eq_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := (Finset.mem_filter.mp hi).2.2
    have := hI i
    omega

/-- **The cap-high equation of a clocked zero, summed form** (`eq:cap-high`): for `ξ`, `η`
solving the transposed return systems against the observer readings of the base coframes, and
every `t ≥ a`, the coefficient of `h_t` in the differentiated observer vanishes. -/
theorem cap_high_sum (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j)
    (hI : ∀ i, I i ≤ N) (a m : ℤ) (ham : a ≤ m + 1) (hm0 : 0 ≤ m) (hm2 : m < 2 * a)
    (hcardR : Fintype.card {i // I i ≤ m} = Fintype.card {j // C j ≤ m})
    (hcardL : Fintype.card {i // N - m ≤ I i} = Fintype.card {j // N - m ≤ C j})
    (hcardR' : Fintype.card {i // I i ≤ a - 1} = Fintype.card {j // C j ≤ a - 1})
    (hcardL' : Fintype.card {i // N - (a - 1) ≤ I i} = Fintype.card {j // N - (a - 1) ≤ C j})
    (lam : ℚ) (h0 : obsRead lam (srcR I C * srcL I C N) m = 0) (ξ η : Fin n → LamK)
    (hξ : ∀ j, (C j ≤ m ∧ ¬ C j < a) →
      ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a), iota (hh (I i - C j)) * ξ i =
        obsRead lam (leftBase I C N a) (m - C j))
    (hη : ∀ i, (N - m ≤ I i ∧ ¬ N - a < I i) →
      ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j), iota (hh (I i - C j)) * η j =
        obsRead lam (rightBase I C a) (m - (N - I i)))
    (t : ℕ+) (ht : a ≤ ((t : ℕ) : ℤ)) :
    0 = (((t : ℕ) : LamK) - (lam : LamK)) *
          (lcoeff (rightBase I C a * leftBase I C N a) (m - (t : ℕ))
            - ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
                srcU I C j * lcoeff (leftBase I C N a) (m - C j - (t : ℕ))
            - ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
                srcV I C N i * lcoeff (rightBase I C a) (m - (N - I i) - (t : ℕ)))
        - ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a),
            ξ i * lcoeff (rightBase I C a) (I i - (t : ℕ))
        - ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j),
            η j * lcoeff (leftBase I C N a) (N - C j - (t : ℕ)) := by
  have hE := high_equation_explicit I C N hκ hC hI a m (by omega) hm0 ham hm2 hcardR hcardL
    hcardR' hcardL' lam h0 t ht (fun j hj => by omega) (fun i hi => by omega)
  dsimp only at hE
  set D := fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda) with hD
  have hl : ∀ (P : Polynomial LamK) (k : ℤ),
      (if ((t : ℕ) : ℤ) ≤ k then (((t : ℕ) : LamK) - (lam : LamK)) * P.coeff (k - (t : ℕ)).toNat
        else 0) = (((t : ℕ) : LamK) - (lam : LamK)) * lcoeff P (k - (t : ℕ)) := by
    intro P k
    unfold lcoeff
    by_cases h : ((t : ℕ) : ℤ) ≤ k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), mul_zero]
  rw [hl] at hE
  simp only [hl] at hE
  -- the two weighted sums
  have hA : ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
        obsRead lam (leftBase I C N a) (m - C j) * D (srcU I C j) =
      ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a), ξ i * lcoeff (rightBase I C a) (I i - (t : ℕ)) := by
    calc _ = ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
          (∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a), iota (hh (I i - C j)) * ξ i) *
            D (srcU I C j) := Finset.sum_congr rfl fun j hj => by rw [hξ j (Finset.mem_filter.mp hj).2]
      _ = ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a), ξ i *
            ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a), iota (hh (I i - C j)) * D (srcU I C j) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := (Finset.mem_filter.mp hi).2
          rw [hD, pderiv_return_right I C hκ hC a m (by omega) hm2 hcardR' t ht i (by omega) hi'.1,
            lcoeff_rightBase I C hC a]
          have : (if I i = ((t : ℕ) : ℤ) then (1 : LamK) else 0) =
              if I i - ((t : ℕ) : ℤ) = 0 then 1 else 0 := by
            congr 1; apply propext; omega
          rw [this]
  have hB : ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
        obsRead lam (rightBase I C a) (m - (N - I i)) * D (srcV I C N i) =
      ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j),
        η j * lcoeff (leftBase I C N a) (N - C j - (t : ℕ)) := by
    calc _ = ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
          (∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j), iota (hh (I i - C j)) * η j) *
            D (srcV I C N i) := Finset.sum_congr rfl fun i hi => by rw [hη i (Finset.mem_filter.mp hi).2]
      _ = ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j), η j *
            ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i), iota (hh (I i - C j)) * D (srcV I C N i) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := (Finset.mem_filter.mp hj).2
          rw [hD, pderiv_return_left I C N hκ hI a m (by omega) hm2 hcardL' t ht j hj'.1 (by omega),
            lcoeff_leftBase I C N hI a]
          have : (if N - C j = ((t : ℕ) : ℤ) then (1 : LamK) else 0) =
              if N - C j - ((t : ℕ) : ℤ) = 0 then 1 else 0 := by
            congr 1; apply propext; omega
          rw [this]
  simp only [Finset.sum_add_distrib] at hE
  rw [hA, hB] at hE
  rw [hE]
  simp only [mul_sub, Finset.mul_sum]
  have e1 : ∀ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
      srcU I C j * ((((t : ℕ) : LamK) - (lam : LamK)) * lcoeff (leftBase I C N a) (m - C j - (t : ℕ))) =
      (((t : ℕ) : LamK) - (lam : LamK)) * (srcU I C j * lcoeff (leftBase I C N a) (m - C j - (t : ℕ))) :=
    fun j _ => by ring
  have e2 : ∀ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
      srcV I C N i * ((((t : ℕ) : LamK) - (lam : LamK)) * lcoeff (rightBase I C a) (m - (N - I i) - (t : ℕ))) =
      (((t : ℕ) : LamK) - (lam : LamK)) * (srcV I C N i * lcoeff (rightBase I C a) (m - (N - I i) - (t : ℕ))) :=
    fun i _ => by ring
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  ring

theorem lcoeff_neg (P : Polynomial LamK) {k : ℤ} (hk : k < 0) : lcoeff P k = 0 := by
  unfold lcoeff; rw [if_neg (by omega)]

theorem coeff_mul_monomial (R : Polynomial LamK) (b : LamK) (f : ℕ) (s : ℕ) :
    (R * (Polynomial.C b * Polynomial.X ^ f)).coeff s = b * lcoeff R ((s : ℤ) - f) := by
  rw [show R * (Polynomial.C b * Polynomial.X ^ f) = Polynomial.C b * (R * Polynomial.X ^ f) by
    ring, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
  unfold lcoeff
  by_cases h : f ≤ s
  · rw [if_pos h, if_pos (by omega)]; congr 3; omega
  · rw [if_neg h, if_neg (by omega), mul_zero]

/-- The polynomial `x_R = ∑ ξ_i z^{m - I_i}` over the right return rows. -/
noncomputable def capX (ξ : Fin n → LamK) (a m : ℤ) : Polynomial LamK :=
  ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a),
    Polynomial.C (ξ i) * Polynomial.X ^ (m - I i).toNat

/-- The polynomial `y_L = ∑ η_j z^{m - N + C_j}` over the left return columns. -/
noncomputable def capY (η : Fin n → LamK) (a m : ℤ) : Polynomial LamK :=
  ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j),
    Polynomial.C (η j) * Polynomial.X ^ (m - N + C j).toNat

/-- **The cap-high equations in polynomial form** (`eq:cap-high`, `A(a, λ; z) ≡ 0 mod z^{c+1}`):
at every coefficient `s ≤ c = m - a`, `(m - s - λ)[z^s] R⁰L⁰ = [z^s](R⁰ x_R + L⁰ y_L)`, where
`x_R`, `y_L` solve the transposed return systems against the observer readings. -/
theorem cap_high_poly (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j)
    (hI : ∀ i, I i ≤ N) (a m : ℤ) (ham : a ≤ m + 1) (hm0 : 0 ≤ m) (hm2 : m < 2 * a)
    (hcardR : Fintype.card {i // I i ≤ m} = Fintype.card {j // C j ≤ m})
    (hcardL : Fintype.card {i // N - m ≤ I i} = Fintype.card {j // N - m ≤ C j})
    (hcardR' : Fintype.card {i // I i ≤ a - 1} = Fintype.card {j // C j ≤ a - 1})
    (hcardL' : Fintype.card {i // N - (a - 1) ≤ I i} = Fintype.card {j // N - (a - 1) ≤ C j})
    (lam : ℚ) (h0 : obsRead lam (srcR I C * srcL I C N) m = 0) (ξ η : Fin n → LamK)
    (hξ : ∀ j, (C j ≤ m ∧ ¬ C j < a) →
      ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a), iota (hh (I i - C j)) * ξ i =
        obsRead lam (leftBase I C N a) (m - C j))
    (hη : ∀ i, (N - m ≤ I i ∧ ¬ N - a < I i) →
      ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j), iota (hh (I i - C j)) * η j =
        obsRead lam (rightBase I C a) (m - (N - I i)))
    (s : ℕ) (hs : (s : ℤ) ≤ m - a) :
    (((m - s : ℤ) : LamK) - (lam : LamK)) * (rightBase I C a * leftBase I C N a).coeff s =
      (rightBase I C a * capX I ξ a m).coeff s + (leftBase I C N a * capY C N η a m).coeff s := by
  have ha1 : 1 ≤ a := by omega
  have ht : 0 < (m - s).toNat := by omega
  have h := cap_high_sum I C N hκ hC hI a m ham hm0 hm2 hcardR hcardL hcardR' hcardL' lam h0 ξ η
    hξ hη ⟨(m - s).toNat, ht⟩ (by simp; omega)
  have htz : (((m - s).toNat : ℕ) : ℤ) = m - s := by omega
  have hcast : (((m - s).toNat : ℕ) : LamK) = ((m - s : ℤ) : LamK) := by
    rw [← htz]; simp
  simp only [PNat.mk_coe, htz, hcast] at h
  rw [Finset.sum_eq_zero (s := univ.filter (fun j => C j ≤ m ∧ ¬ C j < a)) (fun j hj => by
      have := (Finset.mem_filter.mp hj).2
      rw [lcoeff_neg _ (by omega), mul_zero]),
    Finset.sum_eq_zero (s := univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i)) (fun i hi => by
      have := (Finset.mem_filter.mp hi).2
      rw [lcoeff_neg _ (by omega), mul_zero])] at h
  have e0 : lcoeff (rightBase I C a * leftBase I C N a) (m - (m - s)) =
      (rightBase I C a * leftBase I C N a).coeff s := by
    unfold lcoeff; rw [if_pos (by omega)]; congr 2; omega
  rw [e0] at h
  have eX : (rightBase I C a * capX I ξ a m).coeff s =
      ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a),
        ξ i * lcoeff (rightBase I C a) (I i - (m - s)) := by
    unfold capX
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (Finset.mem_filter.mp hi).2
    rw [coeff_mul_monomial, show (s : ℤ) - ((m - I i).toNat : ℕ) = I i - (m - s) by omega]
  have eY : (leftBase I C N a * capY C N η a m).coeff s =
      ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j),
        η j * lcoeff (leftBase I C N a) (N - C j - (m - s)) := by
    unfold capY
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := (Finset.mem_filter.mp hj).2
    rw [coeff_mul_monomial, show (s : ℤ) - ((m - N + C j).toNat : ℕ) = N - C j - (m - s) by omega]
  rw [eX, eY]
  linear_combination -h

/-- **The cap-high equations of a clocked zero** (`eq:cap-high`): there are `x_R`, `y_L` solving
the transposed return systems against the observer readings with
`(m - s - λ)[z^s] R⁰L⁰ = [z^s](R⁰ x_R + L⁰ y_L)` for every `s ≤ c = m - a`. -/
theorem cap_high (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j)
    (hI : ∀ i, I i ≤ N) (a m : ℤ) (ham : a ≤ m + 1) (hm0 : 0 ≤ m) (hm2 : m < 2 * a)
    (hcardR : Fintype.card {i // I i ≤ m} = Fintype.card {j // C j ≤ m})
    (hcardL : Fintype.card {i // N - m ≤ I i} = Fintype.card {j // N - m ≤ C j})
    (hcardR' : Fintype.card {i // I i ≤ a - 1} = Fintype.card {j // C j ≤ a - 1})
    (hcardL' : Fintype.card {i // N - (a - 1) ≤ I i} = Fintype.card {j // N - (a - 1) ≤ C j})
    (lam : ℚ) (h0 : obsRead lam (srcR I C * srcL I C N) m = 0) :
    ∃ ξ η : Fin n → LamK,
      (∀ j, (C j ≤ m ∧ ¬ C j < a) →
        ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a), iota (hh (I i - C j)) * ξ i =
          obsRead lam (leftBase I C N a) (m - C j)) ∧
      (∀ i, (N - m ≤ I i ∧ ¬ N - a < I i) →
        ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j), iota (hh (I i - C j)) * η j =
          obsRead lam (rightBase I C a) (m - (N - I i))) ∧
      ∀ s : ℕ, (s : ℤ) ≤ m - a →
        (((m - s : ℤ) : LamK) - (lam : LamK)) * (rightBase I C a * leftBase I C N a).coeff s =
          (rightBase I C a * capX I ξ a m).coeff s +
            (leftBase I C N a * capY C N η a m).coeff s := by
  obtain ⟨ξ, hξ⟩ := returnR_solve I C hκ a m ham hcardR hcardR' (fun j => obsRead lam (leftBase I C N a) (m - C j))
  obtain ⟨η, hη⟩ := returnL_solve I C N hκ a m ham hcardL hcardL'
    (fun i => obsRead lam (rightBase I C a) (m - (N - I i)))
  exact ⟨ξ, η, hξ, hη, fun s hs => cap_high_poly I C N hκ hC hI a m ham hm0 hm2 hcardR hcardL
    hcardR' hcardL' lam h0 ξ η hξ hη s hs⟩

end SkewRibbonPeriod.Response
