-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEHall.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEHall.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEHall.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.CapHigh

/-!
# The Hall cap-high equations

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:whole-observers`, `eq:cap-high`, `D(z) = w_c (1 - T_R - T_L)`) and
section "Type and clock compatibility" (`prop:clocks`: "the mixed relation is its original Hall
high equation").

A Hall zero of the source is the vanishing of the unweighted reading
`readH P m = ∑_{e ≤ m} h_{m-e} P_e` of `R_S L_S` (`hall_read_eq_zero`).  The derivation `∂_{h_t}`,
`t ≥ a`, acts on `readH P m` by `P_{m-t}` on a polynomial with `D`-free coefficients
(`pderiv_readH`), so the differentiated return-tail form of the observer gives, for the vectors
`ξ`, `η` solving the transposed return systems against the readings of the base coframes,

`[z^s] (R⁰L⁰) = [z^s] (R⁰ x_R + L⁰ y_L)` for every `s ≤ m - a` (`cap_high_hall`),

the Hall analog of `cap_high` with the weight `t - λ` replaced by `1`.

**Differs from the paper's route.**  As for `cap_high`, the cross terms stay as explicit
polynomials in the return corrections.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Finset

/-- The reading at slot `m` equals the sum over any longer range of coefficients. -/
theorem readH_eq_sum (P : Polynomial LamK) {m : ℤ} (hm : 0 ≤ m) (K : ℕ) (hK : m < K) :
    readH P m = ∑ d ∈ range K, iota (hh (m - d)) * P.coeff d := by
  unfold readH
  have : range K = range (m.toNat + 1) ∪ Finset.Ico (m.toNat + 1) K := by
    ext x; simp; omega
  rw [this, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'; omega),
    Finset.sum_eq_zero (s := Finset.Ico (m.toNat + 1) K), add_zero]
  intro x hx
  simp at hx
  rw [hh_of_neg (by omega), map_zero]; simp

/-- `readH` only sees coefficients through degree `m`. -/
theorem readH_congr {P Q : Polynomial LamK} {m : ℤ} (hm : 0 ≤ m)
    (h : ∀ k : ℕ, (k : ℤ) ≤ m → P.coeff k = Q.coeff k) : readH P m = readH Q m := by
  unfold readH
  refine Finset.sum_congr rfl fun e he => ?_
  rw [h e (by simp at he; omega)]

/-- `∂_{h_t}` on `LamK`. -/
noncomputable abbrev DD (t : ℕ+) := fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda)

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- **The Hall observer of the actual source in return-tail form.** -/
theorem observer_tail_decomposition_hall (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j)
    (hI : ∀ i, I i ≤ N) (a m : ℤ) (ha : 0 ≤ a) (hm0 : 0 ≤ m) (ham : a ≤ m + 1) (hm2 : m < 2 * a)
    (hcardR : Fintype.card {i // I i ≤ m} = Fintype.card {j // C j ≤ m})
    (hcardL : Fintype.card {i // N - m ≤ I i} = Fintype.card {j // N - m ≤ C j}) :
    readH (srcR I C * srcL I C N) m =
      readH (rightBase I C a * leftBase I C N a) m
        - ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
            srcU I C j * readH (leftBase I C N a) (m - C j)
        - ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
            srcV I C N i * readH (rightBase I C a) (m - (N - I i)) := by
  set Rt : Polynomial LamK := ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
    Polynomial.C (srcU I C j) * Polynomial.X ^ (C j).toNat with hRt
  set Lt : Polynomial LamK := ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
    Polynomial.C (srcV I C N i) * Polynomial.X ^ (N - I i).toNat with hLt
  have htr : ∀ k : ℕ, (k : ℤ) ≤ m → (srcR I C * srcL I C N).coeff k =
      (rightBase I C a * leftBase I C N a - Rt * leftBase I C N a
        - rightBase I C a * Lt).coeff k := by
    intro k hk
    exact srcRL_coeff_truncation I C N hκ hI a m ha ham hm2 (hkerR_of_card I C hκ m hcardR)
      (srcU I C) (srcU I C) (fun i hi => srcU_base I C hκ a i hi)
      (fun i h1 h2 => srcU_return I C hκ a m i h1 h2) (hkerL_of_card I C N hκ m hcardL)
      (srcV I C N) (srcV I C N) (fun j hj => srcV_base I C N hκ a j hj)
      (fun j h1 h2 => srcV_return I C N hκ a m j h1 h2) k hk
  rw [readH_congr hm0 htr, readH_sub, readH_sub]
  congr 2
  · rw [hRt, Finset.sum_mul, readH_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := (Finset.mem_filter.mp hj).2.1
    have hd : (((C j).toNat : ℕ) : ℤ) ≤ m := by rw [Int.toNat_of_nonneg (hC j)]; exact this
    rw [readH_cross _ _ _ hd, Int.toNat_of_nonneg (hC j)]
  · rw [hLt, Finset.mul_sum, readH_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (Finset.mem_filter.mp hi).2.1
    have hd : (((N - I i).toNat : ℕ) : ℤ) ≤ m := by
      rw [Int.toNat_of_nonneg (by linarith [hI i])]; omega
    rw [show rightBase I C a * (Polynomial.C (srcV I C N i) * Polynomial.X ^ (N - I i).toNat) =
      Polynomial.C (srcV I C N i) * Polynomial.X ^ (N - I i).toNat * rightBase I C a by ring,
      readH_cross _ _ _ hd, Int.toNat_of_nonneg (by linarith [hI i])]

/-- **`∂_{h_t}` of a slot reading**: for a polynomial with `D`-free coefficients,
`∂_t readH P k = P_{k-t}`. -/
theorem pderiv_readH (t : ℕ+) {P : Polynomial LamK} (hP : DFree t P) {k : ℤ} (hk : 0 ≤ k) :
    fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda) (readH P k) =
      if ((t : ℕ) : ℤ) ≤ k then P.coeff (k - (t : ℕ)).toNat else 0 := by
  set D := fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda) with hD
  have hh' : ∀ x : ℤ, D (iota (hh x)) = if x = ((t : ℕ) : ℤ) then 1 else 0 := fun x => by
    rw [hD, fracDer_algebraMap, pderiv_hh]; simp
  unfold readH
  rw [map_sum]
  have hterm : ∀ e ∈ range (k.toNat + 1),
      D (iota (hh (k - e)) * P.coeff e) = if k - e = ((t : ℕ) : ℤ) then P.coeff e else 0 := by
    intro e _
    have hPe : D (P.coeff e) = 0 := hP e
    simp only [Derivation.leibniz, smul_eq_mul, hPe]
    rw [hh']
    split_ifs <;> simp [mul_comm]
  rw [Finset.sum_congr rfl hterm]
  by_cases htk : ((t : ℕ) : ℤ) ≤ k
  · rw [if_pos htk, Finset.sum_eq_single (k - (t : ℕ)).toNat]
    · rw [if_pos (by omega)]
    · intro e _ he
      rw [if_neg]
      intro h; apply he; omega
    · intro h; exfalso; apply h; simp
  · rw [if_neg htk]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [if_neg]
    simp at he
    omega

/-- **The shared-high equation of a Hall zero, summed form** (`eq:cap-high`). -/
theorem cap_high_sum_hall (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j)
    (hI : ∀ i, I i ≤ N) (a m : ℤ) (ham : a ≤ m + 1) (hm0 : 0 ≤ m) (hm2 : m < 2 * a)
    (hcardR : Fintype.card {i // I i ≤ m} = Fintype.card {j // C j ≤ m})
    (hcardL : Fintype.card {i // N - m ≤ I i} = Fintype.card {j // N - m ≤ C j})
    (hcardR' : Fintype.card {i // I i ≤ a - 1} = Fintype.card {j // C j ≤ a - 1})
    (hcardL' : Fintype.card {i // N - (a - 1) ≤ I i} = Fintype.card {j // N - (a - 1) ≤ C j})
    (h0 : readH (srcR I C * srcL I C N) m = 0) (ξ η : Fin n → LamK)
    (hξ : ∀ j, (C j ≤ m ∧ ¬ C j < a) →
      ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a), iota (hh (I i - C j)) * ξ i =
        readH (leftBase I C N a) (m - C j))
    (hη : ∀ i, (N - m ≤ I i ∧ ¬ N - a < I i) →
      ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j), iota (hh (I i - C j)) * η j =
        readH (rightBase I C a) (m - (N - I i)))
    (t : ℕ+) (ht : a ≤ ((t : ℕ) : ℤ)) :
    0 = (lcoeff (rightBase I C a * leftBase I C N a) (m - (t : ℕ))
            - ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
                srcU I C j * lcoeff (leftBase I C N a) (m - C j - (t : ℕ))
            - ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
                srcV I C N i * lcoeff (rightBase I C a) (m - (N - I i) - (t : ℕ)))
        - ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a),
            ξ i * lcoeff (rightBase I C a) (I i - (t : ℕ))
        - ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j),
            η j * lcoeff (leftBase I C N a) (N - C j - (t : ℕ)) := by
  have ha1 : 0 ≤ a := by omega
  have h := observer_tail_decomposition_hall I C N hκ hC hI a m ha1 hm0 ham hm2 hcardR hcardL
  rw [h0] at h
  have h2 := congrArg (fun x => DD t x) h
  rw [map_zero, map_sub, map_sub, map_sum, map_sum] at h2
  simp only [Derivation.leibniz, smul_eq_mul] at h2
  have hR := rightBase_dfree I C hκ hC a hcardR' t ht
  have hL := leftBase_dfree I C N hκ hI a hcardL' t ht
  have hRL := DFree.mul hR hL
  rw [pderiv_readH t hRL hm0] at h2
  have e1 : ∀ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
      fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda)
        (readH (leftBase I C N a) (m - C j)) =
      if ((t : ℕ) : ℤ) ≤ m - C j then (leftBase I C N a).coeff (m - C j - (t : ℕ)).toNat
        else 0 := fun j hj =>
    pderiv_readH t hL (by have := (Finset.mem_filter.mp hj).2.1; have := hC j; omega)
  have e2 : ∀ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
      fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda)
        (readH (rightBase I C a) (m - (N - I i))) =
      if ((t : ℕ) : ℤ) ≤ m - (N - I i) then
        (rightBase I C a).coeff (m - (N - I i) - (t : ℕ)).toNat else 0 := fun i hi =>
    pderiv_readH t hR (by have := (Finset.mem_filter.mp hi).2.1; have := hI i; omega)
  have s1 : ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
      (srcU I C j * (DD t) (readH (leftBase I C N a) (m - C j)) +
        readH (leftBase I C N a) (m - C j) * (DD t) (srcU I C j)) =
      ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
      (srcU I C j * (if ((t : ℕ) : ℤ) ≤ m - C j then
          (leftBase I C N a).coeff (m - C j - (t : ℕ)).toNat else 0) +
        readH (leftBase I C N a) (m - C j) * (DD t) (srcU I C j)) :=
    Finset.sum_congr rfl fun j hj => by rw [e1 j hj]
  have s2 : ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
      (srcV I C N i * (DD t) (readH (rightBase I C a) (m - (N - I i))) +
        readH (rightBase I C a) (m - (N - I i)) * (DD t) (srcV I C N i)) =
      ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
      (srcV I C N i * (if ((t : ℕ) : ℤ) ≤ m - (N - I i) then
          (rightBase I C a).coeff (m - (N - I i) - (t : ℕ)).toNat else 0) +
        readH (rightBase I C a) (m - (N - I i)) * (DD t) (srcV I C N i)) :=
    Finset.sum_congr rfl fun i hi => by rw [e2 i hi]
  rw [s1, s2] at h2
  have hl : ∀ (P : Polynomial LamK) (k : ℤ),
      (if ((t : ℕ) : ℤ) ≤ k then P.coeff (k - (t : ℕ)).toNat else 0) =
        lcoeff P (k - (t : ℕ)) := by
    intro P k
    unfold lcoeff
    by_cases h : ((t : ℕ) : ℤ) ≤ k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  simp only [hl] at h2
  have hA : ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
        readH (leftBase I C N a) (m - C j) * (DD t) (srcU I C j) =
      ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a),
        ξ i * lcoeff (rightBase I C a) (I i - (t : ℕ)) := by
    calc _ = ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
          (∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a), iota (hh (I i - C j)) * ξ i) *
            (DD t) (srcU I C j) :=
          Finset.sum_congr rfl fun j hj => by rw [hξ j (Finset.mem_filter.mp hj).2]
      _ = ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a), ξ i *
            ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
              iota (hh (I i - C j)) * (DD t) (srcU I C j) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := (Finset.mem_filter.mp hi).2
          rw [pderiv_return_right I C hκ hC a m (by omega) hm2 hcardR' t ht i (by omega) hi'.1,
            lcoeff_rightBase I C hC a]
          have : (if I i = ((t : ℕ) : ℤ) then (1 : LamK) else 0) =
              if I i - ((t : ℕ) : ℤ) = 0 then 1 else 0 := by
            congr 1; apply propext; omega
          rw [this]
  have hB : ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
        readH (rightBase I C a) (m - (N - I i)) * (DD t) (srcV I C N i) =
      ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j),
        η j * lcoeff (leftBase I C N a) (N - C j - (t : ℕ)) := by
    calc _ = ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
          (∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j),
            iota (hh (I i - C j)) * η j) * (DD t) (srcV I C N i) :=
          Finset.sum_congr rfl fun i hi => by rw [hη i (Finset.mem_filter.mp hi).2]
      _ = ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j), η j *
            ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
              iota (hh (I i - C j)) * (DD t) (srcV I C N i) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := (Finset.mem_filter.mp hj).2
          rw [pderiv_return_left I C N hκ hI a m (by omega) hm2 hcardL' t ht j hj'.1 (by omega),
            lcoeff_leftBase I C N hI a]
          have : (if N - C j = ((t : ℕ) : ℤ) then (1 : LamK) else 0) =
              if N - C j - ((t : ℕ) : ℤ) = 0 then 1 else 0 := by
            congr 1; apply propext; omega
          rw [this]
  simp only [Finset.sum_add_distrib] at h2
  rw [hA, hB] at h2
  linear_combination h2

/-- **The Hall cap-high equations in polynomial form** (`eq:cap-high`): at every coefficient
`s ≤ c = m - a`, `[z^s] R⁰L⁰ = [z^s](R⁰ x_R + L⁰ y_L)`. -/
theorem cap_high_poly_hall (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j)
    (hI : ∀ i, I i ≤ N) (a m : ℤ) (ham : a ≤ m + 1) (hm0 : 0 ≤ m) (hm2 : m < 2 * a)
    (hcardR : Fintype.card {i // I i ≤ m} = Fintype.card {j // C j ≤ m})
    (hcardL : Fintype.card {i // N - m ≤ I i} = Fintype.card {j // N - m ≤ C j})
    (hcardR' : Fintype.card {i // I i ≤ a - 1} = Fintype.card {j // C j ≤ a - 1})
    (hcardL' : Fintype.card {i // N - (a - 1) ≤ I i} = Fintype.card {j // N - (a - 1) ≤ C j})
    (h0 : readH (srcR I C * srcL I C N) m = 0) (ξ η : Fin n → LamK)
    (hξ : ∀ j, (C j ≤ m ∧ ¬ C j < a) →
      ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a), iota (hh (I i - C j)) * ξ i =
        readH (leftBase I C N a) (m - C j))
    (hη : ∀ i, (N - m ≤ I i ∧ ¬ N - a < I i) →
      ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j), iota (hh (I i - C j)) * η j =
        readH (rightBase I C a) (m - (N - I i)))
    (s : ℕ) (hs : (s : ℤ) ≤ m - a) :
    (rightBase I C a * leftBase I C N a).coeff s =
      (rightBase I C a * capX I ξ a m).coeff s + (leftBase I C N a * capY C N η a m).coeff s := by
  have ha1 : 1 ≤ a := by omega
  have ht : 0 < (m - s).toNat := by omega
  have h := cap_high_sum_hall I C N hκ hC hI a m ham hm0 hm2 hcardR hcardL hcardR' hcardL' h0 ξ η
    hξ hη ⟨(m - s).toNat, ht⟩ (by simp; omega)
  have htz : (((m - s).toNat : ℕ) : ℤ) = m - s := by omega
  simp only [PNat.mk_coe, htz] at h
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

/-- **The Hall cap-high equations of a Hall zero** (`eq:cap-high`): there are `x_R`, `y_L` solving
the transposed return systems against the readings with `[z^s] R⁰L⁰ = [z^s](R⁰ x_R + L⁰ y_L)` for
every `s ≤ c = m - a`. -/
theorem cap_high_hall (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j)
    (hI : ∀ i, I i ≤ N) (a m : ℤ) (ham : a ≤ m + 1) (hm0 : 0 ≤ m) (hm2 : m < 2 * a)
    (hcardR : Fintype.card {i // I i ≤ m} = Fintype.card {j // C j ≤ m})
    (hcardL : Fintype.card {i // N - m ≤ I i} = Fintype.card {j // N - m ≤ C j})
    (hcardR' : Fintype.card {i // I i ≤ a - 1} = Fintype.card {j // C j ≤ a - 1})
    (hcardL' : Fintype.card {i // N - (a - 1) ≤ I i} = Fintype.card {j // N - (a - 1) ≤ C j})
    (h0 : readH (srcR I C * srcL I C N) m = 0) :
    ∃ ξ η : Fin n → LamK,
      (∀ j, (C j ≤ m ∧ ¬ C j < a) →
        ∑ i ∈ univ.filter (fun i => I i ≤ m ∧ ¬ I i < a), iota (hh (I i - C j)) * ξ i =
          readH (leftBase I C N a) (m - C j)) ∧
      (∀ i, (N - m ≤ I i ∧ ¬ N - a < I i) →
        ∑ j ∈ univ.filter (fun j => N - m ≤ C j ∧ ¬ N - a < C j), iota (hh (I i - C j)) * η j =
          readH (rightBase I C a) (m - (N - I i))) ∧
      ∀ s : ℕ, (s : ℤ) ≤ m - a →
        (rightBase I C a * leftBase I C N a).coeff s =
          (rightBase I C a * capX I ξ a m).coeff s +
            (leftBase I C N a * capY C N η a m).coeff s := by
  obtain ⟨ξ, hξ⟩ := returnR_solve I C hκ a m ham hcardR hcardR'
    (fun j => readH (leftBase I C N a) (m - C j))
  obtain ⟨η, hη⟩ := returnL_solve I C N hκ a m ham hcardL hcardL'
    (fun i => readH (rightBase I C a) (m - (N - I i)))
  exact ⟨ξ, η, hξ, hη, fun s hs => cap_high_poly_hall I C N hκ hC hI a m ham hm0 hm2 hcardR hcardL
    hcardR' hcardL' h0 ξ η hξ hη s hs⟩

end SkewRibbonPeriod.Response
