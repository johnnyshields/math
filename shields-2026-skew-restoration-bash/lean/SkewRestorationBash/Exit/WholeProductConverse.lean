/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.WholeProductEquivalence
import SkewRibbonPeriod.Aligned.Conormal.LinkCap

/-!
# The converse of the whole-product equivalence

Equal cap products below the span of two connected diagrams of one span give equal monic
quotients.  Every derivative of the difference vanishes, so it is a rational constant; the
Schur functions are weighted homogeneous with \(h_m\) of weight \(m\), and a constant of positive
weight is zero.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod.Response MvPolynomial

/-- The weight of \(h_m\) is \(m\). -/
abbrev hWeight : ℕ+ → ℕ := fun k => (k : ℕ)

theorem hh_isWeightedHomogeneous (j : ℤ) : IsWeightedHomogeneous hWeight (hh j) j.toNat := by
  by_cases hj : j < 0
  · rw [hh_of_neg hj]
    exact isWeightedHomogeneous_zero _ _ _
  · unfold hh hPos
    rw [ite_eq_right hj]
    by_cases h0 : 0 < j.toNat
    · rw [dite_eq_left h0]
      have := isWeightedHomogeneous_X ℚ hWeight (⟨j.toNat, h0⟩ : ℕ+)
      exact this
    · rw [dite_eq_right h0]
      have : j.toNat = 0 := by omega
      rw [this]
      exact isWeightedHomogeneous_one ℚ hWeight

/-- The skew Schur function of a profile is weighted homogeneous of weight its area. -/
theorem schur_isWeightedHomogeneous {n : ℕ} (P : Profile n) :
    IsWeightedHomogeneous hWeight P.schur (∑ i, P.r i) := by
  classical
  unfold Profile.schur
  rw [Matrix.det_apply']
  apply IsWeightedHomogeneous.sum
  intro σ _
  by_cases hneg : ∃ i, P.xi (σ i) - P.zeta i < 0
  · obtain ⟨i, hi⟩ := hneg
    have hz : ∏ k, (Matrix.of fun i j => hh (P.xi i - P.zeta j)) (σ k) k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hh_of_neg hi])
    rw [hz, mul_zero]
    exact isWeightedHomogeneous_zero _ _ _
  · push Not at hneg
    have hp : IsWeightedHomogeneous hWeight
        (∏ k, (Matrix.of fun i j => hh (P.xi i - P.zeta j)) (σ k) k)
        (∑ k, (P.xi (σ k) - P.zeta k).toNat) :=
      IsWeightedHomogeneous.prod _ _ _ fun k _ => hh_isWeightedHomogeneous _
    have hsum : (∑ k, (P.xi (σ k) - P.zeta k).toNat) = ∑ i, P.r i := by
      apply Nat.cast_injective (R := ℤ)
      push_cast
      have h1 : ∀ k, (((P.xi (σ k) - P.zeta k).toNat : ℕ) : ℤ) = P.xi (σ k) - P.zeta k :=
        fun k => Int.toNat_of_nonneg (hneg k)
      simp only [h1]
      rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i => P.xi i)]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => P.xi_sub_zeta i
    rw [← hsum]
    have hu : IsWeightedHomogeneous hWeight (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Lambda) 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h]; simpa using isWeightedHomogeneous_one ℚ hWeight
      · rw [h]; simpa using (isWeightedHomogeneous_one ℚ hWeight).neg
    have := hu.mul hp
    simpa using this

/-- The area of a profile is at least its top label. -/
theorem profile_top_le_area {n : ℕ} (P : Profile n) : (P.xi 0).toNat ≤ ∑ i, P.r i := by
  have h1 := Profile.span_cells P
  have h2 : span P.cells ≤ P.cells.card := Finset.card_image_le
  rw [Profile.card_cells] at h2
  omega

/-- The derivative of the Schur function at the top subscript is weighted homogeneous of weight
the area minus the span. -/
theorem pderiv_top_isWeightedHomogeneous {n : ℕ} (P : Profile n) (N : ℕ+)
    (hN : ((N : ℕ) : ℤ) = P.xi 0) :
    IsWeightedHomogeneous hWeight (pderiv N P.schur) ((∑ i, P.r i) - (N : ℕ)) := by
  have hle := profile_top_le_area P
  refine (schur_isWeightedHomogeneous P).pderiv (i := N) ?_
  change (∑ i, P.r i) - (N : ℕ) + (N : ℕ) = ∑ i, P.r i
  omega

/-- A polynomial supported on no variable is weighted homogeneous of weight zero. -/
theorem isWeightedHomogeneous_zero_of_supported_empty {a : Lambda}
    (ha : a ∈ supported ℚ {k : ℕ+ | (k : ℕ) < 1}) : IsWeightedHomogeneous hWeight a 0 := by
  intro d hd
  have hv : ∀ i ∈ d.support, False := by
    intro i hi
    have hmem : i ∈ a.vars := (mem_vars_iff_mem_support i).mpr ⟨d, mem_support_iff.mpr hd, hi⟩
    have := (mem_supported.mp ha) (Finset.mem_coe.mpr hmem)
    simp only [Set.mem_ofPred_eq] at this
    have := i.pos
    omega
  have : d = 0 := by
    ext i
    by_contra hne
    exact hv i (Finsupp.mem_support_iff.mpr (by simpa using hne))
  simp [this]

/-- Above the top subscript the monic quotient has no gradient. -/
theorem profile_monic_gradient_high {r : ℕ} (P : Profile r) (m : ℕ+)
    (hm : P.xi 0 < ((m : ℕ) : ℤ)) : gradK m (profileMonicWhole P) = 0 := by
  have hC (j : Fin r) : 0 ≤ wholeProperColFlags P j := by
    change 0 ≤ P.zeta j.castSucc
    have h : P.zeta (Fin.last r) < P.zeta j.castSucc :=
      P.zeta_strictAnti (Fin.castSucc_lt_last j)
    have := P.zeta_last
    omega
  have hI (i : Fin r) : wholeProperRowFlags P i ≤ P.xi 0 := by
    change P.xi i.succ ≤ P.xi 0
    exact P.xi_strictAnti.antitone (Fin.zero_le _)
  unfold profileMonicWhole
  have hk : (jtMatrix (wholeProperRowFlags P) (wholeProperColFlags P)).det ≠ 0 :=
    SkewRibbonPeriod.kappa_ne_zero_profile P
  rw [gradK_srcF (wholeProperRowFlags P) (wholeProperColFlags P) (P.xi 0) hk m]
  have e1 : (if P.xi 0 = ((m : ℕ) : ℤ) then (1 : LamK) else 0) = 0 := ite_eq_right (by omega)
  have e2 : ∑ j, (if P.xi 0 - wholeProperColFlags P j = ((m : ℕ) : ℤ)
      then srcU (wholeProperRowFlags P) (wholeProperColFlags P) j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => ite_eq_right (by have := hC j; omega)
  have e3 : ∑ i, (if wholeProperRowFlags P i = ((m : ℕ) : ℤ)
      then srcV (wholeProperRowFlags P) (wholeProperColFlags P) (P.xi 0) i else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right (by have := hI i; omega)
  have e4 : ∑ i, ∑ j, (if wholeProperRowFlags P i - wholeProperColFlags P j = ((m : ℕ) : ℤ)
      then srcV (wholeProperRowFlags P) (wholeProperColFlags P) (P.xi 0) i *
        srcU (wholeProperRowFlags P) (wholeProperColFlags P) j else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      ite_eq_right (by have := hI i; have := hC j; omega)
  rw [e1, e2, e3, e4]
  simp

/-- The converse of the whole-product equivalence: equal cap products below the span of two
connected diagrams of one span give equal Schur functions. -/
theorem whole_product_converse : WholeProductConverse := by
  intro X Y hX hY hS hprod
  let P := (cellProfile X).2
  let Q := (cellProfile Y).2
  have hX0 : (span X : ℤ) = P.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hX
  have hY0 : (span Y : ℤ) = Q.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hY
  have hPQ : P.xi 0 = Q.xi 0 := by rw [← hX0, ← hY0, hS]
  have hpos : 0 < span X := by exact_mod_cast SkewGluing.span_pos hX
  let N : ℕ+ := ⟨span X, hpos⟩
  have hNP : ((N : ℕ) : ℤ) = P.xi 0 := hX0
  have hNQ : ((N : ℕ) : ℤ) = Q.xi 0 := hNP.trans hPQ
  have hgrad : ∀ m : ℕ+, gradK m (profileMonicWhole P - profileMonicWhole Q) = 0 := by
    intro m
    rw [map_sub]
    by_cases hm : ((m : ℕ) : ℤ) ≤ P.xi 0
    · rw [profile_monic_gradient P m hm, profile_monic_gradient Q m (hm.trans_eq hPQ), ← hPQ]
      have hk : (P.xi 0 - (m : ℕ)).toNat < span X := by
        have := m.pos
        omega
      exact sub_eq_zero.mpr (hprod _ hk)
    · push Not at hm
      rw [profile_monic_gradient_high P m hm, profile_monic_gradient_high Q m (hPQ ▸ hm)]
      simp
  obtain ⟨a, c, hc0, ha, hc, hx⟩ := exists_low_frac (q := 1)
    (x := profileMonicWhole P - profileMonicWhole Q) fun m _ => hgrad m
  have hdP := profile_top_derivative_ne_zero P N hNP
  have hdQ := profile_top_derivative_ne_zero Q N hNQ
  rw [profile_monic_whole_eq_div P N hNP, profile_monic_whole_eq_div Q N hNQ] at hx
  set sP := P.schur
  set sQ := Q.schur
  set dP := pderiv N P.schur
  set dQ := pderiv N Q.schur
  have key : (sP * dQ - sQ * dP) * c = a * dP * dQ := by
    apply IsFractionRing.injective Lambda LamK
    simp only [map_mul, map_sub]
    field_simp at hx
    linear_combination hx
  have hAP := profile_top_le_area P
  have hAQ := profile_top_le_area Q
  have hNle : (N : ℕ) ≤ ∑ i, P.r i := by
    have : ((N : ℕ) : ℤ) = P.xi 0 := hNP
    omega
  have hNleQ : (N : ℕ) ≤ ∑ i, Q.r i := by
    have : ((N : ℕ) : ℤ) = Q.xi 0 := hNQ
    omega
  have hsP := schur_isWeightedHomogeneous P
  have hsQ := schur_isWeightedHomogeneous Q
  have hdP' := pderiv_top_isWeightedHomogeneous P N hNP
  have hdQ' := pderiv_top_isWeightedHomogeneous Q N hNQ
  have hc' := isWeightedHomogeneous_zero_of_supported_empty hc
  have ha' := isWeightedHomogeneous_zero_of_supported_empty ha
  have h1 : IsWeightedHomogeneous hWeight (sP * dQ)
      ((∑ i, P.r i) + ((∑ i, Q.r i) - (N : ℕ))) := hsP.mul hdQ'
  have h2 : IsWeightedHomogeneous hWeight (sQ * dP)
      ((∑ i, P.r i) + ((∑ i, Q.r i) - (N : ℕ))) := by
    have := hsQ.mul hdP'
    have e : (∑ i, Q.r i) + ((∑ i, P.r i) - (N : ℕ)) =
        (∑ i, P.r i) + ((∑ i, Q.r i) - (N : ℕ)) := by omega
    rwa [e] at this
  have hL := (h1.sub h2).mul hc'
  have hR := (ha'.mul hdP').mul hdQ'
  rw [key] at hL
  have hT : a * dP * dQ = 0 := by
    by_contra hne
    obtain ⟨d, hd⟩ := (ne_zero_iff).mp hne
    have w1 := hL hd
    have w2 := hR hd
    have hNp := N.pos
    omega
  have hdP0 : dP ≠ 0 := fun h => hdP (by rw [h, map_zero])
  have hdQ0 : dQ ≠ 0 := fun h => hdQ (by rw [h, map_zero])
  have ha0 : a = 0 := by
    rcases mul_eq_zero.mp hT with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h hdP0
    · exact absurd h hdQ0
  have hc1 : iota c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr hc0
  rw [ha0, map_zero] at hx
  have hxz := (mul_eq_zero.mp hx).resolve_right hc1
  have hmonic : profileMonicWhole P = profileMonicWhole Q := by
    rw [profile_monic_whole_eq_div P N hNP, profile_monic_whole_eq_div Q N hNQ]
    exact sub_eq_zero.mp hxz
  exact (monic_whole_eq_iff_cellSchur_eq hX hY hS).mp hmonic

/-- The three-way whole-product equivalence for connected diagrams of one span
(`a25mixed:whole-product-equivalence`), with the inclusive extension. -/
theorem whole_product_equivalence_of_connected {X Y : Diagram} (hX : IsConnectedSkew X)
    (hY : IsConnectedSkew Y) (hS : span X = span Y) :
    (cellSchur X = cellSchur Y ↔
        profileMonicWhole (cellProfile X).2 = profileMonicWhole (cellProfile Y).2) ∧
      (cellSchur X = cellSchur Y ↔
        ∀ k < span X, (wholeCapProduct X).coeff k = (wholeCapProduct Y).coeff k) ∧
      (cellSchur X = cellSchur Y →
        ∀ k ≤ span X, (wholeCapProduct X).coeff k = (wholeCapProduct Y).coeff k) :=
  whole_product_equivalence whole_product_converse hX hY hS

end SkewRestorationBash
