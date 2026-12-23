-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/RibbonWindowNecessity.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/RibbonWindowNecessity.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/RibbonWindowNecessity.lean (dependency closure of the cell admission)
import SkewPeriodComparison.RibbonWindow
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Necessity in two-window ribbon recognition

The quadratic and finest retained monomials of `lem:oo-window-construction`.
-/

namespace SkewPeriodComparison

open Finset MvPolynomial

private noncomputable def chainIndex (K : Finset ℕ) : ℕ →₀ ℕ :=
  ∑ p ∈ consecPairs K, Finsupp.single (p.2 - p.1) 1

private lemma chainProd_eq_monomial (K : Finset ℕ) :
    chainProd (R := ℝ) K = monomial (chainIndex K) 1 := by
  classical
  rw [chainProd, chainIndex]
  have h (p : ℕ × ℕ) (hp : p ∈ consecPairs K) :
      hh (R := ℝ) ((p.2 : ℤ) - p.1) = monomial (Finsupp.single (p.2 - p.1) 1) 1 := by
    have hlt := (mem_filter.mp hp).2.1
    have hpos : (0 : ℤ) < (p.2 : ℤ) - p.1 := by omega
    rw [hh, if_neg (not_lt.mpr hpos.le), if_neg hpos.ne']
    change (X (((p.2 : ℤ) - p.1).toNat) : MvPolynomial ℕ ℝ) = X (p.2 - p.1)
    congr 1 <;> omega
  rw [prod_congr rfl h]
  generalize consecPairs K = P
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih => rw [prod_insert hp, sum_insert hp, ih, monomial_mul_monomial, mul_one]

private lemma card_consecPairs (K : Finset ℕ) : #(consecPairs K) = #K - 1 := by
  induction K using Finset.induction_on_max with
  | empty => simp [consecPairs]
  | insert y K hy ih =>
    rcases K.eq_empty_or_nonempty with rfl | hK
    · simp [consecPairs_singleton]
    · have hmem := K.max'_mem hK
      have hyK : y ∉ K := fun h => (lt_irrefl y) (hy y h)
      have hp : (K.max' hK, y) ∉ consecPairs K := by
        intro hp
        exact hyK (mem_product.mp (mem_filter.mp hp).1).2
      rw [consecPairs_insert_top hmem (fun x hx => K.le_max' x hx) (hy _ hmem),
        card_insert_of_notMem hp, ih, card_insert_of_notMem hyK]
      have := card_pos.mpr hK
      omega

private noncomputable def ordinaryDegree : (ℕ →₀ ℕ) →+ ℕ := Finsupp.weight (fun _ => 1)

private lemma ordinaryDegree_chainIndex {N : ℕ} (hN : 0 < N) {B : Finset ℕ}
    (hB : B ⊆ Ioo 0 N) : ordinaryDegree (chainIndex (insert 0 (insert N B))) = #B + 1 := by
  have hNB : N ∉ B := fun h => (lt_irrefl N) (mem_Ioo.mp (hB h)).2
  have h0B : 0 ∉ insert N B := by
    simp only [mem_insert, not_or]
    exact ⟨hN.ne, fun h => (lt_irrefl 0) (mem_Ioo.mp (hB h)).1⟩
  simp [ordinaryDegree, chainIndex, map_sum, Finsupp.weight_single, card_consecPairs,
    card_insert_of_notMem h0B, card_insert_of_notMem hNB, nsmul_eq_mul] <;> omega

private noncomputable def signedChain (N : ℕ) (B : Finset ℕ) (c : ℝ) : MvPolynomial ℕ ℝ :=
  C ((-1) ^ #B * c) * chainProd (insert 0 (insert N B))

private lemma coeff_signedChain (N : ℕ) (B : Finset ℕ) (c : ℝ) (d : ℕ →₀ ℕ) :
    (signedChain N B c).coeff d =
      if chainIndex (insert 0 (insert N B)) = d then (-1) ^ #B * c else 0 := by
  rw [signedChain, chainProd_eq_monomial, coeff_C_mul, coeff_monomial]
  split_ifs <;> simp

private noncomputable def correctedWeight (Q θ μA μC : ℝ) (N : ℕ) (A C : Finset ℕ) (U V : Bool)
    (B : Finset ℕ) : ℝ :=
  retainedCoeff Q θ N A C U V B - (if B ⊆ A then μA else 0) - (if B ⊆ C then μC else 0)

private noncomputable def correctedWindow (Q θ μA μC : ℝ) (N : ℕ) (A C : Finset ℕ) (U V : Bool) :
    MvPolynomial ℕ ℝ := windowSum Q θ N A C U V - μA • ribbonPoly N A - μC • ribbonPoly N C

private lemma correctedWindow_eq_retained (Q θ μA μC : ℝ) {N : ℕ} (hN : 0 < N)
    {A C : Finset ℕ} (hA : A ⊆ Ioo 0 N) (hC : C ⊆ Ioo 0 N) (U V : Bool) :
    correctedWindow Q θ μA μC N A C U V =
      ∑ B ∈ (A ∪ C).powerset, signedChain N B (correctedWeight Q θ μA μC N A C U V B) := by
  rw [correctedWindow, windowSum_eq_sum_retained Q θ hN hA hC,
    ribbonPoly_eq_sum_subset (Y := A ∪ C) subset_union_left,
    ribbonPoly_eq_sum_subset (Y := A ∪ C) subset_union_right, smul_sum, smul_sum,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun B _ => ?_
  simp only [correctedWeight, signedChain, map_mul, map_pow, map_neg, map_one, map_sub, smul_eq_C_mul]
  split_ifs <;> (try simp only [map_zero, smul_zero, mul_zero, sub_zero]) <;> ring

/-- The real polynomial is an integer polynomial scaled by its top coefficient. -/
def WindowTopIntegral (D : ℝ) (F : MvPolynomial ℕ ℝ) : Prop :=
  ∃ P : MvPolynomial ℕ ℤ, F = C D * MvPolynomial.map (Int.castRingHom ℝ) P

private lemma WindowTopIntegral.coeff_multiple {D : ℝ} {F : MvPolynomial ℕ ℝ}
    (h : WindowTopIntegral D F) (d : ℕ →₀ ℕ) : ∃ k : ℤ, F.coeff d = D * k := by
  obtain ⟨P, rfl⟩ := h
  exact ⟨P.coeff d, by rw [coeff_C_mul, coeff_map] <;> rfl⟩

private def Multiple (D c : ℝ) : Prop := ∃ k : ℤ, c = D * k

private lemma multiple_neg {D c : ℝ} : Multiple D (-c) ↔ Multiple D c := by
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨-k, ?_⟩ <;> push_cast <;>
    linear_combination -hk

private lemma multiple_sub {D c c' : ℝ} (h : Multiple D c) (h' : Multiple D c') :
    Multiple D (c - c') := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨k', rfl⟩ := h'
  exact ⟨k - k', by push_cast; ring⟩

private lemma multiple_top (D : ℝ) : Multiple D D := ⟨1, by simp⟩

private lemma multiple_eq_zero {D c : ℝ} (hD : 0 < D) (hl : -D < c) (hr : c < D)
    (h : Multiple D c) : c = 0 := by
  obtain ⟨k, rfl⟩ := h
  have hk : k = 0 := by
    by_contra hk
    rcases lt_or_gt_of_ne hk with h | h
    · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [mul_le_mul_of_nonneg_left h' hD.le]
    · have h' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith [mul_le_mul_of_nonneg_left h' hD.le]
  simp [hk]

private lemma finest_multiple {Q θ μA μC D : ℝ} {N : ℕ} (hN : 0 < N) {A C : Finset ℕ}
    (hA : A ⊆ Ioo 0 N) (hC : C ⊆ Ioo 0 N) {U V : Bool}
    (h : WindowTopIntegral D (correctedWindow Q θ μA μC N A C U V)) :
    Multiple D (correctedWeight Q θ μA μC N A C U V (A ∪ C)) := by
  classical
  let S := A ∪ C
  let d := chainIndex (insert 0 (insert N S))
  obtain ⟨k, hk⟩ := h.coeff_multiple d
  have hS : S ⊆ Ioo 0 N := union_subset hA hC
  rw [correctedWindow_eq_retained Q θ μA μC hN hA hC, coeff_sum,
    sum_eq_single S] at hk
  · rw [coeff_signedChain, if_pos rfl] at hk
    refine ⟨(-1 : ℤ) ^ #S * k, ?_⟩
    push_cast
    have hsign : ((-1 : ℝ) ^ #S) * (-1) ^ #S = 1 := by
      rw [← mul_pow]; norm_num
    calc
      _ = (-1 : ℝ) ^ #S * (((-1 : ℝ) ^ #S) * correctedWeight Q θ μA μC N A C U V S) := by
        rw [← mul_assoc, hsign, one_mul]
      _ = _ := by rw [hk]; ring
  · intro B hB hne
    apply (coeff_signedChain N B _ d).trans
    apply if_neg
    intro he
    have hc := congrArg ordinaryDegree he
    rw [ordinaryDegree_chainIndex hN ((mem_powerset.mp hB).trans hS)] at hc
    change #B + 1 = ordinaryDegree (chainIndex (insert 0 (insert N S))) at hc
    rw [ordinaryDegree_chainIndex hN hS] at hc
    exact hne (eq_of_subset_of_card_le (mem_powerset.mp hB) (by omega))
  · intro hS'
    exact (hS' (mem_powerset.mpr subset_rfl)).elim

private noncomputable def pairIndex (x y : ℕ) : ℕ →₀ ℕ :=
  Finsupp.single x 1 + Finsupp.single y 1

private lemma chainIndex_singleton {N b : ℕ} (hb : 0 < b) (hbN : b < N) :
    chainIndex (insert 0 (insert N ({b} : Finset ℕ))) = pairIndex b (N - b) := by
  have h0 : consecPairs ({0, b} : Finset ℕ) = {(0, b)} := by
    rw [show ({0, b} : Finset ℕ) = insert b {0} by ext i; simp [or_comm],
      consecPairs_insert_top (mem_singleton_self 0) (by simp) hb, consecPairs_singleton]
    simp
  have he : insert 0 (insert N ({b} : Finset ℕ)) = insert N ({0, b} : Finset ℕ) := by
    ext i
    simp [or_left_comm]
  rw [chainIndex, he, consecPairs_insert_top (K := {0, b}) (by simp) (by simp [hb.le]) hbN,
    h0, sum_insert (by simp [hb.ne']), sum_singleton, Nat.sub_zero, pairIndex, add_comm]

private lemma cut_of_chainIndex_eq_pair {N x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y = N)
    {B : Finset ℕ} (hB : B ⊆ Ioo 0 N)
    (h : chainIndex (insert 0 (insert N B)) = pairIndex x y) :
    B = {x} ∨ B = {y} := by
  have hc := congrArg ordinaryDegree h
  rw [ordinaryDegree_chainIndex (by omega) hB] at hc
  have hd : ordinaryDegree (pairIndex x y) = 2 := by
    simp [ordinaryDegree, pairIndex, Finsupp.weight_single]
  rw [hd] at hc
  obtain ⟨b, rfl⟩ := card_eq_one.mp (by omega : #B = 1)
  obtain ⟨hb, hbN⟩ := mem_Ioo.mp (hB (mem_singleton_self b))
  rw [chainIndex_singleton hb hbN] at h
  have hv := congrArg (fun d : ℕ →₀ ℕ => d b) h
  by_cases hbx : b = x
  · exact Or.inl (by rw [hbx])
  by_cases hby : b = y
  · exact Or.inr (by rw [hby])
  simp [pairIndex, Finsupp.single_apply, hbx, hby, Ne.symm hbx, Ne.symm hby] at hv <;> omega

private noncomputable def singletonWeight (Q θ μA μC : ℝ) (N : ℕ) (A C : Finset ℕ) (U V : Bool)
    (x : ℕ) : ℝ :=
  if x ∈ A then
    if x ∈ C then (N : ℝ) * Q + (1 - (U.toNat : ℝ) - V.toNat) * θ - μA - μC
    else ((N : ℝ) - x) * Q + (1 - (U.toNat : ℝ)) * θ - μA
  else if x ∈ C then (x : ℝ) * Q + (1 - (V.toNat : ℝ)) * θ - μC else 0

private lemma correctedWeight_singleton {Q θ μA μC : ℝ} {N x : ℕ} (hx : 0 < x) (hxN : x < N)
    {A C : Finset ℕ} (hA : A ⊆ Ioo 0 N) (hC : C ⊆ Ioo 0 N) {U V : Bool}
    (hxS : x ∈ A ∪ C) :
    correctedWeight Q θ μA μC N A C U V {x} = singletonWeight Q θ μA μC N A C U V x := by
  have hxS' : ({x} : Finset ℕ) ⊆ A ∪ C := Finset.singleton_subset_iff.mpr hxS
  have hn : 0 < N := by omega
  by_cases ha : x ∈ A <;> by_cases hc : x ∈ C
  · rw [correctedWeight, retainedCoeff_eq Q θ hn hA hC hxS' U V (σ := N) (τ := 0)
      (Or.inl rfl) (by simpa [ha]) (Or.inl rfl) (by simpa [hc])]
    cases U <;> cases V <;> simp [singletonWeight, ha, hc, hn]
  · rw [correctedWeight, retainedCoeff_eq Q θ hn hA hC hxS' U V (σ := N) (τ := x)
      (Or.inl rfl) (by simpa [ha]) (Or.inr ⟨by simp, hc⟩) (by simp)]
    cases U <;> cases V <;>
      simp [singletonWeight, ha, hc, hx, hx.ne', hxN, Nat.cast_sub hxN.le]
  · rw [correctedWeight, retainedCoeff_eq Q θ hn hA hC hxS' U V (σ := x) (τ := 0)
      (Or.inr ⟨by simp, ha⟩) (by simp) (Or.inl rfl) (by simpa [hc])]
    cases U <;> cases V <;> simp [singletonWeight, ha, hc, hx, hxN.ne]
  · exact ((mem_union.mp hxS).elim ha hc).elim

private lemma quadratic_multiple {Q θ μA μC D : ℝ} {N x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y = N) {A C : Finset ℕ}
    (hA : A ⊆ Ioo 0 N) (hC : C ⊆ Ioo 0 N) {U V : Bool}
    (h : WindowTopIntegral D (correctedWindow Q θ μA μC N A C U V)) :
    Multiple D (singletonWeight Q θ μA μC N A C U V x +
      if x = y then 0 else singletonWeight Q θ μA μC N A C U V y) := by
  classical
  let S := A ∪ C
  let T : Finset (Finset ℕ) := {{x}, {y}}
  let d := pairIndex x y
  let w := correctedWeight Q θ μA μC N A C U V
  let s := singletonWeight Q θ μA μC N A C U V
  let f := fun B => (signedChain N B (w B)).coeff d
  have hN : 0 < N := by omega
  have hS : S ⊆ Ioo 0 N := union_subset hA hC
  have hsub : (T.filter (· ⊆ S)) ⊆ S.powerset := fun _ hB =>
    mem_powerset.mpr (mem_filter.mp hB).2
  have hsum : ∑ B ∈ S.powerset, f B = ∑ B ∈ T.filter (· ⊆ S), f B := by
    symm
    refine sum_subset hsub fun B hB hBT => ?_
    rw [show f B = (signedChain N B (w B)).coeff d by rfl, coeff_signedChain, if_neg]
    intro hidx
    have hh := cut_of_chainIndex_eq_pair hx hy hxy ((mem_powerset.mp hB).trans hS) hidx
    exact hBT (mem_filter.mpr ⟨by simpa [T] using hh, mem_powerset.mp hB⟩)
  have hs (b : ℕ) (hb : b = x ∨ b = y) :
      (if ({b} : Finset ℕ) ⊆ S then f {b} else 0) = -s b := by
    by_cases hbS : b ∈ S
    · have hi : chainIndex (insert 0 (insert N ({b} : Finset ℕ))) = d := by
        rcases hb with hb | hb
        · rw [hb, chainIndex_singleton hx (by omega), show N - x = y by omega]
        · rw [hb, chainIndex_singleton hy (by omega), show N - y = x by omega]
          simpa only [d, pairIndex] using
            add_comm (Finsupp.single y (1 : ℕ)) (Finsupp.single x (1 : ℕ))
      have hw := correctedWeight_singleton
        (Q := Q) (θ := θ) (μA := μA) (μC := μC) (U := U) (V := V)
        (hA := hA) (hC := hC) (mem_Ioo.mp (hS hbS)).1 (mem_Ioo.mp (hS hbS)).2 hbS
      simp only [f, w, s, Finset.singleton_subset_iff, hbS, if_true, coeff_signedChain, hi,
        card_singleton, pow_one, neg_one_mul, hw]
    · have ht := not_or.mp (by simpa [S, mem_union] using hbS : ¬(b ∈ A ∨ b ∈ C))
      simp [Finset.singleton_subset_iff, hbS, s, singletonWeight, ht.1, ht.2]
  have hsum' : ∑ B ∈ T.filter (· ⊆ S), f B =
      -(s x + if x = y then 0 else s y) := by
    rw [sum_filter]
    by_cases he : x = y
    · subst y
      simpa [T] using hs x (Or.inl rfl)
    · have hne : ({x} : Finset ℕ) ∉ ({{y}} : Finset (Finset ℕ)) := by simpa using he
      rw [show T = insert {x} {{y}} by rfl, sum_insert hne, sum_singleton,
        hs x (Or.inl rfl), hs y (Or.inr rfl), if_neg he, neg_add]
  have hi : Multiple D ((correctedWindow Q θ μA μC N A C U V).coeff d) :=
    h.coeff_multiple d
  rw [correctedWindow_eq_retained Q θ μA μC hN hA hC, coeff_sum] at hi
  change Multiple D (∑ B ∈ S.powerset, f B) at hi
  rw [hsum, hsum'] at hi
  exact multiple_neg.mp hi

private lemma paired_mismatch {D sx sy : ℝ} {x y : ℕ} {p : Prop} (hD : 0 < D)
    (hsx : 0 < sx ∧ sx < D) (hy : p → sy = 0 ∨ sy = D)
    (hsy : ¬p → 0 < sy ∧ sy < D)
    (h : Multiple D (sx + if x = y then 0 else sy)) :
    x ≠ y ∧ ¬p ∧ sx + sy = D := by
  have hxne : x ≠ y := by
    intro he
    simp only [he, if_true, add_zero] at h
    have hz := multiple_eq_zero hD (by linarith) hsx.2 h
    linarith
  rw [if_neg hxne] at h
  have hnp : ¬p := by
    intro hp
    have hs : Multiple D sx := by
      rcases hy hp with he | he
      · simpa [he] using h
      · have h' := multiple_sub h (multiple_top D)
        simpa [he] using h'
    have hz := multiple_eq_zero hD (by linarith) hsx.2 hs
    linarith
  have hsy' := hsy hnp
  have hres := multiple_eq_zero hD (by linarith : -D < sx + sy - D)
    (by linarith : sx + sy - D < D) (multiple_sub h (multiple_top D))
  exact ⟨hxne, hnp, by linarith⟩

private lemma singletonWeight_matched {Q θ μA μC D : ℝ} {N x : ℕ} {A C : Finset ℕ} {U V : Bool}
    (hD : (N : ℝ) * Q + (1 - (U.toNat : ℝ) - V.toNat) * θ - μA - μC = D)
    (hx : x ∈ A ↔ x ∈ C) :
    singletonWeight Q θ μA μC N A C U V x = 0 ∨
      singletonWeight Q θ μA μC N A C U V x = D := by
  by_cases ha : x ∈ A
  · exact Or.inr (by simp [singletonWeight, ha, hx.mp ha, hD])
  · have hc : x ∉ C := fun hc => ha (hx.mpr hc)
    exact Or.inl (by simp [singletonWeight, ha, hc])

private lemma cut_gap {Q θ : ℝ} (hθ : 0 < θ) (hθQ : θ < Q) {x y : ℕ} (h : x ≠ y) :
    (x : ℝ) * Q - (y : ℝ) * Q + θ ≠ 0 := by
  have hQ := hθ.trans hθQ
  rcases lt_or_gt_of_ne h with hl | hl
  · have hc : (x : ℝ) + 1 ≤ y := by exact_mod_cast (show x + 1 ≤ y by omega)
    have hh : (x : ℝ) * Q + Q ≤ (y : ℝ) * Q := by
      simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hc hQ.le
    linarith
  · have hc : (y : ℝ) + 1 ≤ x := by exact_mod_cast (show y + 1 ≤ x by omega)
    have hh : (y : ℝ) * Q + Q ≤ (x : ℝ) * Q := by
      simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hc hQ.le
    linarith

private lemma cut_mismatch {A C : Finset ℕ} {x : ℕ} (h : ¬(x ∈ A ↔ x ∈ C)) :
    (x ∈ A ∧ x ∉ C) ∨ (x ∉ A ∧ x ∈ C) := by
  by_cases ha : x ∈ A <;> by_cases hc : x ∈ C <;> simp_all

private lemma central_mismatch {Q θ μA μC D : ℝ} (hθ : 0 < θ) (hθQ : θ < Q) (hD : 0 < D)
    {N x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y = N) {A C : Finset ℕ}
    (hA : A ⊆ Ioo 0 N) (hC : C ⊆ Ioo 0 N) {U V : Bool}
    (hDform : (N : ℝ) * Q + (1 - (U.toNat : ℝ) - V.toNat) * θ - μA - μC = D)
    (hbound : ∀ b : ℕ, b = x ∨ b = y →
      (0 < ((N : ℝ) - b) * Q + (1 - (U.toNat : ℝ)) * θ - μA ∧
        ((N : ℝ) - b) * Q + (1 - (U.toNat : ℝ)) * θ - μA < D) ∧
      (0 < (b : ℝ) * Q + (1 - (V.toNat : ℝ)) * θ - μC ∧
        (b : ℝ) * Q + (1 - (V.toNat : ℝ)) * θ - μC < D))
    (h : WindowTopIntegral D (correctedWindow Q θ μA μC N A C U V))
    (hm : ¬(x ∈ A ↔ x ∈ C)) :
    (x ∈ A ∧ x ∉ C ∧ (1 - (U.toNat : ℝ) + V.toNat) * θ - μA + μC = 0) ∨
      (x ∉ A ∧ x ∈ C ∧ (1 + (U.toNat : ℝ) - V.toNat) * θ + μA - μC = 0) := by
  let s := singletonWeight Q θ μA μC N A C U V
  have hs (b : ℕ) (hb : b = x ∨ b = y) (hmb : ¬(b ∈ A ↔ b ∈ C)) : 0 < s b ∧ s b < D := by
    rcases cut_mismatch hmb with ⟨ha, hc⟩ | ⟨ha, hc⟩
    · simpa [s, singletonWeight, ha, hc] using (hbound b hb).1
    · simpa [s, singletonWeight, ha, hc] using (hbound b hb).2
  obtain ⟨hne, hmy, he⟩ := paired_mismatch hD (hs x (Or.inl rfl) hm)
    (singletonWeight_matched (x := y) (A := A) (C := C) hDform) (hs y (Or.inr rfl))
    (quadratic_multiple hx hy hxy hA hC h)
  have hN' : (N : ℝ) = (x : ℝ) + y := by exact_mod_cast hxy.symm
  rw [← hDform] at he
  rcases cut_mismatch hm with ⟨hax, hcx⟩ | ⟨hax, hcx⟩ <;>
    rcases cut_mismatch hmy with ⟨hay, hcy⟩ | ⟨hay, hcy⟩ <;>
    simp [s, singletonWeight, hax, hcx, hay, hcy, hN'] at he
  · exact Or.inl ⟨hax, hcx, by linear_combination he⟩
  · exact (cut_gap hθ hθQ hne.symm (by linear_combination he)).elim
  · exact (cut_gap hθ hθQ hne (by linear_combination he)).elim
  · exact Or.inr ⟨hax, hcx, by linear_combination he⟩

private lemma phase_mul_le {Q : ℝ} (hQ : 0 ≤ Q) {m k : ℕ} (h : m < k) :
    (m : ℝ) * Q + Q ≤ (k : ℝ) * Q := by
  have h' : (m : ℝ) + 1 ≤ k := by exact_mod_cast (show m + 1 ≤ k by omega)
  simpa [add_mul] using mul_le_mul_of_nonneg_right h' hQ

private lemma row_zero_mismatch {Q θ : ℝ} (hθ : 0 < θ) (hθQ : θ < Q) {N x : ℕ}
    (hx : 0 < x) (hxN : x < N) {A C : Finset ℕ}
    (hA : A ⊆ Ioo 0 N) (hC : C ⊆ Ioo 0 N) {U V : Bool}
    (h : WindowTopIntegral ((N : ℝ) * Q + (1 - (U.toNat : ℝ) - V.toNat) * θ)
      (windowSum Q θ N A C U V)) (hm : ¬(x ∈ A ↔ x ∈ C)) :
    (U = true ∧ V = false ∧ x ∈ A ∧ x ∉ C) ∨
      (U = false ∧ V = true ∧ x ∉ A ∧ x ∈ C) := by
  let y := N - x
  let D : ℝ := (N : ℝ) * Q + (1 - (U.toNat : ℝ) - V.toNat) * θ
  have hy : 0 < y := by omega
  have hxy : x + y = N := by omega
  have hN' : (N : ℝ) = (x : ℝ) + y := by exact_mod_cast hxy.symm
  have hQ := hθ.trans hθQ
  have hxQ : Q ≤ (x : ℝ) * Q := by simpa using phase_mul_le hQ.le hx
  have hyQ : Q ≤ (y : ℝ) * Q := by simpa using phase_mul_le hQ.le hy
  have hD : 0 < D := by
    cases U <;> cases V <;> simp [D, hN', add_mul, sub_mul] <;> linarith
  have hi : WindowTopIntegral D (correctedWindow Q θ 0 0 N A C U V) := by
    simpa [D, correctedWindow] using h
  have hb (b : ℕ) (hb : b = x ∨ b = y) :
      (0 < ((N : ℝ) - b) * Q + (1 - (U.toNat : ℝ)) * θ - 0 ∧
        ((N : ℝ) - b) * Q + (1 - (U.toNat : ℝ)) * θ - 0 < D) ∧
      (0 < (b : ℝ) * Q + (1 - (V.toNat : ℝ)) * θ - 0 ∧
        (b : ℝ) * Q + (1 - (V.toNat : ℝ)) * θ - 0 < D) := by
    rcases hb with rfl | rfl <;> cases U <;> cases V <;>
      simp [D, hN', add_mul, sub_mul] <;> exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩
  rcases central_mismatch hθ hθQ hD hx hy hxy hA hC (by simp [D]) hb hi hm with
    ⟨ha, hc, he⟩ | ⟨ha, hc, he⟩
  · left
    refine ⟨?_, ?_, ha, hc⟩ <;> cases U <;> cases V <;> norm_num at he ⊢ <;> linarith
  · right
    refine ⟨?_, ?_, ha, hc⟩ <;> cases U <;> cases V <;> norm_num at he ⊢ <;> linarith

private lemma largest_extra {A C : Finset ℕ} (h : ¬A ⊆ C) :
    ∃ z ∈ A, z ∉ C ∧ ∀ x ∈ A, x ∉ C → x ≤ z := by
  have hne : (A \ C).Nonempty := by
    by_contra he
    apply h
    intro x hx
    by_contra hc
    exact he ⟨x, mem_sdiff.mpr ⟨hx, hc⟩⟩
  let z := (A \ C).max' hne
  obtain ⟨hzA, hzC⟩ := mem_sdiff.mp ((A \ C).max'_mem hne)
  exact ⟨z, hzA, hzC, fun x hx hc => (A \ C).le_max' x (mem_sdiff.mpr ⟨hx, hc⟩)⟩

private lemma smallest_extra {A C : Finset ℕ} (h : ¬C ⊆ A) :
    ∃ z ∈ C, z ∉ A ∧ ∀ x ∈ C, x ∉ A → z ≤ x := by
  have hne : (C \ A).Nonempty := by
    by_contra he
    apply h
    intro x hx
    by_contra ha
    exact he ⟨x, mem_sdiff.mpr ⟨hx, ha⟩⟩
  let z := (C \ A).min' hne
  obtain ⟨hzC, hzA⟩ := mem_sdiff.mp ((C \ A).min'_mem hne)
  exact ⟨z, hzC, hzA, fun x hx ha => (C \ A).min'_le x (mem_sdiff.mpr ⟨hx, ha⟩)⟩

/-- `lem:oo-window-construction`, zero-end necessity, including the case in which the
quadratic coefficients allow a proper containment by reflected pairs. -/
theorem windowSum_cut_eq_of_topIntegral {Q θ : ℝ} (hθ : 0 < θ) (hθQ : θ < Q) {N : ℕ}
    (hN : 2 ≤ N) {A C : Finset ℕ} (hA : A ⊆ Ioo 0 N) (hC : C ⊆ Ioo 0 N) {U V : Bool}
    (h : WindowTopIntegral ((N : ℝ) * Q + (1 - (U.toNat : ℝ) - V.toNat) * θ)
      (windowSum Q θ N A C U V)) : A = C := by
  have hN₀ : 0 < N := by omega
  have hQ := hθ.trans hθQ
  have hd : 0 < (N : ℝ) * Q := mul_pos (by exact_mod_cast hN₀) hQ
  have hc {x : ℕ} (hx : x ∈ A ∪ C) (hm : ¬(x ∈ A ↔ x ∈ C)) :=
    row_zero_mismatch hθ hθQ (mem_Ioo.mp ((union_subset hA hC) hx)).1
      (mem_Ioo.mp ((union_subset hA hC) hx)).2 hA hC h hm
  apply Subset.antisymm
  · intro x hx
    by_contra hxc
    obtain ⟨hU, hV, -, -⟩ := (hc (mem_union_left _ hx) (by simp [hx, hxc])).resolve_right
      (fun h' => hxc h'.2.2.2)
    have hsub : C ⊆ A := by
      intro z hz
      by_contra hza
      rcases hc (mem_union_right _ hz) (by simp [hz, hza]) with h' | h'
      · exact hza h'.2.2.1
      · simp [hU] at h'
    obtain ⟨z, hzA, hzC, hzmax⟩ := largest_extra (A := A) (C := C) (fun hs => hxc (hs hx))
    obtain ⟨hz₀, hzN⟩ := mem_Ioo.mp (hA hzA)
    have hi : WindowTopIntegral ((N : ℝ) * Q) (correctedWindow Q θ 0 0 N A C true false) := by
      simpa [correctedWindow, hU, hV] using h
    have hw := finest_multiple hN₀ hA hC hi
    rw [correctedWeight, union_eq_left.mpr hsub, retainedCoeff_eq Q θ hN₀ hA hC
      (by exact subset_union_left) true false (σ := N) (τ := z)
      (Or.inl rfl) (fun _ hx' hxA => (hxA hx').elim) (Or.inr ⟨hzA, hzC⟩) hzmax] at hw
    simp [hzN, Nat.cast_sub hzN.le] at hw
    have hz₁ : (0 : ℝ) < z := by exact_mod_cast hz₀
    have hz₂ : (z : ℝ) < N := by exact_mod_cast hzN
    have hl := mul_pos (sub_pos.mpr hz₂) hQ
    have hr := mul_lt_mul_of_pos_right (show (N : ℝ) - z < N by linarith) hQ
    have := multiple_eq_zero hd (by linarith) hr hw
    linarith
  · intro x hx
    by_contra hxa
    obtain ⟨hU, hV, -, -⟩ := (hc (mem_union_right _ hx) (by simp [hx, hxa])).resolve_left
      (fun h' => hxa h'.2.2.1)
    have hsub : A ⊆ C := by
      intro z hz
      by_contra hzc
      rcases hc (mem_union_left _ hz) (by simp [hz, hzc]) with h' | h'
      · simp [hU] at h'
      · exact hzc h'.2.2.2
    obtain ⟨z, hzC, hzA, hzmin⟩ := smallest_extra (A := A) (C := C) (fun hs => hxa (hs hx))
    obtain ⟨hz₀, hzN⟩ := mem_Ioo.mp (hC hzC)
    have hi : WindowTopIntegral ((N : ℝ) * Q) (correctedWindow Q θ 0 0 N A C false true) := by
      simpa [correctedWindow, hU, hV] using h
    have hw := finest_multiple hN₀ hA hC hi
    rw [correctedWeight, union_eq_right.mpr hsub, retainedCoeff_eq Q θ hN₀ hA hC
      (by exact subset_union_right) false true (σ := z) (τ := 0)
      (Or.inr ⟨hzC, hzA⟩) hzmin (Or.inl rfl) (fun _ hx' hxC => (hxC hx').elim)] at hw
    simp [hz₀] at hw
    have hl := mul_pos (by exact_mod_cast hz₀ : (0 : ℝ) < z) hQ
    have hr := mul_lt_mul_of_pos_right (by exact_mod_cast hzN : (z : ℝ) < N) hQ
    have := multiple_eq_zero hd (by linarith) hr hw
    linarith

private lemma agree_of_interval_eq {A C : Finset ℕ} {l r x : ℕ}
    (h : A ∩ Ioo l r = C ∩ Ioo l r) (hx : x ∈ Ioo l r) : x ∈ A ↔ x ∈ C := by
  have he : x ∈ A ∩ Ioo l r ↔ x ∈ C ∩ Ioo l r := by rw [h]
  simpa [hx] using he

/-- `lem:oo-window-construction`, necessity for a first minimal end.  The literal common
last word supplies equality on `(a, a + m)`; the first word of `C` is recovered, not assumed. -/
theorem windowSum_one_end_cut_eq_of_topIntegral {Q θ : ℝ} (hθ : 0 < θ) (hθQ : θ < Q)
    {a m : ℕ} (hm : 0 < m) (hma : m < a) {A C : Finset ℕ}
    (hA : A ⊆ Ioo 0 (a + m)) (hC : C ⊆ Ioo 0 (a + m)) (haA : a ∉ A)
    (hLast : A ∩ Ioo a (a + m) = C ∩ Ioo a (a + m)) {e V : Bool} (he : a ∈ C ↔ e = true)
    (h : WindowTopIntegral ((a : ℝ) * Q + ((e.toNat : ℝ) - V.toNat) * θ)
      (windowSum Q θ (a + m) A C false V -
        ((m : ℝ) * Q + (1 - (e.toNat : ℝ)) * θ) • ribbonPoly (a + m) A)) : A = C.erase a := by
  let N := a + m
  let μ : ℝ := (m : ℝ) * Q + (1 - (e.toNat : ℝ)) * θ
  let D : ℝ := (a : ℝ) * Q + ((e.toNat : ℝ) - V.toNat) * θ
  let s := singletonWeight Q θ μ 0 N A C false V
  have hN : 0 < N := by omega
  have hQ := hθ.trans hθQ
  have haQ : Q ≤ (a : ℝ) * Q := by
    simpa using phase_mul_le hQ.le (show 0 < a by omega)
  have hmQ : Q ≤ (m : ℝ) * Q := by simpa using phase_mul_le hQ.le hm
  have hi : WindowTopIntegral D (correctedWindow Q θ μ 0 N A C false V) := by
    simpa [D, μ, N, correctedWindow] using h
  have hDform : (N : ℝ) * Q + (1 - (false.toNat : ℝ) - V.toNat) * θ - μ - 0 = D := by
    simp [N, μ, D, Nat.cast_add]
    ring
  have hD : 0 < D := by
    cases e <;> cases V <;> simp [D] <;> linarith
  have hbnd (b : ℕ) (hb : 0 < b) (hba : b < a) :
      (0 < ((N : ℝ) - b) * Q + (1 - (false.toNat : ℝ)) * θ - μ ∧
        ((N : ℝ) - b) * Q + (1 - (false.toNat : ℝ)) * θ - μ < D) ∧
      (0 < (b : ℝ) * Q + (1 - (V.toNat : ℝ)) * θ - 0 ∧
        (b : ℝ) * Q + (1 - (V.toNat : ℝ)) * θ - 0 < D) := by
    have hbQ : Q ≤ (b : ℝ) * Q := by simpa using phase_mul_le hQ.le hb
    have hbaQ := phase_mul_le hQ.le hba
    cases e <;> cases V <;>
      simp [N, D, μ, Nat.cast_add, sub_mul, add_mul] <;>
      exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩
  have hsmall (x : ℕ) (hx : 0 < x) (hxm : x ≤ m) : x ∈ A ↔ x ∈ C := by
    let y := N - x
    have hy : 0 < y := by omega
    have hxy : x + y = N := by omega
    have hxy' : x ≠ y := by omega
    have hsy : s y = 0 ∨ s y = D := by
      by_cases hxa : x = m
      · have hya : y = a := by omega
        rw [hya]
        by_cases hca : a ∈ C
        · right
          have he' := he.mp hca
          simp [s, singletonWeight, haA, hca, D, he']
        · left
          simp [s, singletonWeight, haA, hca]
      · exact singletonWeight_matched hDform (agree_of_interval_eq hLast (mem_Ioo.mpr ⟨by omega, by omega⟩))
    by_contra hnot
    obtain ⟨hsx, hsxD⟩ : 0 < s x ∧ s x < D := by
      rcases cut_mismatch hnot with ⟨ha, hc⟩ | ⟨ha, hc⟩
      · simpa [s, singletonWeight, ha, hc] using (hbnd x hx (by omega)).1
      · simpa [s, singletonWeight, ha, hc] using (hbnd x hx (by omega)).2
    have hq := quadratic_multiple hx hy hxy hA hC hi
    change Multiple D (s x + if x = y then 0 else s y) at hq
    rw [if_neg hxy'] at hq
    have hmx : Multiple D (s x) := by
      rcases hsy with h0 | hD'
      · simpa [h0] using hq
      · simpa [hD'] using multiple_sub hq (multiple_top D)
    have := multiple_eq_zero hD (by linarith) hsxD hmx
    linarith
  have hcentral (x : ℕ) (hmx : m < x) (hxa : x < a) (hnot : ¬(x ∈ A ↔ x ∈ C)) :
      x ∈ A ∧ x ∉ C ∧ e = true ∧ V = true ∧ m = 1 ∧ 2 * θ = Q := by
    let y := N - x
    have hy : 0 < y := by omega
    have hxy : x + y = N := by omega
    have hb (b : ℕ) (hb : b = x ∨ b = y) : 0 < b ∧ b < a := by
      rcases hb with rfl | rfl <;> constructor <;> omega
    rcases central_mismatch hθ hθQ hD (by omega) hy hxy hA hC hDform
      (fun b h' => hbnd b (hb b h').1 (hb b h').2) hi hnot with
      ⟨ha, hc, hr⟩ | ⟨ha, hc, hr⟩
    · have heV : e = true ∧ V = true := by
        cases e <;> cases V
        all_goals
          first
          | exact ⟨rfl, rfl⟩
          | simp only [μ, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one] at hr
            exfalso
            linarith
      have hhalf : 2 * θ = (m : ℝ) * Q := by
        simp [μ, heV.1, heV.2] at hr
        linarith
      have hm1 : m = 1 := by
        by_contra hn
        have h' : (2 : ℝ) * Q ≤ (m : ℝ) * Q := by
          simpa only [Nat.cast_one, one_mul, two_mul] using
            phase_mul_le hQ.le (show 1 < m by omega)
        linarith
      refine ⟨ha, hc, heV.1, heV.2, hm1, ?_⟩
      simpa [hm1] using hhalf
    · cases e <;> cases V <;>
        simp only [μ, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one] at hr <;>
        exfalso <;> linarith
  have hsub : C.erase a ⊆ A := by
    intro x hx
    obtain ⟨hxa, hxC⟩ := mem_erase.mp hx
    by_contra hxA
    obtain ⟨hx0, hxN⟩ := mem_Ioo.mp (hC hxC)
    by_cases hxm : x ≤ m
    · exact hxA ((hsmall x hx0 hxm).mpr hxC)
    by_cases hax : a < x
    · exact hxA ((agree_of_interval_eq hLast (mem_Ioo.mpr ⟨hax, hxN⟩)).mpr hxC)
    exact (hcentral x (by omega) (by omega) (by simp [hxA, hxC])).2.1 hxC
  apply Subset.antisymm _ hsub
  intro x hx
  apply mem_erase.mpr
  refine ⟨fun h' => haA (h' ▸ hx), ?_⟩
  by_contra hxc
  obtain ⟨z, hzA, hzC, hzmax⟩ :=
    largest_extra (A := A) (C := C) (fun hs => hxc (hs hx))
  obtain ⟨hz0, hzN⟩ := mem_Ioo.mp (hA hzA)
  have hzm : m < z := by
    by_contra h'
    exact hzC ((hsmall z hz0 (by omega)).mp hzA)
  have hza : z < a := by
    by_contra h'
    have hne : z ≠ a := fun he' => haA (he' ▸ hzA)
    exact hzC ((agree_of_interval_eq hLast (mem_Ioo.mpr ⟨by omega, hzN⟩)).mp hzA)
  obtain ⟨-, -, he', hV, -, -⟩ := hcentral z hzm hza (by simp [hzA, hzC])
  have hac := he.mpr he'
  have hsA : ¬(A ∪ C) ⊆ A := fun hh => haA (hh (mem_union_right _ hac))
  have hsC : ¬(A ∪ C) ⊆ C := fun hh => hzC (hh (mem_union_left _ hzA))
  have hamin : ∀ j ∈ A ∪ C, j ∉ A → a ≤ j := by
    intro j hj hjA
    have hjC := (mem_union.mp hj).resolve_left hjA
    by_cases hja : j = a
    · simp [hja]
    · exact (hjA (hsub (mem_erase.mpr ⟨hja, hjC⟩))).elim
  have hfin := finest_multiple hN hA hC hi
  rw [correctedWeight, retainedCoeff_eq Q θ hN hA hC subset_rfl false V
    (σ := a) (τ := z) (Or.inr ⟨mem_union_right _ hac, haA⟩) hamin
    (Or.inr ⟨mem_union_left _ hzA, hzC⟩)
    (fun j hj hjC => hzmax j ((mem_union.mp hj).resolve_right hjC) hjC)] at hfin
  have hfin' : Multiple D (((a : ℝ) - z) * Q + θ) := by
    simpa [hza, hz0.ne', hsA, hsC, Nat.cast_sub hza.le] using hfin
  have hzQ : Q ≤ (z : ℝ) * Q := by simpa using phase_mul_le hQ.le hz0
  have hpos : 0 < ((a : ℝ) - z) * Q + θ :=
    add_pos (mul_pos (sub_pos.mpr (by exact_mod_cast hza)) hQ) hθ
  have hlt : ((a : ℝ) - z) * Q + θ < D := by
    simp [D, he', hV, sub_mul]
    linarith
  have := multiple_eq_zero hD (by linarith) hlt hfin'
  linarith

/-- `lem:oo-window-construction`, necessity for two minimal ends.  Only the two structural
seams may differ. -/
theorem windowSum_two_end_cut_eq_of_topIntegral {Q θ : ℝ} (hθ : 0 < θ) (hθQ : θ < Q)
    {a m : ℕ} (hm : 0 < m) (hma : m < a) {A C : Finset ℕ}
    (hA : A ⊆ Ioo 0 (a + m)) (hC : C ⊆ Ioo 0 (a + m)) (haA : a ∉ A) (hmC : m ∉ C)
    (hFirst : A ∩ Ioo 0 m = C ∩ Ioo 0 m) (hLast : A ∩ Ioo a (a + m) = C ∩ Ioo a (a + m))
    {u v : Bool} (hu : m ∈ A ↔ u = true) (hv : a ∈ C ↔ v = true)
    (h : WindowTopIntegral (((a : ℝ) - m) * Q + ((u.toNat : ℝ) + v.toNat - 1) * θ)
      (windowSum Q θ (a + m) A C false false -
        ((m : ℝ) * Q + (1 - (v.toNat : ℝ)) * θ) • ribbonPoly (a + m) A -
        ((m : ℝ) * Q + (1 - (u.toNat : ℝ)) * θ) • ribbonPoly (a + m) C)) :
    A.erase m = C.erase a := by
  let N := a + m
  let μA : ℝ := (m : ℝ) * Q + (1 - (v.toNat : ℝ)) * θ
  let μC : ℝ := (m : ℝ) * Q + (1 - (u.toNat : ℝ)) * θ
  let D : ℝ := ((a : ℝ) - m) * Q + ((u.toNat : ℝ) + v.toNat - 1) * θ
  have hN : 0 < N := by omega
  have hQ := hθ.trans hθQ
  have hmaQ := phase_mul_le hQ.le hma
  have hi : WindowTopIntegral D (correctedWindow Q θ μA μC N A C false false) := h
  have hDform : (N : ℝ) * Q + (1 - (false.toNat : ℝ) - false.toNat) * θ - μA - μC = D := by
    simp [N, μA, μC, D, Nat.cast_add]
    ring
  have hD : 0 < D := by
    cases u <;> cases v <;> simp [D, sub_mul] <;> linarith
  have hcentral (x : ℕ) (hmx : m < x) (hxa : x < a) (hnot : ¬(x ∈ A ↔ x ∈ C)) :
      (x ∈ A ∧ x ∉ C ∧ u = true ∧ v = false) ∨
        (x ∉ A ∧ x ∈ C ∧ u = false ∧ v = true) := by
    let y := N - x
    have hy : 0 < y := by omega
    have hxy : x + y = N := by omega
    have hbnd (b : ℕ) (hb : b = x ∨ b = y) :
        (0 < ((N : ℝ) - b) * Q + (1 - (false.toNat : ℝ)) * θ - μA ∧
          ((N : ℝ) - b) * Q + (1 - (false.toNat : ℝ)) * θ - μA < D) ∧
        (0 < (b : ℝ) * Q + (1 - (false.toNat : ℝ)) * θ - μC ∧
          (b : ℝ) * Q + (1 - (false.toNat : ℝ)) * θ - μC < D) := by
      have hmb : m < b := by rcases hb with rfl | rfl <;> omega
      have hba : b < a := by rcases hb with rfl | rfl <;> omega
      have hmbQ := phase_mul_le hQ.le hmb
      have hbaQ := phase_mul_le hQ.le hba
      cases u <;> cases v <;>
        simp [N, D, μA, μC, Nat.cast_add, sub_mul, add_mul] <;>
        exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩
    rcases central_mismatch hθ hθQ hD (by omega) hy hxy hA hC hDform hbnd hi hnot with
      ⟨hxA, hxC, hr⟩ | ⟨hxA, hxC, hr⟩
    · left
      refine ⟨hxA, hxC, ?_, ?_⟩ <;> cases u <;> cases v <;>
        norm_num [μA, μC] at hr ⊢ <;> linarith
    · right
      refine ⟨hxA, hxC, ?_, ?_⟩ <;> cases u <;> cases v <;>
        norm_num [μA, μC] at hr ⊢ <;> linarith
  have hloc {x : ℕ} (hx : x ∈ A ∪ C) (hxA : ¬(x ∈ A ↔ x ∈ C)) (hxm : x ≠ m) (hxa : x ≠ a) :
      m < x ∧ x < a := by
    obtain ⟨hx0, hxN⟩ := mem_Ioo.mp ((union_subset hA hC) hx)
    by_cases hxm' : x < m
    · exact (hxA (agree_of_interval_eq hFirst (mem_Ioo.mpr ⟨hx0, hxm'⟩))).elim
    by_cases hax' : a < x
    · exact (hxA (agree_of_interval_eq hLast (mem_Ioo.mpr ⟨hax', hxN⟩))).elim
    exact ⟨by omega, by omega⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨hxm, hxA⟩ := mem_erase.mp hx
    have hxa : x ≠ a := fun he => haA (he ▸ hxA)
    apply mem_erase.mpr
    refine ⟨hxa, ?_⟩
    by_contra hxC
    have hx' : ¬(x ∈ A ↔ x ∈ C) := by simp [hxA, hxC]
    obtain ⟨hmx, hax⟩ := hloc (mem_union_left _ hxA) hx' hxm hxa
    obtain ⟨-, -, hu', hv'⟩ := (hcentral x hmx hax hx').resolve_right (fun hr => hr.1 hxA)
    have hsub : C ⊆ A := by
      intro j hjC
      by_contra hjA
      have hj' : ¬(j ∈ A ↔ j ∈ C) := by simp [hjA, hjC]
      have hja : j ≠ a := by
        intro he
        have := hv.mp (he ▸ hjC)
        simp [hv'] at this
      obtain ⟨hmj, haj⟩ := hloc (mem_union_right _ hjC) hj'
        (fun he => hmC (he ▸ hjC)) hja
      rcases hcentral j hmj haj hj' with hl | hr
      · exact hjA hl.1
      · simp [hu'] at hr
    obtain ⟨z, hzA, hzC, hzmax⟩ :=
      largest_extra (A := A) (C := C) (fun hs => hxC (hs hxA))
    have hmz : m < z := hmx.trans_le (hzmax x hxA hxC)
    obtain ⟨-, hza⟩ := hloc (mem_union_left _ hzA) (by simp [hzA, hzC]) hmz.ne'
      (fun he => haA (he ▸ hzA))
    have hzN : z < N := by omega
    have hnsub : ¬A ⊆ C := fun hs => hzC (hs hzA)
    have hfin := finest_multiple hN hA hC hi
    rw [correctedWeight, union_eq_left.mpr hsub, retainedCoeff_eq Q θ hN hA hC
      subset_union_left false false (σ := N) (τ := z)
      (Or.inl rfl) (fun _ hj h' => (h' hj).elim) (Or.inr ⟨hzA, hzC⟩) hzmax] at hfin
    have hfin' : Multiple D (((a : ℝ) - z) * Q) := by
      have he : ((N : ℝ) - z) * Q + θ - μA = ((a : ℝ) - z) * Q := by
        simp [N, μA, hv', Nat.cast_add]
        ring
      simpa [hzN, Nat.cast_sub hzN.le, hnsub, he] using hfin
    have hpos : 0 < ((a : ℝ) - z) * Q := mul_pos (sub_pos.mpr (by exact_mod_cast hza)) hQ
    have hlt : ((a : ℝ) - z) * Q < D := by
      simp [D, hu', hv']
      apply mul_lt_mul_of_pos_right _ hQ
      have : (m : ℝ) < z := by exact_mod_cast hmz
      linarith
    have := multiple_eq_zero hD (by linarith) hlt hfin'
    linarith
  · intro x hx
    obtain ⟨hxa, hxC⟩ := mem_erase.mp hx
    have hxm : x ≠ m := fun he => hmC (he ▸ hxC)
    apply mem_erase.mpr
    refine ⟨hxm, ?_⟩
    by_contra hxA
    have hx' : ¬(x ∈ A ↔ x ∈ C) := by simp [hxA, hxC]
    obtain ⟨hmx, hax⟩ := hloc (mem_union_right _ hxC) hx' hxm hxa
    obtain ⟨-, -, hu', hv'⟩ := (hcentral x hmx hax hx').resolve_left (fun hl => hl.2.1 hxC)
    have hsub : A ⊆ C := by
      intro j hjA
      by_contra hjC
      have hj' : ¬(j ∈ A ↔ j ∈ C) := by simp [hjA, hjC]
      have hjm : j ≠ m := by
        intro he
        have := hu.mp (he ▸ hjA)
        simp [hu'] at this
      obtain ⟨hmj, haj⟩ := hloc (mem_union_left _ hjA) hj' hjm
        (fun he => haA (he ▸ hjA))
      rcases hcentral j hmj haj hj' with hl | hr
      · simp [hv'] at hl
      · exact hjC hr.2.1
    obtain ⟨z, hzC, hzA, hzmin⟩ :=
      smallest_extra (A := A) (C := C) (fun hs => hxA (hs hxC))
    have hza : z < a := (hzmin x hxC hxA).trans_lt hax
    obtain ⟨hmz, -⟩ := hloc (mem_union_right _ hzC) (by simp [hzA, hzC])
      (fun he => hmC (he ▸ hzC)) hza.ne
    have hz0 : 0 < z := by omega
    have hnsub : ¬C ⊆ A := fun hs => hzA (hs hzC)
    have hfin := finest_multiple hN hA hC hi
    rw [correctedWeight, union_eq_right.mpr hsub, retainedCoeff_eq Q θ hN hA hC
      subset_union_right false false (σ := z) (τ := 0)
      (Or.inr ⟨hzC, hzA⟩) hzmin (Or.inl rfl) (fun _ hj h' => (h' hj).elim)] at hfin
    have hfin' : Multiple D (((z : ℝ) - m) * Q) := by
      have he : (z : ℝ) * Q + θ - μC = ((z : ℝ) - m) * Q := by
        simp [μC, hu']
        ring
      simpa [hz0, hnsub, he] using hfin
    have hpos : 0 < ((z : ℝ) - m) * Q := mul_pos (sub_pos.mpr (by exact_mod_cast hmz)) hQ
    have hlt : ((z : ℝ) - m) * Q < D := by
      simp [D, hu', hv']
      apply mul_lt_mul_of_pos_right _ hQ
      have : (z : ℝ) < a := by exact_mod_cast hza
      linarith
    have := multiple_eq_zero hD (by linarith) hlt hfin'
    linarith

end SkewPeriodComparison
