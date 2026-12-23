/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.Defs

/-!
# Paired inventories and specialization

In `lem:responses`, two off-grid derivatives followed by grid specialization can only
see coarsenings whose two off-grid gaps are the differentiated lengths. Grouping by gap
multiset makes the paired hypothesis applicable even when those lengths coincide.
-/

namespace SkewRibbonTensor

open SkewRibbonCoarsenings SkewRibbonAYB MvPolynomial

private theorem pderiv_hgen_eq (a : ℕ+) (q : ℕ) :
    pderiv a (hgen q) = if q = (a : ℕ) then 1 else 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [hgen, a.pos.ne]
  · have hgen_q : hgen q = (X (⟨q, hq⟩ : ℕ+) : Lam) := by rw [hgen, dite_eq_left hq]
    rw [hgen_q]
    by_cases h : q = (a : ℕ)
    · rw [ite_eq_left h, show (⟨q, hq⟩ : ℕ+) = a from Subtype.ext h, pderiv_X_self]
    · rw [ite_eq_right h]
      exact pderiv_X_of_ne (i := a) (j := (⟨q, hq⟩ : ℕ+))
        (fun he => h (congrArg (fun z : ℕ+ => (z : ℕ)) he))

private theorem pderiv_gap_prod (a : ℕ+) (L : Multiset ℕ) :
    pderiv a (L.map hgen).prod = L.count (a : ℕ) • ((L.erase (a : ℕ)).map hgen).prod := by
  induction L using Multiset.induction with
  | empty => simp
  | cons q L ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, pderiv_mul, pderiv_hgen_eq, ih]
    by_cases hq : q = (a : ℕ)
    · subst q
      by_cases ha : (a : ℕ) ∈ L
      · have hprod : hgen (a : ℕ) * ((L.erase (a : ℕ)).map hgen).prod = (L.map hgen).prod := by
          simpa only [Multiset.map_cons, Multiset.prod_cons] using
            congrArg (fun T : Multiset ℕ => (T.map hgen).prod) (Multiset.cons_erase ha)
        simp only [ite_true, one_mul, Multiset.erase_cons_head, Multiset.count_cons_self,
          nsmul_eq_mul]
        rw [← hprod]
        push_cast
        ring
      · simp [Multiset.count_eq_zero.mpr ha]
    · simp [hq, Ne.symm hq, nsmul_eq_mul]
      ring

/-- Two off-grid derivatives of the signed difference vanish at any specialization that kills
all off-grid generators, provided the two marked residues have nonconstant columns. -/
theorem paired_pderiv_pderiv_eq_zero {N d m : ℕ} {F G : Finset ℕ}
    (hN : 0 < N) (hF : IsCutSet N F) (hG : IsCutSet N G) (hpaired : PairedEq N d m F G)
    {A : Type*} [CommRing A] (φ : Lam →+* A) (hφ : ∀ q, ¬ d ∣ q → φ (hgen q) = 0)
    (a b : ℕ+) (ha : ¬ d ∣ (a : ℕ)) (hb : ¬ d ∣ (b : ℕ))
    (haCol : ¬ IsColConst d m F ((a : ℕ) % d)) (hbCol : ¬ IsColConst d m F ((b : ℕ) % d)) :
    φ (pderiv b (pderiv a (signedChi N F - signedChi N G))) = 0 := by
  classical
  let f : Multiset ℕ → A := fun L =>
    φ (pderiv b (pderiv a ((-1 : Lam) ^ (L.card - 1) * (L.map hgen).prod)))
  have hsum (S : Finset ℕ) (hS : IsCutSet N S) :
      φ (pderiv b (pderiv a (signedChi N S))) =
        ∑ p : Nat.Partition N, mult N S p.parts • f p.parts := by
    rw [signedChi_eq_sum hN hS, map_sum, map_sum, map_sum]
    simpa only [← mult_eq_orderCount hN hS] using sum_powerset_gaps hN hS f
  have hmarks (L : Multiset ℕ) (hne : f L ≠ 0) :
      (L.filter fun q => ¬ d ∣ q).card = 2 ∧
        ∀ q ∈ L, ¬ d ∣ q → q = (a : ℕ) ∨ q = (b : ℕ) := by
    let La := L.erase (a : ℕ)
    let Lab := La.erase (b : ℕ)
    have hform : f L = φ (C ((-1 : ℤ) ^ (L.card - 1))) *
        (L.count (a : ℕ) • (La.count (b : ℕ) • (Lab.map (φ ∘ hgen)).prod)) := by
      dsimp only [f, La, Lab]
      rw [show (-1 : Lam) ^ (L.card - 1) = C ((-1 : ℤ) ^ (L.card - 1)) by simp,
        pderiv_C_mul, pderiv_C_mul, pderiv_gap_prod, map_nsmul, pderiv_gap_prod,
        map_mul, map_nsmul, map_nsmul, map_multiset_prod, Multiset.map_map]
    rw [hform] at hne
    have haL : (a : ℕ) ∈ L := by
      by_contra h; exact hne (by rw [Multiset.count_eq_zero.mpr h, zero_nsmul, mul_zero])
    have hbLa : (b : ℕ) ∈ La := by
      by_contra h
      exact hne (by rw [Multiset.count_eq_zero.mpr h, zero_nsmul, nsmul_zero, mul_zero])
    have hLab : ∀ q ∈ Lab, d ∣ q := by
      intro q hq
      by_contra hnd
      have hp : (Lab.map (φ ∘ hgen)).prod = 0 :=
        Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨q, hq, hφ q hnd⟩)
      exact hne (by rw [hp, nsmul_zero, nsmul_zero, mul_zero])
    have hL : L = (a : ℕ) ::ₘ (b : ℕ) ::ₘ Lab := by
      rw [show (b : ℕ) ::ₘ Lab = La from Multiset.cons_erase hbLa]
      exact (Multiset.cons_erase haL).symm
    constructor
    · have hnil : (Lab.filter fun q => ¬ d ∣ q) = 0 :=
        Multiset.filter_eq_nil.mpr (fun q hq hnd => hnd (hLab q hq))
      simp [hL, ha, hb, hnil]
    · intro q hq hnd
      rw [hL, Multiset.mem_cons, Multiset.mem_cons] at hq
      rcases hq with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hnd (hLab q h)).elim
  rw [map_sub, map_sub, map_sub, hsum F hF, hsum G hG, sub_eq_zero]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : f p.parts = 0
  · simp [hp]
  · obtain ⟨hcard, hmark⟩ := hmarks p.parts hp
    rw [hpaired p.parts (fun q hq => p.parts_pos hq) p.parts_sum hcard (fun q hq hnd => by
      rcases hmark q hq hnd with rfl | rfl
      · exact haCol
      · exact hbCol)]

end SkewRibbonTensor
