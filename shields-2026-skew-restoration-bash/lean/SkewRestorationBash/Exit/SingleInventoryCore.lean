/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulDegree
import SkewCoframeRigidity.FixedCap.Factor

/-!
# Recovering a multiset of irreducibles from its logarithmic derivative

If two finite multisets of irreducibles, none dividing its own derivative and no two distinct
members associated, have equal logarithmic derivatives of their products, the multisets agree.
-/

namespace SkewRestorationBash

namespace InvCore

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]

theorem mul_deriv_pow (D : R → R) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (s : R) (n : ℕ) :
    s * D (s ^ n) = (n : R) * s ^ n * D s := by
  induction n with
  | zero =>
    have h1 : D 1 = 0 := by have := hD 1 1; simp at this; exact this
    simp [h1]
  | succ n ih =>
    rw [pow_succ, hD]
    push_cast
    linear_combination s * ih

theorem exponent_eq (D : R → R) (hD : ∀ a b, D (a * b) = a * D b + b * D a) {s P₀ Q₀ : R}
    (hs : Prime s) (hDs : ¬ s ∣ D s) (hP : ¬ s ∣ P₀) (hQ : ¬ s ∣ Q₀) {a b : ℕ}
    (h : s ^ b * Q₀ * D (s ^ a * P₀) = s ^ a * P₀ * D (s ^ b * Q₀)) : a = b := by
  by_contra hab
  have h0 : s ≠ 0 := hs.ne_zero
  have e1 := hD (s ^ a) P₀
  have e2 := hD (s ^ b) Q₀
  have ha := mul_deriv_pow D hD s a
  have hb := mul_deriv_pow D hD s b
  have key : s ^ (a + b) * (((a : R) - b) * D s * P₀ * Q₀) =
      s ^ (a + b) * (s * (P₀ * D Q₀ - Q₀ * D P₀)) := by
    have := congrArg (fun x => s * x) h
    simp only [e1, e2] at this
    rw [pow_add]
    linear_combination this - (s ^ b * Q₀ * P₀) * ha + (s ^ a * P₀ * Q₀) * hb
  have key2 := mul_left_cancel₀ (pow_ne_zero _ h0) key
  have hdvd : s ∣ ((a : R) - b) * D s * P₀ * Q₀ := ⟨_, key2⟩
  have hu : IsUnit ((a : R) - b) := by
    have hq : ((a : ℚ) - b) ≠ 0 := by
      intro h'; exact hab (by exact_mod_cast sub_eq_zero.mp h')
    have : ((a : R) - b) = algebraMap ℚ R ((a : ℚ) - b) := by simp
    rw [this]
    exact (isUnit_iff_ne_zero.mpr hq).map _
  rcases hs.dvd_or_dvd hdvd with h1 | h1
  · rcases hs.dvd_or_dvd h1 with h2 | h2
    · rcases hs.dvd_or_dvd h2 with h3 | h3
      · -- s divides an integer, so s is a unit
        exact hs.not_isUnit (isUnit_of_dvd_unit h3 hu)
      · exact hDs h3
    · exact hP h2
  · exact hQ h1

theorem prod_split [DecidableEq R] (M : Multiset R) (s : R) :
    M.prod = s ^ M.count s * (M.filter (· ≠ s)).prod := by
  conv_lhs => rw [← Multiset.filter_add_not (· = s) M]
  rw [Multiset.prod_add, Multiset.filter_eq' M s, Multiset.prod_replicate]

theorem not_dvd_rest [DecidableEq R] {M : Multiset R} {s : R} (hs : Prime s)
    (hirr : ∀ t ∈ M, Irreducible t) (hassoc : ∀ t ∈ M, Associated s t → s = t) :
    ¬ s ∣ (M.filter (· ≠ s)).prod := by
  intro h
  obtain ⟨t, ht, hdt⟩ := hs.exists_mem_multiset_dvd h
  have htM := Multiset.mem_of_mem_filter ht
  have hne := (Multiset.mem_filter.mp ht).2
  have := hassoc t htM (associated_of_dvd_dvd hdt (hs.irreducible.dvd_symm (hirr t htM) hdt))
  exact hne this.symm

theorem eq_of_logDeriv [UniqueFactorizationMonoid R] [DecidableEq R] (D : R → R)
    (hD : ∀ a b, D (a * b) = a * D b + b * D a) (Ms Mt : Multiset R)
    (hirr : ∀ s ∈ Ms + Mt, Irreducible s) (hDs : ∀ s ∈ Ms + Mt, ¬ s ∣ D s)
    (hassoc : ∀ s ∈ Ms + Mt, ∀ t ∈ Ms + Mt, Associated s t → s = t)
    (h : Mt.prod * D Ms.prod = Ms.prod * D Mt.prod) : Ms = Mt := by
  refine Multiset.ext.mpr fun s => ?_
  by_cases hs : s ∈ Ms + Mt
  · have hp : Prime s := (hirr s hs).prime
    have hMs : ∀ t ∈ Ms, Irreducible t := fun t ht => hirr t (Multiset.mem_add.mpr (Or.inl ht))
    have hMt : ∀ t ∈ Mt, Irreducible t := fun t ht => hirr t (Multiset.mem_add.mpr (Or.inr ht))
    have hAs : ∀ t ∈ Ms, Associated s t → s = t := fun t ht =>
      hassoc s hs t (Multiset.mem_add.mpr (Or.inl ht))
    have hAt : ∀ t ∈ Mt, Associated s t → s = t := fun t ht =>
      hassoc s hs t (Multiset.mem_add.mpr (Or.inr ht))
    refine exponent_eq D hD hp (hDs s hs) (not_dvd_rest hp hMs hAs) (not_dvd_rest hp hMt hAt) ?_
    rw [← prod_split, ← prod_split]
    exact h
  · rw [Multiset.count_eq_zero_of_notMem (fun h' => hs (Multiset.mem_add.mpr (Or.inl h'))),
      Multiset.count_eq_zero_of_notMem (fun h' => hs (Multiset.mem_add.mpr (Or.inr h')))]


open MvPolynomial in
/-- A multiset of irreducible skew Schur polynomials is recovered from the logarithmic derivative
of its product in a variable whose derivative of each member is nonzero and free of it. -/
theorem schur_multiset_eq (v : ℕ+) (Ms Mt : Multiset (MvPolynomial ℕ+ ℚ))
    (hirr : ∀ s ∈ Ms + Mt, Irreducible s) (hdeg : ∀ s ∈ Ms + Mt, 1 ≤ s.degreeOf v)
    (hder : ∀ s ∈ Ms + Mt, pderiv v s ≠ 0 ∧ (pderiv v s).degreeOf v = 0)
    (hassoc : ∀ s ∈ Ms + Mt, ∀ t ∈ Ms + Mt, Associated s t → s = t)
    (h : Mt.prod * pderiv v Ms.prod = Ms.prod * pderiv v Mt.prod) : Ms = Mt := by
  classical
  refine eq_of_logDeriv (fun p => pderiv v p) (fun a b => by
      simp [Derivation.leibniz, mul_comm]) Ms Mt hirr (fun s hs hd => ?_) hassoc h
  obtain ⟨hne, h0⟩ := hder s hs
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := fun h' => hne (by rw [hk, h', mul_zero])
  have := degreeOf_mul_eq (hirr s hs).ne_zero hk0 (n := v)
  have h1 := hdeg s hs
  rw [← hk, h0] at this
  omega

open SkewCofactorIndependence SkewCoframeRigidity MvPolynomial in
/-- Associated connected skew Schur polynomials are equal. -/
theorem connected_schur_eq_of_associated {n m : ℕ} (D : BetaDiagram (n + 1))
    (E : BetaDiagram (m + 1)) (hD : D.Connected) (hE : E.Connected)
    (h : Associated D.schur E.schur) : D.schur = E.schur := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨a, ha, huC⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  have he : E.schur = C a * D.schur := by rw [← hu, huC, mul_comm]
  have h1 := FixedCap.schur_const_mul_eq_one D E ha.ne_zero he
  simpa only [h1, map_one, one_mul] using he.symm

end InvCore

end SkewRestorationBash
