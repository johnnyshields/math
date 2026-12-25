/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CoreA.GenericPoint

/-!
# The first insertion: a rational signed basis

In `lem:sign-installations` the space of `eq:first-insertion` is a rational linear space.  The
signed indicators of `exists_signed_basis_of_firstInsertion` have rational entries, and the
coefficient of an indicator in a rational list is read at one of the positions of that indicator,
so it is rational too.

* `firstInsertionSpace`: the rational space of `eq:first-insertion`.
* `exists_rational_signed_basis_of_firstInsertion`: it has a rational basis of nonzero signed
  indicators with disjoint supports.
-/

namespace SkewExistenceAyb

open Finset SkewGluing
open PowerSeries (coeff)

/-- **The space of `eq:first-insertion`**, as a rational linear space. -/
def firstInsertionSpace {E : Diagram} (hE : IsConnectedSkew E) (N : ℕ)
    (S : Finset (Fin (N + 1))) : Submodule ℚ (S → ℚ) where
  carrier := {Z | FirstInsertion hE N S Z}
  zero_mem' := by simp [FirstInsertion]
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, FirstInsertion] at hx hy ⊢
    simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib, hx, hy, add_zero]
  smul_mem' a x hx := by
    simp only [Set.mem_ofPred_eq, FirstInsertion] at hx ⊢
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← mul_sum]
    simp only [← mul_assoc, hx, mul_zero]

@[simp]
theorem mem_firstInsertionSpace {E : Diagram} {hE : IsConnectedSkew E} {N : ℕ}
    {S : Finset (Fin (N + 1))} {Z : S → ℚ} :
    Z ∈ firstInsertionSpace hE N S ↔ FirstInsertion hE N S Z :=
  Iff.rfl

/-- **The space of `eq:first-insertion` has a rational basis of signed indicators** with disjoint
supports. -/
theorem exists_rational_signed_basis_of_firstInsertion {E : Diagram} (hE : IsConnectedSkew E)
    {N : ℕ} (hN : span E = N) (hN0 : 0 < N) (hAB : Disjoint (boundaryY E) (boundaryX E))
    {A S : Finset (Fin (N + 1))} (hA : ∀ j, j ∈ A ↔ j.val ∈ boundaryY E)
    (hSm : ∀ j, j ∈ S ↔ j.val ∉ boundaryY E ∧ j.val ∉ boundaryX E) :
    ∃ B : Finset (S → ℚ),
      (∀ Z ∈ B, Z ≠ 0) ∧
      (∀ Z ∈ B, ∀ i, Z i = 0 ∨ Z i = 1 ∨ Z i = -1) ∧
      (∀ Z ∈ B, ∀ Z' ∈ B, Z ≠ Z' → ∀ i, Z i = 0 ∨ Z' i = 0) ∧
      LinearIndependent ℚ (fun Z : B => (Z : S → ℚ)) ∧
      Submodule.span ℚ (B : Set (S → ℚ)) = firstInsertionSpace hE N S := by
  classical
  obtain ⟨b, h1, h2, h3, h4⟩ :=
    exists_signed_basis_of_firstInsertion hE hN hN0 hAB hA hSm
  have inj : Function.Injective (algebraMap ℚ HField) := (algebraMap ℚ HField).injective
  choose r hr hre using h3
  set B : Finset (S → ℚ) := (b.attach.image fun e => r e.1 e.2).filter (· ≠ 0) with hB
  have mem : ∀ Z ∈ B, Z ≠ 0 ∧ ∃ e, ∃ he : e ∈ b, r e he = Z := by
    intro Z hZ
    rw [hB, mem_filter, mem_image] at hZ
    obtain ⟨⟨e, -, h⟩, h0⟩ := hZ
    exact ⟨h0, e.1, e.2, h⟩
  have signed : ∀ Z ∈ B, ∀ i, Z i = 0 ∨ Z i = 1 ∨ Z i = -1 := by
    intro Z hZ i
    obtain ⟨-, e, he, rfl⟩ := mem Z hZ
    have h := h1 e he i
    rw [congrFun (hre e he) i] at h
    rcases h with h | h | h
    · exact Or.inl (inj (by rw [h, map_zero]))
    · exact Or.inr (Or.inl (inj (by rw [h, map_one])))
    · exact Or.inr (Or.inr (inj (by rw [h, map_neg, map_one])))
  have disj : ∀ Z ∈ B, ∀ Z' ∈ B, Z ≠ Z' → ∀ i, Z i = 0 ∨ Z' i = 0 := by
    intro Z hZ Z' hZ' hne i
    obtain ⟨-, e, he, rfl⟩ := mem Z hZ
    obtain ⟨-, e', he', rfl⟩ := mem Z' hZ'
    have hee : e ≠ e' := by
      rintro rfl
      exact hne rfl
    refine (h2 e he e' he' hee i).imp (fun h => inj ?_) fun h => inj ?_
    · rw [map_zero, ← h]
      exact (congrFun (hre e he) i).symm
    · rw [map_zero, ← h]
      exact (congrFun (hre e' he') i).symm
  have pivot : ∀ Z : B, ∃ i, (Z : S → ℚ) i ≠ 0 := fun Z =>
    Function.ne_iff.1 (mem _ Z.2).1
  choose p hp using pivot
  have off : ∀ Z Z' : B, Z' ≠ Z → (Z' : S → ℚ) (p Z) = 0 := fun Z Z' hne =>
    (disj _ Z'.2 _ Z.2 (Subtype.coe_injective.ne hne) (p Z)).resolve_right (hp Z)
  refine ⟨B, fun Z hZ => (mem Z hZ).1, signed, disj, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg Z
    have h := congrFun hg (p Z)
    rw [Finset.sum_apply, Fintype.sum_eq_single Z fun Z' hne => by
      rw [Pi.smul_apply, off Z Z' hne, smul_zero]] at h
    exact (mul_eq_zero.1 h).resolve_right (hp Z)
  · refine le_antisymm (Submodule.span_le.2 fun Z hZ => ?_) fun Z hZ => ?_
    · obtain ⟨-, e, he, rfl⟩ := mem Z hZ
      exact hr e he
    obtain ⟨a, -, ha⟩ := Submodule.mem_span_finset.1 (h4 Z hZ)
    -- the coefficient of `r e` is read at the pivot of `r e`
    have key : Z = ∑ Y : B, (Z (p Y) * (Y : S → ℚ) (p Y)) • (Y : S → ℚ) := by
      funext i
      by_cases hi : ∃ Y : B, (Y : S → ℚ) i ≠ 0
      · obtain ⟨Y, hY⟩ := hi
        have zero : ∀ Y' : B, Y' ≠ Y → (Y' : S → ℚ) i = 0 := fun Y' hne =>
          (disj _ Y'.2 _ Y.2 (Subtype.coe_injective.ne hne) i).resolve_right hY
        rw [Finset.sum_apply, Fintype.sum_eq_single Y fun Y' hne => by
          rw [Pi.smul_apply, zero Y' hne, smul_zero], Pi.smul_apply, smul_eq_mul]
        obtain ⟨-, e, he, hre'⟩ := mem _ Y.2
        have val : ∀ j, (Y : S → ℚ) j ≠ 0 →
            algebraMap ℚ HField (Z j) = a e * algebraMap ℚ HField ((Y : S → ℚ) j) := by
          intro j hj
          have eY : ∀ k, e k = algebraMap ℚ HField ((Y : S → ℚ) k) := fun k => by
            rw [← hre']
            exact congrFun (hre e he) k
          have h := (congrFun ha j).symm
          rw [Finset.sum_apply, sum_eq_single_of_mem e he fun e' he' hne => by
            have h0 : e j ≠ 0 := by
              rw [eY]
              exact (map_ne_zero _).2 hj
            rw [Pi.smul_apply, (h2 e' he' e he hne j).resolve_right h0, smul_zero]] at h
          rwa [Pi.smul_apply, smul_eq_mul, eY] at h
        have sq : (Y : S → ℚ) (p Y) * (Y : S → ℚ) (p Y) = 1 := by
          rcases signed _ Y.2 (p Y) with h | h | h
          exacts [absurd h (hp Y), by rw [h, one_mul], by rw [h, neg_mul_neg, one_mul]]
        apply inj
        rw [map_mul, map_mul, val i hY, val (p Y) (hp Y), mul_assoc (a e), ← map_mul, sq,
          map_one, mul_one]
      · push Not at hi
        rw [Finset.sum_apply, sum_eq_zero fun Y _ => by rw [Pi.smul_apply, hi Y, smul_zero]]
        by_contra h
        have h0 : ∑ e ∈ b, a e • e i = 0 := sum_eq_zero fun e he => by
          have : e i = 0 := by
            rw [congrFun (hre e he) i]
            by_contra hne
            have hri : r e he i ≠ 0 := fun h => hne (by rw [h, map_zero])
            have hmem : r e he ∈ B := by
              rw [hB, mem_filter, mem_image]
              exact ⟨⟨⟨e, he⟩, mem_attach _ _, rfl⟩, fun h => hri (congrFun h i)⟩
            exact hri (hi ⟨_, hmem⟩)
          rw [this, smul_zero]
        have h5 := congrFun ha i
        rw [Finset.sum_apply] at h5
        exact h ((map_eq_zero _).1 (h5.symm.trans h0))
    rw [key]
    exact Submodule.sum_mem _ fun Y _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span Y.2)

end SkewExistenceAyb
