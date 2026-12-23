-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Extension.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Contacts.ContactRigidity

/-!
# A column-extension Hall lemma

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `lem:column-extension`, `eq:extension-domain`,
`eq:extension-inclusion`, `eq:extension-null-row-sum`).

A right vector `R_ext` on the columns of `E` together with an extra column `v` annihilates every
row of `E`.  Against the column-`t` contact vector `L_F^t` of `F` the contraction is exactly the
sum over the rows only `F` carries, with no self term.  Its first coefficient is minus the sum of
the products `A_z G_z`, which have one sign, so the contraction vanishes exactly when
`Z_F ⊆ Z_E`.

The leading terms of the vectors (`lem:contact-leading` after conversion to the global
normalization) are inputs of `ExtensionSetup`; this module does not derive them.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries

/-- The standing data of `lem:column-extension`. -/
structure ExtensionSetup (h : ℤ → HahnSeries ℤ ℝ) (X Y ZE ZF : Finset ℤ) (t v m : ℤ)
    (Rext Lt : ℤ → HahnSeries ℤ ℝ) (A G : ℤ → ℝ) (a b : ℤ) : Prop where
  disjF : Disjoint ZF (X ∪ Y)
  disjE : Disjoint ZE (X ∪ Y)
  tv : t < v
  vm : v ≤ m
  domain : ∀ z ∈ ZF \ ZE, t < z ∧ z < v
  Rext_supp : ∀ j, j ∉ insert v (Y ∪ ZE) → Rext j = 0
  Rext_rows : ∀ i ∈ X ∪ ZE, rightImage h (insert v (Y ∪ ZE)) Rext i = 0
  Lt_supp : ∀ i, i ∉ X ∪ ZF → Lt i = 0
  abs_L : ∀ z ∈ ZF \ ZE, HasLead (Lt z) b (G z)
  abs_w : ∀ z ∈ ZF \ ZE,
    HasLead (rightImage h (insert v ((Y ∪ ZE) ∪ (Y ∪ ZF))) Rext z) a (A z)
  sign : (∀ z ∈ ZF \ ZE, 0 < A z * G z) ∨ (∀ z ∈ ZF \ ZE, A z * G z < 0)

variable {h : ℤ → HahnSeries ℤ ℝ} {X Y ZE ZF : Finset ℤ} {t v m : ℤ}
  {Rext Lt : ℤ → HahnSeries ℤ ℝ} {A G : ℤ → ℝ} {a b : ℤ}

namespace ExtensionSetup

variable (s : ExtensionSetup h X Y ZE ZF t v m Rext Lt A G a b)

include s

private theorem pad : ∀ i, rightImage h (insert v ((Y ∪ ZE) ∪ (Y ∪ ZF))) Rext i =
    rightImage h (insert v (Y ∪ ZE)) Rext i := by
  intro i
  unfold rightImage
  symm
  refine Finset.sum_subset ?_ fun j _ hj => ?_
  · exact insert_subset_insert _ Finset.subset_union_left
  · rw [s.Rext_supp j hj, mul_zero]

/-- `eq:extension-null-row-sum`: the contraction is the sum over the rows only `F` carries. -/
theorem contraction_eq :
    pairing h ((X ∪ ZE) ∪ (X ∪ ZF)) (insert v ((Y ∪ ZE) ∪ (Y ∪ ZF))) Lt Rext =
      ∑ z ∈ ZF \ ZE, Lt z * rightImage h (insert v ((Y ∪ ZE) ∪ (Y ∪ ZF))) Rext z := by
  have hdiff : (X ∪ ZF) \ (X ∪ ZE) = ZF \ ZE :=
    union_sdiff_union (Finset.disjoint_of_subset_right Finset.subset_union_left s.disjF)
  rw [pairing_eq_sum_rightImage]
  have : ∀ i ∈ (X ∪ ZE) ∪ (X ∪ ZF), Lt i * rightImage h (insert v ((Y ∪ ZE) ∪ (Y ∪ ZF))) Rext i =
      if i ∈ ZF \ ZE then Lt i * rightImage h (insert v ((Y ∪ ZE) ∪ (Y ∪ ZF))) Rext i else 0 := by
    intro i hi
    by_cases hiE : i ∈ X ∪ ZE
    · have hn : i ∉ ZF \ ZE := fun hz => by
        rcases mem_union.mp hiE with h1 | h1
        · exact Finset.disjoint_left.mp s.disjF (mem_sdiff.mp hz).1 (mem_union_left _ h1)
        · exact (mem_sdiff.mp hz).2 h1
      rw [s.pad i, s.Rext_rows i hiE]
      simp [hn]
    · have hiF : i ∈ X ∪ ZF := (mem_union.mp hi).resolve_left hiE
      have hz : i ∈ ZF \ ZE := by rw [← hdiff]; exact mem_sdiff.mpr ⟨hiF, hiE⟩
      simp [hz]
  have hsub : ZF \ ZE ⊆ (X ∪ ZE) ∪ (X ∪ ZF) := fun z hz =>
    mem_union_right _ (mem_union_right _ (mem_sdiff.mp hz).1)
  rw [sum_congr rfl this, sum_ite_mem, inter_eq_right.mpr hsub]

/-- `lem:column-extension`: the contraction vanishes exactly when `Z_F ⊆ Z_E`. -/
theorem contraction_eq_zero_iff :
    pairing h ((X ∪ ZE) ∪ (X ∪ ZF)) (insert v ((Y ∪ ZE) ∪ (Y ∪ ZF))) Lt Rext = 0 ↔ ZF ⊆ ZE := by
  rw [s.contraction_eq, ← sdiff_eq_empty_iff_subset]
  constructor
  · intro h0
    have hc : (∑ z ∈ ZF \ ZE, Lt z *
        rightImage h (insert v ((Y ∪ ZE) ∪ (Y ∪ ZF))) Rext z).coeff (-(b + a)) =
        ∑ z ∈ ZF \ ZE, G z * A z := by
      rw [coeff_sum_series]
      exact sum_congr rfl fun z hz => (s.abs_L z hz).coeff_mul (s.abs_w z hz)
    rw [h0, coeff_zero] at hc
    have := two_sum_eq_zero (ZF \ ZE) ∅ (fun _ => 1) (fun _ => 0) (fun z => A z * G z)
      (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
      (by simpa [union_empty] using s.sign)
      (by simp only [one_mul, sum_empty, add_zero]; simp only [mul_comm (A _)]; linarith)
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    exact one_ne_zero (this.1 z hz)
  · intro h0
    rw [h0]
    simp

end ExtensionSetup

end Contacts

end SkewRibbonPeriod
