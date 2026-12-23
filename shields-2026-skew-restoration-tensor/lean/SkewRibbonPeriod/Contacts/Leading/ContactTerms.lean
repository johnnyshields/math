-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/ContactTerms.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/ContactTerms.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/ContactTerms.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.LabelLeading
import SkewRibbonPeriod.Contacts.Rigidity

/-!
# The leading terms of the contact vectors

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `lem:contact-leading`, `eq:contact-absent-leading`, `eq:contact-own-leading`).

The contact vector `R_E` of `E` is the solution of a contact system on the row labels `X ∪ Z_E` and
column labels `Y ∪ Z_E` with contacts `(r, t)`; the contact vector `L_F` of `F` solves the
transposed system on rows `Y ∪ Z_F`, columns `X ∪ Z_F` with the contacts swapped.  The entries are
`h_0 = ν` on the diagonal and real constants `h_k` elsewhere.  With `A` the forcing coefficient of
the first system and `G` that of the second, `label_leading` gives `LeadingTerms` for the four
quantities `w_E`, `v_F`, `L_F`, `R_E` at the differing labels, provided the forcing coefficients
are nonzero there and both anchor blocks are invertible.

**Differs from the paper's route.**  The forcing coefficients are the Schur complements
`labelForcing` of the anchor block; their identification with determinant ratios of weak boards is
a separate step.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries

variable {h : ℤ → HahnSeries ℤ ℝ} {X Y ZE ZF : Finset ℤ} {r t : ℤ} {RE LE RF LF : ℤ → HahnSeries ℤ ℝ}

/-- The generator function: `ν` at zero and the real constant `h_k` elsewhere. -/
noncomputable def hSeries (hr : ℤ → ℝ) (k : ℤ) : HahnSeries ℤ ℝ :=
  if k = 0 then nu else HahnSeries.C (hr k)

theorem hSeries_ent (hr : ℤ → ℝ) (a b : ℤ) :
    hSeries hr (a - b) = ent (fun a b => hr (a - b)) a b := by
  by_cases hab : a = b
  · simp [hSeries, ent, hab]
  · have : a - b ≠ 0 := sub_ne_zero.mpr hab
    simp [hSeries, ent, hab, this]

theorem hSeries_ent' (hr : ℤ → ℝ) (a b : ℤ) :
    hSeries hr (b - a) = ent (fun a b => hr (b - a)) a b := by
  by_cases hab : a = b
  · simp [hSeries, ent, hab]
  · have : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    simp [hSeries, ent, hab, this]

/-- A differing label is neither contact. -/
theorem ne_contact_of_contact (disjE : Disjoint ZE (X ∪ Y)) (disjF : Disjoint ZF (X ∪ Y))
    (c : ContactData h (X ∪ ZE) (X ∪ ZF) (Y ∪ ZE) (Y ∪ ZF) r t RE LE RF LF)
    {z : ℤ} (hz : z ∈ ZE \ ZF ∪ ZF \ ZE) : z ≠ r ∧ z ≠ t := by
  rcases mem_union.mp hz with hz | hz
  · have hzE := (mem_sdiff.mp hz).1
    have hzF := (mem_sdiff.mp hz).2
    have hX := Finset.disjoint_left.mp
      (Finset.disjoint_of_subset_right Finset.subset_union_left disjE)
    have hY := Finset.disjoint_left.mp
      (Finset.disjoint_of_subset_right Finset.subset_union_right disjE)
    constructor
    · rintro rfl
      rcases mem_union.mp c.r_mem_F with h1 | h1
      · exact hX hzE h1
      · exact hzF h1
    · rintro rfl
      rcases mem_union.mp c.t_mem_F with h1 | h1
      · exact hY hzE h1
      · exact hzF h1
  · have hzF := (mem_sdiff.mp hz).1
    have hzE := (mem_sdiff.mp hz).2
    have hX := Finset.disjoint_left.mp
      (Finset.disjoint_of_subset_right Finset.subset_union_left disjF)
    have hY := Finset.disjoint_left.mp
      (Finset.disjoint_of_subset_right Finset.subset_union_right disjF)
    constructor
    · rintro rfl
      rcases mem_union.mp c.r_mem_E with h1 | h1
      · exact hX hzF h1
      · exact hzE h1
    · rintro rfl
      rcases mem_union.mp c.t_mem_E with h1 | h1
      · exact hY hzF h1
      · exact hzE h1

/-- The leading terms of `lem:contact-leading` from the two label systems. -/
theorem contact_leadingTerms (hr : ℤ → ℝ) (disjE : Disjoint ZE (X ∪ Y))
    (disjF : Disjoint ZF (X ∪ Y))
    (c : ContactData (hSeries hr) (X ∪ ZE) (X ∪ ZF) (Y ∪ ZE) (Y ∪ ZF) r t RE LE RF LF)
    (DinvE : Matrix ↥(anchorCols (X ∪ ZE) (Y ∪ ZE) r t) ↥(anchorRows (X ∪ ZE) (Y ∪ ZE) r t) ℝ)
    (hDE : DinvE * anchorBlock (fun a b => hr (a - b)) (X ∪ ZE) (Y ∪ ZE) r t = 1)
    (DinvF : Matrix ↥(anchorCols (Y ∪ ZF) (X ∪ ZF) t r) ↥(anchorRows (Y ∪ ZF) (X ∪ ZF) t r) ℝ)
    (hDF : DinvF * anchorBlock (fun a b => hr (b - a)) (Y ∪ ZF) (X ∪ ZF) t r = 1)
    (hA : ∀ z ∈ ZF \ ZE ∪ ZE \ ZF,
      labelForcing (fun a b => hr (a - b)) (X ∪ ZE) (Y ∪ ZE) r t DinvE z ≠ 0)
    (hG : ∀ z ∈ ZF \ ZE ∪ ZE \ ZF,
      labelForcing (fun a b => hr (b - a)) (Y ∪ ZF) (X ∪ ZF) t r DinvF z ≠ 0) :
    LeadingTerms (rightImage (hSeries hr) ((Y ∪ ZE) ∪ (Y ∪ ZF)) RE)
      (leftImage (hSeries hr) ((X ∪ ZE) ∪ (X ∪ ZF)) LF) LF RE
      (labelForcing (fun a b => hr (a - b)) (X ∪ ZE) (Y ∪ ZE) r t DinvE)
      (labelForcing (fun a b => hr (b - a)) (Y ∪ ZF) (X ∪ ZF) t r DinvF)
      (labelEps (Y ∪ ZF) (X ∪ ZF) t r) (labelEps (X ∪ ZE) (Y ∪ ZE) r t) (ZF \ ZE) (ZE \ ZF) := by
  classical
  have hX := Finset.disjoint_left.mp (Finset.disjoint_of_subset_right Finset.subset_union_left disjE)
  have hY := Finset.disjoint_left.mp (Finset.disjoint_of_subset_right Finset.subset_union_right disjE)
  have hX' := Finset.disjoint_left.mp (Finset.disjoint_of_subset_right Finset.subset_union_left disjF)
  have hY' := Finset.disjoint_left.mp (Finset.disjoint_of_subset_right Finset.subset_union_right disjF)
  have hne : ∀ z ∈ ZE \ ZF ∪ ZF \ ZE, z ≠ r ∧ z ≠ t := fun z hz =>
    ne_contact_of_contact disjE disjF c hz
  -- the right system of `E`
  have entE : ∀ i, ∑ b ∈ Y ∪ ZE, ent (fun a b => hr (a - b)) i b * RE b =
      rightImage (hSeries hr) (Y ∪ ZE) RE i := fun i =>
    sum_congr rfl fun b _ => by rw [hSeries_ent]
  have padR : ∀ i, rightImage (hSeries hr) ((Y ∪ ZE) ∪ (Y ∪ ZF)) RE i =
      ∑ b ∈ Y ∪ ZE, ent (fun a b => hr (a - b)) i b * RE b := by
    intro i
    rw [entE]
    unfold rightImage
    symm
    refine Finset.sum_subset Finset.subset_union_left fun j _ hj => ?_
    rw [c.RE_supp j hj, mul_zero]
  have hxE : ∀ a ∈ X ∪ ZE, a ≠ r → ∑ b ∈ Y ∪ ZE, ent (fun a b => hr (a - b)) a b * RE b = 0 :=
    fun a ha har => by rw [entE]; exact c.RE_row a ha har
  -- the left system of `F`
  have entF : ∀ j, ∑ b ∈ X ∪ ZF, ent (fun a b => hr (b - a)) j b * LF b =
      leftImage (hSeries hr) (X ∪ ZF) LF j := fun j => by
    unfold leftImage
    exact sum_congr rfl fun b _ => by rw [hSeries_ent', mul_comm]
  have padL : ∀ j, leftImage (hSeries hr) ((X ∪ ZE) ∪ (X ∪ ZF)) LF j =
      ∑ b ∈ X ∪ ZF, ent (fun a b => hr (b - a)) j b * LF b := by
    intro j
    rw [entF]
    unfold leftImage
    symm
    refine Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_
    rw [c.LF_supp i hi, zero_mul]
  have hxF : ∀ a ∈ Y ∪ ZF, a ≠ t → ∑ b ∈ X ∪ ZF, ent (fun a b => hr (b - a)) a b * LF b = 0 :=
    fun a ha hat => by rw [entF]; exact c.LF_col a ha hat
  have mnE : ∀ z ∈ ZE \ ZF, z ∈ nonanchor (X ∪ ZE) (Y ∪ ZE) r t := fun z hz => by
    have := hne z (mem_union_left _ hz)
    rw [mem_nonanchor]
    exact ⟨mem_union_right _ (mem_sdiff.mp hz).1, mem_union_right _ (mem_sdiff.mp hz).1,
      this.1, this.2⟩
  have mnF : ∀ z ∈ ZF \ ZE, z ∈ nonanchor (Y ∪ ZF) (X ∪ ZF) t r := fun z hz => by
    have := hne z (mem_union_right _ hz)
    rw [mem_nonanchor]
    exact ⟨mem_union_right _ (mem_sdiff.mp hz).1, mem_union_right _ (mem_sdiff.mp hz).1,
      this.2, this.1⟩
  have abE : ∀ z ∈ ZF \ ZE, z ∉ Y ∪ ZE := fun z hz hzc =>
    (mem_union.mp hzc).elim (fun h1 => hY' (mem_sdiff.mp hz).1 h1) (fun h1 => (mem_sdiff.mp hz).2 h1)
  have abF : ∀ z ∈ ZE \ ZF, z ∉ X ∪ ZF := fun z hz hzc =>
    (mem_union.mp hzc).elim (fun h1 => hX (mem_sdiff.mp hz).1 h1) (fun h1 => (mem_sdiff.mp hz).2 h1)
  obtain ⟨a0E, ha0E⟩ := Infinite.exists_notMem_finset (Y ∪ ZE)
  obtain ⟨a0F, ha0F⟩ := Infinite.exists_notMem_finset (X ∪ ZF)
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨-, E2⟩ := label_leading (fun a b => hr (a - b)) c.r_mem_E c.t_mem_E RE c.RE_t
      hxE DinvE hDE z (abE z hz)
    rw [padR z]
    exact E2 (hA z (mem_union_left _ hz))
  · obtain ⟨-, F2⟩ := label_leading (fun a b => hr (b - a)) c.t_mem_F c.r_mem_F LF c.LF_r
      hxF DinvF hDF z (abF z hz)
    rw [padL z]
    exact F2 (hG z (mem_union_right _ hz))
  · obtain ⟨F1, -⟩ := label_leading (fun a b => hr (b - a)) c.t_mem_F c.r_mem_F LF c.LF_r
      hxF DinvF hDF a0F ha0F
    exact F1 z (mnF z hz) (hG z (mem_union_left _ hz))
  · obtain ⟨E1, -⟩ := label_leading (fun a b => hr (a - b)) c.r_mem_E c.t_mem_E RE c.RE_t
      hxE DinvE hDE a0E ha0E
    exact E1 z (mnE z hz) (hA z (mem_union_right _ hz))

end Contacts

end SkewRibbonPeriod
