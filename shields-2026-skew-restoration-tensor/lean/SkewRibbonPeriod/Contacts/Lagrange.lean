-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Lagrange.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Lagrange.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Lagrange.lean (dependency closure of the cell admission)
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Contact Lagrange identities

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `lem:contact-lagrange`, `eq:contact-definitions`, `eq:contact-balanced-sum`).

Two diagrams `E`, `F` share a core with full lists `(X ∪ Z_E, Y ∪ Z_E)` and `(X ∪ Z_F, Y ∪ Z_F)`.
A right row-`r` contact vector of `E` and a left column-`t` contact vector of `F`, padded by zero
on the union of the label sets, give the pairing `K(E,F) = L_F M R_E` with `M = (h_{x-y})`, and the
balanced current `B_{r,t}(E,F)`.  The statements hold for an arbitrary coefficient function `h` over
a commutative ring, which includes the entire rational functions of the paper.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset

variable {K : Type*} [CommRing K]

/-- The pairing `L M R` on the label sets `rows`, `cols` with matrix entries `h (i - j)`. -/
def pairing (h : ℤ → K) (rows cols : Finset ℤ) (L R : ℤ → K) : K :=
  ∑ i ∈ rows, ∑ j ∈ cols, L i * h (i - j) * R j

/-- The vector `w = M R` on the row labels. -/
def rightImage (h : ℤ → K) (cols : Finset ℤ) (R : ℤ → K) (i : ℤ) : K :=
  ∑ j ∈ cols, h (i - j) * R j

/-- The vector `v = L M` on the column labels. -/
def leftImage (h : ℤ → K) (rows : Finset ℤ) (L : ℤ → K) (j : ℤ) : K :=
  ∑ i ∈ rows, L i * h (i - j)

/-- The balanced contact current `L ((r - t) M - X M + M Y) R`. -/
def balanced (h : ℤ → K) (rows cols : Finset ℤ) (r t : ℤ) (L R : ℤ → K) : K :=
  ∑ i ∈ rows, ∑ j ∈ cols, L i * (((r - t - i + j : ℤ) : K) * h (i - j)) * R j

theorem pairing_eq_sum_rightImage (h : ℤ → K) (rows cols : Finset ℤ) (L R : ℤ → K) :
    pairing h rows cols L R = ∑ i ∈ rows, L i * rightImage h cols R i := by
  unfold pairing rightImage
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem pairing_eq_sum_leftImage (h : ℤ → K) (rows cols : Finset ℤ) (L R : ℤ → K) :
    pairing h rows cols L R = ∑ j ∈ cols, leftImage h rows L j * R j := by
  unfold pairing leftImage
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]

/-- The balanced current splits into a row-weighted and a column-weighted pairing. -/
theorem balanced_eq (h : ℤ → K) (rows cols : Finset ℤ) (r t : ℤ) (L R : ℤ → K) :
    balanced h rows cols r t L R =
      ∑ i ∈ rows, (((r - i : ℤ) : K) * L i) * rightImage h cols R i +
      ∑ j ∈ cols, (((j - t : ℤ) : K) * leftImage h rows L j) * R j := by
  unfold balanced rightImage leftImage
  have e1 : ∀ i j : ℤ, L i * (((r - t - i + j : ℤ) : K) * h (i - j)) * R j =
      (((r - i : ℤ) : K) * L i) * (h (i - j) * R j) +
      (((j - t : ℤ) : K) * (L i * h (i - j))) * R j := by
    intro i j; push_cast; ring
  simp_rw [e1, sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
  · rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul, mul_sum]

/-- The data of the lemma: contact vectors of `E` and `F`, padded by zero. -/
structure ContactData (h : ℤ → K) (rowsE rowsF colsE colsF : Finset ℤ) (r t : ℤ)
    (RE LE RF LF : ℤ → K) : Prop where
  r_mem_E : r ∈ rowsE
  r_mem_F : r ∈ rowsF
  t_mem_E : t ∈ colsE
  t_mem_F : t ∈ colsF
  RE_supp : ∀ j, j ∉ colsE → RE j = 0
  RF_supp : ∀ j, j ∉ colsF → RF j = 0
  LE_supp : ∀ i, i ∉ rowsE → LE i = 0
  LF_supp : ∀ i, i ∉ rowsF → LF i = 0
  RE_row : ∀ i ∈ rowsE, i ≠ r → rightImage h colsE RE i = 0
  RF_row : ∀ i ∈ rowsF, i ≠ r → rightImage h colsF RF i = 0
  LE_col : ∀ j ∈ colsE, j ≠ t → leftImage h rowsE LE j = 0
  LF_col : ∀ j ∈ colsF, j ≠ t → leftImage h rowsF LF j = 0
  RE_t : RE t = 1
  RF_t : RF t = 1
  LE_r : LE r = 1
  LF_r : LF r = 1

variable {h : ℤ → K} {rowsE rowsF colsE colsF : Finset ℤ} {r t : ℤ} {RE LE RF LF : ℤ → K}

private theorem pad_right (R : ℤ → K) (cols big : Finset ℤ) (hsub : cols ⊆ big)
    (hs : ∀ j, j ∉ cols → R j = 0) (i : ℤ) :
    rightImage h big R i = rightImage h cols R i := by
  unfold rightImage
  symm
  refine sum_subset hsub fun j _ hj => ?_
  rw [hs j hj, mul_zero]

private theorem pad_left (L : ℤ → K) (rows big : Finset ℤ) (hsub : rows ⊆ big)
    (hs : ∀ i, i ∉ rows → L i = 0) (j : ℤ) :
    leftImage h big L j = leftImage h rows L j := by
  unfold leftImage
  symm
  refine sum_subset hsub fun i _ hi => ?_
  rw [hs i hi, zero_mul]

/-- First Lagrange identity, over the row labels `rowsF \ rowsE` that only `F` carries. -/
theorem pairing_sub_self_E (d : ContactData h rowsE rowsF colsE colsF r t RE LE RF LF) :
    pairing h (rowsE ∪ rowsF) (colsE ∪ colsF) LF RE -
        pairing h (rowsE ∪ rowsF) (colsE ∪ colsF) LE RE =
      ∑ z ∈ rowsF \ rowsE, LF z * rightImage h (colsE ∪ colsF) RE z := by
  classical
  set w := rightImage h (colsE ∪ colsF) RE with hw
  have hw0 : ∀ i ∈ rowsE, i ≠ r → w i = 0 := fun i hi hir => by
    rw [hw, pad_right RE colsE _ subset_union_left d.RE_supp]
    exact d.RE_row i hi hir
  rw [pairing_eq_sum_rightImage, pairing_eq_sum_rightImage]
  have hr : r ∈ rowsE ∪ rowsF := mem_union_left _ d.r_mem_E
  have hdiff : rowsF \ rowsE ⊆ rowsE ∪ rowsF := fun x hx =>
    mem_union_right _ (mem_sdiff.mp hx).1
  have hF : ∑ i ∈ rowsE ∪ rowsF, LF i * w i =
      w r + ∑ z ∈ rowsF \ rowsE, LF z * w z := by
    have : ∀ i ∈ rowsE ∪ rowsF, LF i * w i =
        (if i = r then w r else 0) + (if i ∈ rowsF \ rowsE then LF i * w i else 0) := by
      intro i hi
      by_cases hir : i = r
      · subst hir
        simp [d.LF_r, d.r_mem_E]
      · by_cases hiE : i ∈ rowsE
        · simp [hir, hw0 i hiE hir, hiE]
        · have hiF : i ∈ rowsF := (mem_union.mp hi).resolve_left hiE
          simp [hir, hiE, hiF]
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq' _ r,
      ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hdiff]
    simp only [hr, ↓reduceIte]
  have hE : ∑ i ∈ rowsE ∪ rowsF, LE i * w i = w r := by
    have : ∀ i ∈ rowsE ∪ rowsF, LE i * w i = if i = r then w r else 0 := by
      intro i hi
      by_cases hir : i = r
      · subst hir; simp [d.LE_r]
      · by_cases hiE : i ∈ rowsE
        · simp [hir, hw0 i hiE hir]
        · simp [hir, d.LE_supp i hiE]
    rw [sum_congr rfl this, sum_ite_eq' _ r]; simp only [hr, ↓reduceIte]
  rw [hF, hE]
  ring

/-- Second Lagrange identity, over the column labels `colsE \ colsF` that only `E` carries. -/
theorem pairing_sub_self_F (d : ContactData h rowsE rowsF colsE colsF r t RE LE RF LF) :
    pairing h (rowsE ∪ rowsF) (colsE ∪ colsF) LF RE -
        pairing h (rowsE ∪ rowsF) (colsE ∪ colsF) LF RF =
      ∑ z ∈ colsE \ colsF, leftImage h (rowsE ∪ rowsF) LF z * RE z := by
  classical
  set v := leftImage h (rowsE ∪ rowsF) LF with hv
  have hv0 : ∀ j ∈ colsF, j ≠ t → v j = 0 := fun j hj hjt => by
    rw [hv, pad_left LF rowsF _ subset_union_right d.LF_supp]
    exact d.LF_col j hj hjt
  rw [pairing_eq_sum_leftImage, pairing_eq_sum_leftImage]
  have ht : t ∈ colsE ∪ colsF := mem_union_right _ d.t_mem_F
  have hdiff : colsE \ colsF ⊆ colsE ∪ colsF := fun x hx =>
    mem_union_left _ (mem_sdiff.mp hx).1
  have hE : ∑ j ∈ colsE ∪ colsF, v j * RE j =
      v t + ∑ z ∈ colsE \ colsF, v z * RE z := by
    have : ∀ j ∈ colsE ∪ colsF, v j * RE j =
        (if j = t then v t else 0) + (if j ∈ colsE \ colsF then v j * RE j else 0) := by
      intro j hj
      by_cases hjt : j = t
      · subst hjt
        simp [d.RE_t, d.t_mem_F]
      · by_cases hjF : j ∈ colsF
        · simp [hjt, hv0 j hjF hjt, hjF]
        · have hjE : j ∈ colsE := (mem_union.mp hj).resolve_right hjF
          simp [hjt, hjF, hjE]
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq' _ t,
      ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hdiff]
    simp only [ht, ↓reduceIte]
  have hF : ∑ j ∈ colsE ∪ colsF, v j * RF j = v t := by
    have : ∀ j ∈ colsE ∪ colsF, v j * RF j = if j = t then v t else 0 := by
      intro j hj
      by_cases hjt : j = t
      · subst hjt; simp [d.RF_t]
      · by_cases hjF : j ∈ colsF
        · simp [hjt, hv0 j hjF hjt]
        · simp [hjt, d.RF_supp j hjF]
    rw [sum_congr rfl this, sum_ite_eq' _ t]; simp only [ht, ↓reduceIte]
  rw [hE, hF]
  ring

/-- The balanced sum identity: the current is a distance-weighted sum over the differing labels. -/
theorem balanced_eq_sum (d : ContactData h rowsE rowsF colsE colsF r t RE LE RF LF) :
    balanced h (rowsE ∪ rowsF) (colsE ∪ colsF) r t LF RE =
      ∑ z ∈ rowsF \ rowsE, ((r - z : ℤ) : K) * LF z *
          rightImage h (colsE ∪ colsF) RE z +
      ∑ z ∈ colsE \ colsF, ((z - t : ℤ) : K) *
          leftImage h (rowsE ∪ rowsF) LF z * RE z := by
  classical
  rw [balanced_eq]
  congr 1
  · set w := rightImage h (colsE ∪ colsF) RE with hw
    have hw0 : ∀ i ∈ rowsE, i ≠ r → w i = 0 := fun i hi hir => by
      rw [hw, pad_right RE colsE _ subset_union_left d.RE_supp]
      exact d.RE_row i hi hir
    have hdiff : rowsF \ rowsE ⊆ rowsE ∪ rowsF := fun x hx =>
      mem_union_right _ (mem_sdiff.mp hx).1
    rw [← sum_subset hdiff]
    · intro i hi hni
      by_cases hir : i = r
      · subst hir; simp
      · by_cases hiE : i ∈ rowsE
        · simp [hw0 i hiE hir]
        · exact absurd (mem_sdiff.mpr ⟨(mem_union.mp hi).resolve_left hiE, hiE⟩) hni
  · set v := leftImage h (rowsE ∪ rowsF) LF with hv
    have hv0 : ∀ j ∈ colsF, j ≠ t → v j = 0 := fun j hj hjt => by
      rw [hv, pad_left LF rowsF _ subset_union_right d.LF_supp]
      exact d.LF_col j hj hjt
    have hdiff : colsE \ colsF ⊆ colsE ∪ colsF := fun x hx =>
      mem_union_left _ (mem_sdiff.mp hx).1
    rw [← sum_subset hdiff]
    · intro j hj hnj
      by_cases hjt : j = t
      · subst hjt; simp
      · by_cases hjF : j ∈ colsF
        · simp [hv0 j hjF hjt]
        · exact absurd (mem_sdiff.mpr ⟨(mem_union.mp hj).resolve_right hjF, hjF⟩) hnj

end Contacts

end SkewRibbonPeriod
