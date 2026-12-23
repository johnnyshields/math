/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleBand

/-!
# Heights of a union of period blocks

For period blocks `I m`, `C m ⊆ [0, p)` placed at `m p`, the union has the cardinality of the sum of
the blocks, and its height at a seat of the `m`-th period is the net charge of the earlier periods
plus the local height of the `m`-th block.  When every block has equal numbers of rows and
columns, the height at a seat is the local height.
-/

namespace SkewRestorationBash

namespace BandUnion

open PeriodBand

/-- The union over the first `j` periods of the blocks placed at `m p`. -/
def unionAt (p j : ℕ) (I : ℕ → Finset ℕ) : Finset ℕ :=
  (Finset.range j).biUnion fun m => (I m).image (· + m * p)

theorem pairwiseDisjoint {p : ℕ} {I : ℕ → Finset ℕ} (hI : ∀ m, I m ⊆ Finset.range p) (j : ℕ) :
    ∀ m ∈ Finset.range j, ∀ m' ∈ Finset.range j, m ≠ m' →
      Disjoint ((I m).image (· + m * p)) ((I m').image (· + m' * p)) := by
  intro m _ m' _ hne
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hx'
  have ha' := Finset.mem_range.mp (hI m ha)
  have hb' := Finset.mem_range.mp (hI m' hb)
  rcases lt_or_gt_of_ne hne with h | h
  · have : (m + 1) * p ≤ m' * p := Nat.mul_le_mul_right p h
    nlinarith
  · have : (m' + 1) * p ≤ m * p := Nat.mul_le_mul_right p h
    nlinarith

theorem card_unionAt {p : ℕ} {I : ℕ → Finset ℕ} (hI : ∀ m, I m ⊆ Finset.range p) (j : ℕ) :
    (unionAt p j I).card = ∑ m ∈ Finset.range j, (I m).card := by
  unfold unionAt
  rw [Finset.card_biUnion (pairwiseDisjoint hI j)]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact Finset.card_image_of_injective _ (fun a b h => by simpa using h)

/-- The number of seats up to `m p + y` in the union is the earlier blocks plus the local count. -/
theorem filter_card_unionAt {p : ℕ} {I : ℕ → Finset ℕ} (hI : ∀ m, I m ⊆ Finset.range p) (j : ℕ)
    {m y : ℕ} (hm : m < j) (hy : y < p) :
    ((unionAt p j I).filter (· ≤ m * p + y)).card =
      ∑ m' ∈ Finset.range m, (I m').card + ((I m).filter (· ≤ y)).card := by
  classical
  unfold unionAt
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  · have hterm : ∀ m' ∈ Finset.range j,
        (((I m').image (· + m' * p)).filter (· ≤ m * p + y)).card =
          (if m' < m then (I m').card else 0) + (if m' = m then ((I m).filter (· ≤ y)).card
            else 0) := by
      intro m' hm'
      rw [Finset.filter_image, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
      rcases lt_trichotomy m' m with h | h | h
      · have : (I m').filter (fun z => z + m' * p ≤ m * p + y) = I m' := by
          refine Finset.filter_true_of_mem fun z hz => ?_
          have hz' := Finset.mem_range.mp (hI m' hz)
          have : (m' + 1) * p ≤ m * p := Nat.mul_le_mul_right p h
          nlinarith
        simp [h, this, h.ne]
      · subst h
        simp only [lt_irrefl, if_false, if_true, zero_add]
        congr 1
        ext z; simp only [Finset.mem_filter]; constructor <;> intro h <;> exact ⟨h.1, by omega⟩
      · have : (I m').filter (fun z => z + m' * p ≤ m * p + y) = ∅ := by
          refine Finset.filter_false_of_mem fun z hz => ?_
          have : (m + 1) * p ≤ m' * p := Nat.mul_le_mul_right p h
          nlinarith
        simp [h.not_gt, h.ne', this]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' ]
    simp only [Finset.mem_range, hm, ite_true]
    congr 1
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  · intro a ha b hb hab
    exact (pairwiseDisjoint hI j a ha b hb hab).mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)

/-- The height of the union at a seat of the `m`-th period. -/
theorem height_unionAt {p : ℕ} {I C : ℕ → Finset ℕ} (hI : ∀ m, I m ⊆ Finset.range p)
    (hC : ∀ m, C m ⊆ Finset.range p) (j : ℕ) {m y : ℕ} (hm : m < j) (hy : y < p) :
    height (unionAt p j I) (unionAt p j C) (m * p + y) =
      ∑ m' ∈ Finset.range m, (((C m').card : ℤ) - (I m').card) + height (I m) (C m) y := by
  unfold height
  rw [filter_card_unionAt hI j hm hy, filter_card_unionAt hC j hm hy]
  push_cast
  rw [Finset.sum_sub_distrib]
  ring

/-- With equal numbers of rows and columns in every block, the height of the union at a seat of the
`m`-th period is the local height. -/
theorem height_unionAt_balanced {p : ℕ} {I C : ℕ → Finset ℕ} (hI : ∀ m, I m ⊆ Finset.range p)
    (hC : ∀ m, C m ⊆ Finset.range p) (hb : ∀ m, (C m).card = (I m).card) (j : ℕ) {m y : ℕ}
    (hm : m < j) (hy : y < p) :
    height (unionAt p j I) (unionAt p j C) (m * p + y) = height (I m) (C m) y := by
  rw [height_unionAt hI hC j hm hy]
  simp [hb]

/-- The union has equal numbers of rows and columns when every block does. -/
theorem card_unionAt_eq {p : ℕ} {I C : ℕ → Finset ℕ} (hI : ∀ m, I m ⊆ Finset.range p)
    (hC : ∀ m, C m ⊆ Finset.range p) (hb : ∀ m, (C m).card = (I m).card) (j : ℕ) :
    (unionAt p j C).card = (unionAt p j I).card := by
  rw [card_unionAt hI, card_unionAt hC]
  exact Finset.sum_congr rfl fun m _ => hb m

theorem mem_unionAt_lt {p : ℕ} {I : ℕ → Finset ℕ} (hI : ∀ m, I m ⊆ Finset.range p) {j x : ℕ}
    (hx : x ∈ unionAt p j I) : x < j * p := by
  unfold unionAt at hx
  obtain ⟨m, hm, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  have hz' := Finset.mem_range.mp (hI m hz)
  have hm' := Finset.mem_range.mp hm
  have : (m + 1) * p ≤ j * p := Nat.mul_le_mul_right p hm'
  nlinarith

/-- The prefix height of the union is nonnegative when each block has equal numbers of rows and
columns and nonnegative local height. -/
theorem union_hh {p : ℕ} (hp : 0 < p) {I C : ℕ → Finset ℕ} (hI : ∀ m, I m ⊆ Finset.range p)
    (hC : ∀ m, C m ⊆ Finset.range p) (hb : ∀ m, (C m).card = (I m).card) (j : ℕ)
    (hloc : ∀ m, m < j → ∀ y, y < p → 0 ≤ height (I m) (C m) y) (x : ℕ) :
    ((unionAt p j I).filter (· ≤ x)).card ≤ ((unionAt p j C).filter (· ≤ x)).card := by
  by_cases hx : x < j * p
  · have hm : x / p < j := by
      rw [Nat.div_lt_iff_lt_mul hp]; exact hx
    have hy : x % p < p := Nat.mod_lt _ hp
    have hxe : x = x / p * p + x % p := by
      rw [mul_comm]; exact (Nat.div_add_mod x p).symm
    have h1 := height_unionAt_balanced hI hC hb j hm hy
    have h2 := hloc _ hm _ hy
    rw [← hxe] at h1
    unfold height at h1 h2
    unfold height at *
    have : (((unionAt p j C).filter (· ≤ x)).card : ℤ) - ((unionAt p j I).filter (· ≤ x)).card ≥ 0 := by
      rw [h1]; exact h2
    omega
  · push_neg at hx
    have e1 : (unionAt p j I).filter (· ≤ x) = unionAt p j I :=
      Finset.filter_true_of_mem fun z hz => (mem_unionAt_lt hI hz).le.trans hx
    have e2 : (unionAt p j C).filter (· ≤ x) = unionAt p j C :=
      Finset.filter_true_of_mem fun z hz => (mem_unionAt_lt hC hz).le.trans hx
    rw [e1, e2, card_unionAt_eq hI hC hb j]

end BandUnion

end SkewRestorationBash
