-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/SegmentMask.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/SegmentMask.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/SegmentMask.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.Vertex

/-!
# The segment contributions are ribbons

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), `eq:vertex-mask`.

The segment contribution at position `p` of a ribbon with cut set `C` and area `N` is the ribbon of
area `N - L` whose cut set is `cutShift C L p = (C ∩ [1, p]) ∪ ((C ∩ [p + L, ∞)) - L)`, with the
two endpoint corrections: it vanishes at `p = 0` when `L ∈ C`, and equals `(1 - 1_{p ∈ C}) Q_C(p)`
at `p = N - L`.  Where the two cut sets overlap at the single position `p` the three
decompositions of the shifted cut set contribute `1 + 1 - 1 = 1`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

/-- The ribbon coarsening polynomial with a cut set that may contain `0`: the recursion sums over
all `j < m` with `j ∈ A`. -/
noncomputable def rbQ (A : Finset ℕ) : ℕ → CompleteRing
  | m => if m = 0 then 1 else
      complete (m : ℤ) -
        ∑ j ∈ ((range m).filter (· ∈ A)).attach, complete ((m : ℤ) - j.1) * rbQ A j.1
  termination_by m => m
  decreasing_by
    have := j.2
    simp only [Finset.mem_filter, Finset.mem_range] at this
    omega

theorem rbQ_zero (A : Finset ℕ) : rbQ A 0 = 1 := by
  rw [rbQ]; simp

theorem rbQ_succ (A : Finset ℕ) {m : ℕ} (hm : 1 ≤ m) :
    rbQ A m = complete (m : ℤ) -
      ∑ j ∈ (range m).filter (· ∈ A), complete ((m : ℤ) - j) * rbQ A j := by
  rw [rbQ, if_neg (by omega), Finset.sum_attach ((range m).filter (· ∈ A))
    (fun j => complete ((m : ℤ) - j) * rbQ A j)]

/-- `rbQ` depends only on the cut set below the area. -/
theorem rbQ_congr (A B : Finset ℕ) : ∀ m : ℕ, (∀ j < m, j ∈ A ↔ j ∈ B) → rbQ A m = rbQ B m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [rbQ_zero, rbQ_zero]
    · rw [rbQ_succ A hm, rbQ_succ B hm]
      have hf : (range m).filter (· ∈ A) = (range m).filter (· ∈ B) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, (h j h1).1 h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, (h j h1).2 h2⟩
      rw [hf]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      rw [ih j hj' (fun i hi => h i (by omega))]

theorem ribQ_eq_rbQ (C : Finset ℕ) (h0 : 0 ∉ C) : ∀ m : ℕ, ribQ C m = rbQ C m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [ribQ_zero, rbQ_zero]
    · rw [ribQ_succ C hm, rbQ_succ C hm]
      have hf : (Ioo 0 m).filter (· ∈ C) = (range m).filter (· ∈ C) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h2, h3⟩
        · rintro ⟨h2, h3⟩
          refine ⟨⟨?_, h2⟩, h3⟩
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · exact absurd h3 h0
          · exact hj
      rw [hf]
      refine congrArg (fun x => complete (m : ℤ) - x) ?_
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)]

/-- The cut set of the segment contribution at position `p`. -/
def cutShift (C : Finset ℕ) (L p : ℕ) : Finset ℕ :=
  C.filter (· ≤ p) ∪ (C.filter (fun j => p + L ≤ j)).image (· - L)

theorem mem_cutShift {C : Finset ℕ} {L p j : ℕ} :
    j ∈ cutShift C L p ↔ (j ∈ C ∧ j ≤ p) ∨ (j + L ∈ C ∧ p ≤ j) := by
  unfold cutShift
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro (h | ⟨a, ⟨h1, h2⟩, h3⟩)
    · exact Or.inl h
    · right
      have : a = j + L := by omega
      subst this
      exact ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j + L, ⟨h1, by omega⟩, by omega⟩

theorem rbQ_cutShift_eq_ribQ {C : Finset ℕ} (h0 : 0 ∉ C) (L p : ℕ) {j : ℕ} (hj : j ≤ p) :
    rbQ (cutShift C L p) j = ribQ C j := by
  rw [ribQ_eq_rbQ C h0]
  apply rbQ_congr
  intro i hi
  rw [mem_cutShift]
  constructor
  · rintro (h | ⟨_, h2⟩)
    · exact h.1
    · omega
  · intro h; exact Or.inl ⟨h, by omega⟩

/-- **Segment contribution.**  For `p + L ≤ N` the contribution is the ribbon of area `N - L` with
cut set `cutShift C L p`, times `1 - 1_{p ∈ C}` at the endpoint `N = p + L`. -/
theorem vertexW_closed {L : ℕ} (hL : 1 ≤ L) (C : Finset ℕ) (h0 : 0 ∉ C) (p : ℕ) :
    ∀ N : ℕ, p + L ≤ N → vertexW C L p N =
      (if N = p + L then 1 - (if p ∈ C then 1 else 0) else 1) * rbQ (cutShift C L p) (N - L) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hN
  rw [vertexW_eq]
  by_cases hEq : N = p + L
  · subst hEq
    rw [if_pos rfl, Nat.add_sub_cancel, rbQ_cutShift_eq_ribQ h0 L p le_rfl]
    have e1 : ((p + L : ℕ) : ℤ) - L = p := by push_cast; ring
    have hA : ∑ j ∈ (Ioo 0 (p + L)).filter (fun j => j ∈ C ∧ p + L ≤ j),
        complete (((p + L : ℕ) : ℤ) - j) * vertexW C L p j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hj
      omega
    rw [hA, sub_zero, e1]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have hf : (Ioo 0 (0 + L)).filter (fun j => j ∈ C ∧ j ≤ 0) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.notMem_empty, iff_false]
        omega
      rw [hf, Finset.sum_empty, if_neg h0]
      simp [complete_zero, ribQ_zero]
    · have hG : ∀ j, j ∈ (Ioo 0 (p + L)).filter (fun j => j ∈ C ∧ j ≤ p) ↔
          j ∈ (if p ∈ C then insert p ((Ioo 0 p).filter (· ∈ C)) else (Ioo 0 p).filter (· ∈ C)) := by
        intro j
        by_cases hpC : p ∈ C
        · simp only [hpC, if_true, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3, h4⟩
            rcases Nat.lt_or_ge j p with h | h
            · exact Or.inr ⟨⟨h1, h⟩, h3⟩
            · exact Or.inl (by omega)
          · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
            · subst h; exact ⟨⟨hp, by omega⟩, hpC, le_rfl⟩
            · exact ⟨⟨h1, by omega⟩, h3, by omega⟩
        · simp only [hpC, if_false, Finset.mem_filter, Finset.mem_Ioo]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3, h4⟩
            refine ⟨⟨h1, ?_⟩, h3⟩
            rcases Nat.lt_or_ge j p with h | h
            · exact h
            · have : j = p := by omega
              subst this; exact absurd h3 hpC
          · rintro ⟨⟨h1, h2⟩, h3⟩
            exact ⟨⟨h1, by omega⟩, h3, by omega⟩
      have hF := Finset.ext hG
      rw [hF]
      have hQ := ribQ_succ C hp
      by_cases hpC : p ∈ C
      · simp only [hpC, if_true]
        rw [Finset.sum_insert (by simp)]
        simp only [sub_self, complete_zero, one_mul, zero_mul]
        rw [hQ]; ring
      · simp only [hpC, if_false]
        rw [hQ]; ring
  · rw [if_neg hEq, one_mul]
    obtain ⟨d, hd⟩ : ∃ d, N = d + L := ⟨N - L, by omega⟩
    subst hd
    have hpd : p < d := by omega
    rw [Nat.add_sub_cancel]
    rw [rbQ_succ _ (by omega : 1 ≤ d)]
    have e1 : ((d + L : ℕ) : ℤ) - L = d := by push_cast; ring
    -- the two sums on the left
    have hSB : ∑ j ∈ (Ioo 0 (d + L)).filter (fun j => j ∈ C ∧ j ≤ p),
        complete (((d + L : ℕ) : ℤ) - L - j) * ribQ C j =
        ∑ j ∈ range p, (if j ∈ C then complete ((d : ℤ) - j) * ribQ C j else 0) +
          (if p ∈ C then complete ((d : ℤ) - p) * ribQ C p else 0) := by
      have hf : (Ioo 0 (d + L)).filter (fun j => j ∈ C ∧ j ≤ p) = (range (p + 1)).filter (· ∈ C) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨by omega, h3⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨?_, by omega⟩, h2, by omega⟩
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · exact absurd h2 h0
          · exact hj
      rw [hf, Finset.sum_filter, Finset.sum_range_succ, e1]
    have hSA : ∑ j ∈ (Ioo 0 (d + L)).filter (fun j => j ∈ C ∧ p + L ≤ j),
        complete (((d + L : ℕ) : ℤ) - j) * vertexW C L p j =
        (if p + L ∈ C then complete ((d : ℤ) - p) *
          ((1 - (if p ∈ C then 1 else 0)) * rbQ (cutShift C L p) p) else 0) +
        ∑ j ∈ Ico (p + 1) d, (if j + L ∈ C then
          complete ((d : ℤ) - j) * rbQ (cutShift C L p) j else 0) := by
      have hf : (Ioo 0 (d + L)).filter (fun j => j ∈ C ∧ p + L ≤ j) =
          (Ico (p + L) (d + L)).filter (· ∈ C) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h4, h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h2⟩, h3, h1⟩
      rw [hf, Finset.sum_filter, ← Finset.sum_Ico_add' (c := L)]
      rw [Finset.sum_eq_sum_Ico_succ_bot hpd]
      congr 1
      · by_cases hq : p + L ∈ C
        · simp only [hq, if_true]
          rw [ih (p + L) (by omega) le_rfl, if_pos rfl, Nat.add_sub_cancel]
          congr 2
          push_cast; ring_nf
        · simp [hq]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_Ico] at hj
        by_cases hq : j + L ∈ C
        · simp only [hq, if_true]
          rw [ih (j + L) (by omega) (by omega), if_neg (by omega), one_mul, Nat.add_sub_cancel]
          congr 2
          push_cast; ring_nf
        · simp [hq]
    rw [hSA, hSB]
    -- the right side
    have hR : ∑ j ∈ (range d).filter (· ∈ cutShift C L p),
        complete ((d : ℤ) - j) * rbQ (cutShift C L p) j =
        ∑ j ∈ range p, (if j ∈ C then complete ((d : ℤ) - j) * ribQ C j else 0) +
        (if p ∈ cutShift C L p then complete ((d : ℤ) - p) * ribQ C p else 0) +
        ∑ j ∈ Ico (p + 1) d, (if j + L ∈ C then
          complete ((d : ℤ) - j) * rbQ (cutShift C L p) j else 0) := by
      rw [Finset.sum_filter, ← Finset.sum_range_add_sum_Ico
        (fun j => if j ∈ cutShift C L p then
          complete ((d : ℤ) - j) * rbQ (cutShift C L p) j else 0) hpd.le,
        Finset.sum_eq_sum_Ico_succ_bot hpd, ← add_assoc]
      have k1 : ∑ j ∈ range p, (if j ∈ cutShift C L p then
            complete ((d : ℤ) - j) * rbQ (cutShift C L p) j else 0) =
          ∑ j ∈ range p, (if j ∈ C then complete ((d : ℤ) - j) * ribQ C j else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [rbQ_cutShift_eq_ribQ h0 L p hj.le]
        have : j ∈ cutShift C L p ↔ j ∈ C := by
          rw [mem_cutShift]; constructor
          · rintro (h | ⟨_, h2⟩)
            · exact h.1
            · omega
          · intro h; exact Or.inl ⟨h, by omega⟩
        simp only [this]
      have k2 : (if p ∈ cutShift C L p then
            complete ((d : ℤ) - p) * rbQ (cutShift C L p) p else 0) =
          (if p ∈ cutShift C L p then complete ((d : ℤ) - p) * ribQ C p else 0) := by
        rw [rbQ_cutShift_eq_ribQ h0 L p le_rfl]
      have k3 : ∑ j ∈ Ico (p + 1) d, (if j ∈ cutShift C L p then
            complete ((d : ℤ) - j) * rbQ (cutShift C L p) j else 0) =
          ∑ j ∈ Ico (p + 1) d, (if j + L ∈ C then
            complete ((d : ℤ) - j) * rbQ (cutShift C L p) j else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_Ico] at hj
        have : j ∈ cutShift C L p ↔ j + L ∈ C := by
          rw [mem_cutShift]; constructor
          · rintro (h | h)
            · omega
            · exact h.1
          · intro h; exact Or.inr ⟨h, by omega⟩
        simp only [this]
      rw [k1, k2, k3]
    rw [hR]
    have hp' : p ∈ cutShift C L p ↔ p ∈ C ∨ p + L ∈ C := by
      simp only [mem_cutShift, le_refl, and_true]
    rw [rbQ_cutShift_eq_ribQ h0 L p le_rfl]
    by_cases h1 : p ∈ C <;> by_cases h2 : p + L ∈ C <;> simp [h1, h2, hp'] <;> ring

end SkewRibbonPeriod
