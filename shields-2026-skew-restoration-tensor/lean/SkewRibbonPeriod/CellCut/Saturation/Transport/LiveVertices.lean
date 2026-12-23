-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/LiveVertices.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/LiveVertices.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/LiveVertices.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.Monomials

/-!
# The vertex sum is a sum of live ribbons

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), `eq:vertex-mask` and `eq:vertex-count`.

For a ribbon of area `L + d` with cut set `C`, `(V_L + δ_L) Q_C(L + d)` is the sum, over the
positions `p ∈ [0, d]` other than the zero endpoints (`p = 0` with `L ∈ C`, `p = d` with
`d ∈ C`), of the ribbons of area `d` with cut set `cutShift C L p`.  Every ribbon has top
coefficient one.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

/-- A vertex position is live unless it is a zero endpoint. -/
def VLive (C : Finset ℕ) (L d p : ℕ) : Prop :=
  ¬ (p = 0 ∧ L ∈ C) ∧ ¬ (p = d ∧ d ∈ C)

instance (C : Finset ℕ) (L d p : ℕ) : Decidable (VLive C L d p) := by
  unfold VLive; infer_instance

theorem rbQ_of_zero_mem (A : Finset ℕ) (h0 : 0 ∈ A) : ∀ m : ℕ, 1 ≤ m → rbQ A m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rw [rbQ_succ A hm]
    have hf : (range m).filter (· ∈ A) = insert 0 (((range m).filter (· ∈ A)).erase 0) := by
      rw [Finset.insert_erase]
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, h0⟩
    rw [hf, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hz : ∑ j ∈ ((range m).filter (· ∈ A)).erase 0, complete ((m : ℤ) - j) * rbQ A j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj0 := Finset.ne_of_mem_erase hj
      have hjm := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
      rw [ih j hjm (by omega), mul_zero]
    rw [hz, rbQ_zero]
    simp

theorem ribQ_congr_Ioo (A B : Finset ℕ) {N : ℕ}
    (h : ∀ j, 0 < j → j < N → (j ∈ A ↔ j ∈ B)) : ribQ A N = ribQ B N := by
  unfold ribQ
  have hf : (Ioo 0 N).filter (· ∈ A) = (Ioo 0 N).filter (· ∈ B) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, (h j h1 h2).1 h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, (h j h1 h2).2 h3⟩
  rw [hf]

/-- The segment contribution at a position `p ≤ d`: zero at a zero endpoint, else the ribbon of
area `d` with cut set `cutShift C L p`. -/
theorem vertexW_live {L : ℕ} (hL : 1 ≤ L) (C : Finset ℕ) (h0 : 0 ∉ C) {d : ℕ} (hd : 1 ≤ d)
    {p : ℕ} (hp : p ≤ d) :
    vertexW C L p (L + d) =
      if VLive C L d p then ribQ (cutShift C L p) d else 0 := by
  rw [vertexW_closed hL C h0 p (L + d) (by omega), Nat.add_sub_cancel_left]
  have hmem0 : 0 ∈ cutShift C L p ↔ (p = 0 ∧ L ∈ C) := by
    rw [mem_cutShift]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact absurd h.1 h0
      · exact ⟨by omega, by simpa using h1⟩
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨by simpa using h2, by omega⟩
  by_cases hpd : p = d
  · subst hpd
    have e : L + p = p + L := by ring
    rw [e, if_pos rfl]
    have hn : 0 ∉ cutShift C L p := by
      rw [hmem0]; rintro ⟨h1, _⟩; omega
    rw [← ribQ_eq_rbQ _ (by exact hn)]
    unfold VLive
    by_cases hpC : p ∈ C
    · simp [hpC]
    · have : ¬ (p = 0 ∧ L ∈ C) := by rintro ⟨h1, _⟩; omega
      simp [hpC, this]
  · have e : L + d ≠ p + L := by omega
    rw [if_neg e, one_mul]
    by_cases hz : p = 0 ∧ L ∈ C
    · rw [rbQ_of_zero_mem _ (hmem0.mpr hz) d hd]
      unfold VLive
      simp [hz]
    · have hn : 0 ∉ cutShift C L p := fun h => hz (hmem0.mp h)
      rw [← ribQ_eq_rbQ _ hn]
      unfold VLive
      have : ¬ (p = d ∧ d ∈ C) := fun h => hpd h.1
      simp [hz, this]

/-- **Vertex sum** as a sum of live ribbons. -/
theorem vertDer_ribQ_live {L : ℕ} (hL : 1 ≤ L) (C : Finset ℕ) (h0 : 0 ∉ C) {d : ℕ} (hd : 1 ≤ d) :
    vertDer L (ribQ C (L + d)) =
      ∑ p ∈ range (d + 1), if VLive C L d p then ribQ (cutShift C L p) d else 0 := by
  rw [vertDer_ribQ hL C (L + d)]
  have hs : ∑ p ∈ range (L + d + 1), (if p + L ≤ L + d then vertexW C L p (L + d) else 0) =
      ∑ p ∈ range (d + 1), vertexW C L p (L + d) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext p; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intros; rfl
  rw [hs]
  apply Finset.sum_congr rfl
  intro p hp
  exact vertexW_live hL C h0 hd (by have := Finset.mem_range.mp hp; omega)

/-- Every ribbon polynomial has top coefficient one. -/
theorem coeff_ribQ_top (C : Finset ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (ribQ C d).coeff (Finsupp.single (Nat.toPNat' d) 1) = 1 := by
  rw [coeff_ribQ C hd]
  rw [Finset.sum_eq_single ∅]
  · rw [ribExpo_empty]; simp
  · intro K hK hne
    rw [Finset.mem_powerset] at hK
    have hK' : ∀ k ∈ K, 0 < k ∧ k < d := fun k hk => by
      have := Finset.mem_Ioo.mp (Finset.mem_filter.mp (hK hk)).1
      exact this
    rw [if_neg, mul_zero]
    intro h
    have h1 := degExpo_ribExpo K d hd hK'
    rw [h, degExpo_single] at h1
    have : K.card = 0 := by omega
    exact hne (Finset.card_eq_zero.mp this)
  · intro h; exact absurd (Finset.empty_mem_powerset _) h

end SkewRibbonPeriod
