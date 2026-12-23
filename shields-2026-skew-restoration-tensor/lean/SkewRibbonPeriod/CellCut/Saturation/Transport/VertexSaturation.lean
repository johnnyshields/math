-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/VertexSaturation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/VertexSaturation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/VertexSaturation.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.LeastCost

/-!
# Creation-gated vertex saturation

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), "Creation-gated vertex saturation":
`eq:vertex-mask`, `eq:vertex-count`, `eq:vertex-saturation`.

Let `Q_C(L + d)` be the ribbon polynomial of area `L + d` with cut set `C ⊆ (0, L + d)`, with
no pair of boundary positions at distance `L - 1` (the gate `∂_{H_{L-1}} Q = 0`), such that the
vertex sum `(V_L + δ_L) Q_C` is divisible by `m > 0` and has top coefficient `m`.  Then `m` is the
number of live vertices, the cut set is `L`-periodic in the interior (`e ∈ C ↔ e + L ∈ C` for
`0 < e < d`), and the vertex sum is `m` times the ribbon of area `d` with cut set `C`.

**Differs from the paper's route.**  The paper moves the switch of `eq:vertex-mask` by one and
argues that a changed live adjacency is a strict split or merge; here the adjacent cut sets are
compared directly, and the least-cost non-divisibility step (`equal_cost_of_dvd`) is applied to
the live ribbons without first showing they share a mask.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

/-- The interior cut set of the segment contribution at position `p`. -/
def segCuts (C : Finset ℕ) (L d p : ℕ) : Finset ℕ := (Ioo 0 d).filter (· ∈ cutShift C L p)

theorem mem_segCuts {C : Finset ℕ} {L d p j : ℕ} :
    j ∈ segCuts C L d p ↔ (0 < j ∧ j < d) ∧ ((j ∈ C ∧ j ≤ p) ∨ (j + L ∈ C ∧ p ≤ j)) := by
  unfold segCuts
  rw [Finset.mem_filter, Finset.mem_Ioo, mem_cutShift]

theorem segCuts_bounds (C : Finset ℕ) (L d p : ℕ) : ∀ k ∈ segCuts C L d p, 0 < k ∧ k < d :=
  fun k hk => (mem_segCuts.mp hk).1

theorem ribQ_cutShift_eq (C : Finset ℕ) (L d p : ℕ) :
    ribQ (cutShift C L p) d = ribQ (segCuts C L d p) d :=
  ribQ_congr_Ioo _ _ (fun j h1 h2 => by
    rw [segCuts, Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨fun h => ⟨⟨h1, h2⟩, h⟩, fun h => h.2⟩)

/-- Adjacent live positions with equal squared row cost have equal cut sets. -/
theorem segCuts_succ_eq {C : Finset ℕ} {L d : ℕ} (hL : 2 ≤ L)
    (hC : ∀ k ∈ C, 0 < k ∧ k < L + d)
    (hgate : ∀ a b : ℕ, (a = 0 ∨ a ∈ C) → (b = L + d ∨ b ∈ C) → a < b → b = a + (L - 1) → False)
    {p : ℕ} (hp : p + 1 ≤ d)
    (hcost : ribCost d (segCuts C L d p) = ribCost d (segCuts C L d (p + 1))) :
    segCuts C L d p = segCuts C L d (p + 1) := by
  have hoff : ∀ j, j ≠ p → j ≠ p + 1 → (j ∈ segCuts C L d p ↔ j ∈ segCuts C L d (p + 1)) := by
    intro j h1 h2
    rw [mem_segCuts, mem_segCuts]
    constructor
    · rintro ⟨hb, h | h⟩
      · exact ⟨hb, Or.inl ⟨h.1, by omega⟩⟩
      · exact ⟨hb, Or.inr ⟨h.1, by omega⟩⟩
    · rintro ⟨hb, h | h⟩
      · exact ⟨hb, Or.inl ⟨h.1, by omega⟩⟩
      · exact ⟨hb, Or.inr ⟨h.1, by omega⟩⟩
  by_cases hlost : 0 < p ∧ p ∉ C ∧ p + L ∈ C
  · by_cases hgain : p + 1 < d ∧ p + 1 ∈ C ∧ p + 1 + L ∉ C
    · exfalso
      exact hgate (p + 1) (p + L) (Or.inr hgain.2.1) (Or.inr hlost.2.2) (by omega) (by omega)
    · exfalso
      have hsub : segCuts C L d (p + 1) ⊆ segCuts C L d p := by
        intro j hj
        by_cases h1 : j = p
        · subst h1
          rw [mem_segCuts] at hj ⊢
          rcases hj with ⟨hb, h | h⟩
          · exact ⟨hb, Or.inl ⟨h.1, le_rfl⟩⟩
          · omega
        · by_cases h2 : j = p + 1
          · subst h2
            rw [mem_segCuts] at hj ⊢
            obtain ⟨hb, h | h⟩ := hj
            · refine ⟨hb, Or.inr ⟨?_, by omega⟩⟩
              by_contra hn
              exact hgain ⟨hb.2, h.1, hn⟩
            · exact ⟨hb, Or.inr ⟨h.1, by omega⟩⟩
          · exact (hoff j h1 h2).mpr hj
      have hne : segCuts C L d (p + 1) ≠ segCuts C L d p := by
        intro h
        have : p ∈ segCuts C L d p := by
          rw [mem_segCuts]
          exact ⟨⟨hlost.1, by omega⟩, Or.inr ⟨hlost.2.2, le_rfl⟩⟩
        rw [← h, mem_segCuts] at this
        rcases this.2 with h | h
        · exact hlost.2.1 h.1
        · omega
      have := (ribCost_le_lt (segCuts C L d p) d (segCuts C L d (p + 1))
        (segCuts_bounds C L d p) hsub).2 hne
      omega
  · by_cases hgain : p + 1 < d ∧ p + 1 ∈ C ∧ p + 1 + L ∉ C
    · exfalso
      have hsub : segCuts C L d p ⊆ segCuts C L d (p + 1) := by
        intro j hj
        by_cases h1 : j = p
        · subst h1
          rw [mem_segCuts] at hj ⊢
          obtain ⟨hb, h | h⟩ := hj
          · exact ⟨hb, Or.inl ⟨h.1, by omega⟩⟩
          · refine ⟨hb, Or.inl ⟨?_, by omega⟩⟩
            by_contra hn
            exact hlost ⟨hb.1, hn, h.1⟩
        · by_cases h2 : j = p + 1
          · subst h2
            rw [mem_segCuts] at hj ⊢
            obtain ⟨hb, h | h⟩ := hj
            · omega
            · exact ⟨hb, Or.inr ⟨h.1, le_rfl⟩⟩
          · exact (hoff j h1 h2).mp hj
      have hne : segCuts C L d p ≠ segCuts C L d (p + 1) := by
        intro h
        have : p + 1 ∈ segCuts C L d (p + 1) := by
          rw [mem_segCuts]
          exact ⟨⟨by omega, hgain.1⟩, Or.inl ⟨hgain.2.1, le_rfl⟩⟩
        rw [← h, mem_segCuts] at this
        rcases this.2 with h | h
        · omega
        · exact hgain.2.2 h.1
      have := (ribCost_le_lt (segCuts C L d (p + 1)) d (segCuts C L d p)
        (segCuts_bounds C L d (p + 1)) hsub).2 hne
      omega
    · ext j
      by_cases h1 : j = p
      · subst h1
        rw [mem_segCuts, mem_segCuts]
        constructor
        · rintro ⟨hb, h | h⟩
          · exact ⟨hb, Or.inl ⟨h.1, by omega⟩⟩
          · refine ⟨hb, Or.inl ⟨?_, by omega⟩⟩
            by_contra hn
            exact hlost ⟨hb.1, hn, h.1⟩
        · rintro ⟨hb, h | h⟩
          · exact ⟨hb, Or.inl ⟨h.1, le_rfl⟩⟩
          · omega
      · by_cases h2 : j = p + 1
        · subst h2
          rw [mem_segCuts, mem_segCuts]
          constructor
          · rintro ⟨hb, h | h⟩
            · omega
            · exact ⟨hb, Or.inr ⟨h.1, by omega⟩⟩
          · rintro ⟨hb, h | h⟩
            · refine ⟨hb, Or.inr ⟨?_, by omega⟩⟩
              by_contra hn
              exact hgain ⟨hb.2, h.1, hn⟩
            · exact ⟨hb, Or.inr ⟨h.1, by omega⟩⟩
        · exact hoff j h1 h2

/-- **Periodicity in the interior** from equal cut sets at adjacent live positions. -/
theorem mask_of_live {C : Finset ℕ} {L d : ℕ} (hL : 2 ≤ L)
    (hC : ∀ k ∈ C, 0 < k ∧ k < L + d)
    (hgate : ∀ a b : ℕ, (a = 0 ∨ a ∈ C) → (b = L + d ∨ b ∈ C) → a < b → b = a + (L - 1) → False)
    (hadj : ∀ p, p + 1 ≤ d → VLive C L d p → VLive C L d (p + 1) →
      segCuts C L d p = segCuts C L d (p + 1)) :
    ∀ e, 0 < e → e < d → (e ∈ C ↔ e + L ∈ C) := by
  intro e he1 he2
  have h0 : 0 ∉ C := fun h => by have := (hC 0 h).1; omega
  constructor
  · intro heC
    by_contra hne
    by_cases hLC : e = 1 ∧ L ∈ C
    · obtain ⟨rfl, hLC⟩ := hLC
      exact hgate 1 L (Or.inr heC) (Or.inr hLC) (by omega) (by omega)
    · have hl0 : VLive C L d (e - 1) := by
        unfold VLive
        refine ⟨fun h => hLC ⟨by omega, h.2⟩, fun h => by omega⟩
      have hl1 : VLive C L d e := by
        unfold VLive
        exact ⟨fun h => by omega, fun h => by omega⟩
      have heq := hadj (e - 1) (by omega) hl0 (by rwa [Nat.sub_add_cancel he1]) 
      rw [Nat.sub_add_cancel he1] at heq
      have hm : e ∈ segCuts C L d e := by
        rw [mem_segCuts]; exact ⟨⟨he1, he2⟩, Or.inl ⟨heC, le_rfl⟩⟩
      rw [← heq, mem_segCuts] at hm
      rcases hm.2 with h | h
      · omega
      · exact hne h.1
  · intro heC
    by_contra hne
    by_cases hdC : e + 1 = d ∧ d ∈ C
    · obtain ⟨hd, hdC⟩ := hdC
      exact hgate d (e + L) (Or.inr hdC) (Or.inr heC) (by omega) (by omega)
    · have hl0 : VLive C L d e := by
        unfold VLive
        exact ⟨fun h => by omega, fun h => by omega⟩
      have hl1 : VLive C L d (e + 1) := by
        unfold VLive
        exact ⟨fun h => by omega, fun h => hdC ⟨h.1, h.2⟩⟩
      have heq := hadj e (by omega) hl0 hl1
      have hm : e ∈ segCuts C L d e := by
        rw [mem_segCuts]; exact ⟨⟨he1, he2⟩, Or.inr ⟨heC, le_rfl⟩⟩
      rw [heq, mem_segCuts] at hm
      rcases hm.2 with h | h
      · exact hne h.1
      · omega

theorem card_live (C : Finset ℕ) (L : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ((range (d + 1)).filter (VLive C L d)).card +
      (if L ∈ C then 1 else 0) + (if d ∈ C then 1 else 0) = d + 1 := by
  have h := Finset.card_filter_add_card_filter_not (s := range (d + 1)) (VLive C L d)
  rw [Finset.card_range] at h
  have hN : (range (d + 1)).filter (fun p => ¬ VLive C L d p) =
      (if L ∈ C then {0} else ∅) ∪ (if d ∈ C then {d} else ∅) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, VLive, Finset.mem_union]
    by_cases h1 : L ∈ C <;> by_cases h2 : d ∈ C <;> simp [h1, h2] <;> omega
  rw [hN] at h
  by_cases h1 : L ∈ C <;> by_cases h2 : d ∈ C
  · rw [Finset.card_union_of_disjoint (by simp [h1, h2]; omega)] at h
    simp [h1, h2] at h ⊢; omega
  · simp [h1, h2] at h ⊢; omega
  · simp [h1, h2] at h ⊢; omega
  · simp [h1, h2] at h ⊢; omega

/-- **Creation-gated vertex saturation** (`eq:vertex-saturation`). -/
theorem vertex_saturation {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d) (C : Finset ℕ)
    (hC : ∀ k ∈ C, 0 < k ∧ k < L + d)
    (hgate : ∀ a b : ℕ, (a = 0 ∨ a ∈ C) → (b = L + d ∨ b ∈ C) → a < b → b = a + (L - 1) → False)
    {m : ℕ} (hm : 0 < m)
    (hdiv : ∀ e, ∃ z : ℤ, (vertDer L (ribQ C (L + d))).coeff e = (m : ℚ) * z)
    (htop : (vertDer L (ribQ C (L + d))).coeff (Finsupp.single (Nat.toPNat' d) 1) = m) :
    (∀ e, 0 < e → e < d → (e ∈ C ↔ e + L ∈ C)) ∧
    m + (if L ∈ C then 1 else 0) + (if d ∈ C then 1 else 0) = d + 1 ∧
    vertDer L (ribQ C (L + d)) = (m : ℚ) • ribQ C d := by
  have h0 : 0 ∉ C := fun h => by have := (hC 0 h).1; omega
  set Lv := (range (d + 1)).filter (VLive C L d) with hLv
  have hW : vertDer L (ribQ C (L + d)) = ∑ p ∈ Lv, ribQ (segCuts C L d p) d := by
    rw [vertDer_ribQ_live (by omega) C h0 hd, hLv, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs
    · rw [ribQ_cutShift_eq]
    · rfl
  have hcard : Lv.card = m := by
    rw [hW, MvPolynomial.coeff_sum] at htop
    have : ∀ p ∈ Lv, (ribQ (segCuts C L d p) d).coeff (Finsupp.single (Nat.toPNat' d) 1) = 1 :=
      fun p _ => coeff_ribQ_top _ hd
    rw [Finset.sum_congr rfl this] at htop
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at htop
    exact_mod_cast htop
  have hcost := equal_cost_of_dvd hd Lv (segCuts C L d) (segCuts_bounds C L d) hm hcard
    (fun e => by rw [← hW]; exact hdiv e)
  have hmask : ∀ e, 0 < e → e < d → (e ∈ C ↔ e + L ∈ C) := by
    refine mask_of_live hL hC hgate ?_
    intro p hp h1 h2
    apply segCuts_succ_eq hL hC hgate hp
    exact hcost p (by rw [hLv, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, h1⟩)
      (p + 1) (by rw [hLv, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, h2⟩)
  refine ⟨hmask, ?_, ?_⟩
  · have := card_live C L hd
    rw [← hLv, hcard] at this
    exact this
  · rw [hW]
    have : ∀ p ∈ Lv, ribQ (segCuts C L d p) d = ribQ C d := by
      intro p _
      apply ribQ_congr_Ioo
      intro j hj1 hj2
      rw [mem_segCuts]
      have hj := hmask j hj1 hj2
      constructor
      · rintro ⟨_, h | h⟩
        · exact h.1
        · exact hj.mpr h.1
      · intro h
        refine ⟨⟨hj1, hj2⟩, ?_⟩
        rcases le_total j p with hjp | hjp
        · exact Or.inl ⟨h, hjp⟩
        · exact Or.inr ⟨hj.mp h, hjp⟩
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℚ]

end SkewRibbonPeriod
