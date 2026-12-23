/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadFreeEval
import SkewRestorationBash.Exit.StraightHeadSlotOccCount

/-!
# The number of free-head grids

For a diagram whose placed child blocks sit on distinct, non-adjacent interior slots, the grids
\(1 \le j \le M-1\) with neither slot \(j\) nor slot \(j-1\) occupied number \(M - 1 - 2r\), where
\(r\) is the number of occupied slots.  This holds for the source and for the mate alike.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod

theorem free_grid_card_of_occ (occ : ℕ → Prop) [DecidablePred occ] {M : ℕ}
    (hd : ∀ j, occ j → ¬ occ (j + 1)) (h0 : ¬ occ 0) (hlt : ∀ j, occ j → j + 1 < M) :
    ((Finset.Icc 1 (M - 1)).filter (fun j => ¬ occ j ∧ ¬ occ (j - 1))).card +
      2 * ((Finset.range M).filter occ).card = M - 1 := by
  set O := (Finset.range M).filter occ with hO
  have hsub : O ∪ O.image (· + 1) ⊆ Finset.Icc 1 (M - 1) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · have h' := Finset.mem_filter.mp h
      have := hlt x h'.2
      have : x ≠ 0 := fun e => h0 (e ▸ h'.2)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      have h' := Finset.mem_filter.mp hy
      have := hlt y h'.2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdisj : Disjoint O (O.image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    exact hd y (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  have hcu : (O ∪ O.image (· + 1)).card = 2 * O.card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    ring
  have hfree : (Finset.Icc 1 (M - 1)).filter (fun j => ¬ occ j ∧ ¬ occ (j - 1)) =
      Finset.Icc 1 (M - 1) \ (O ∪ O.image (· + 1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, hO,
      Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hj, h1, h2⟩
      refine ⟨hj, ?_⟩
      rintro (⟨-, h⟩ | ⟨y, ⟨-, hy⟩, rfl⟩)
      · exact h1 h
      · simp at h2
        exact h2 hy
    · rintro ⟨hj, hn⟩
      refine ⟨hj, fun h => hn (Or.inl ⟨by omega, h⟩), fun h => hn (Or.inr ⟨j - 1, ⟨by omega, h⟩, by omega⟩)⟩
  rw [hfree, Finset.card_sdiff_of_subset hsub, hcu]
  simp only [Nat.card_Icc]
  have : 2 * O.card ≤ M - 1 := by
    have := Finset.card_le_card hsub
    rw [hcu] at this
    simpa using this
  omega

open scoped Classical in
theorem free_card_generic {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C G : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hd : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hG : IsConnectedSkew G)
    (hwhole : cellSchur G = cellSchur (η.compose C)) {n : ℕ}
    (hspan : span G = n + 1) (hN : n + 1 = span C * η.period.toNat + η.width) :
    ((Finset.Icc 1 (span C - 1)).filter (fun j =>
        ¬ PlacedPositiveComponent (chartBeta G) (j * η.period.toNat)
          (j * η.period.toNat + (η.period.toNat + η.width)) ∧
        ¬ PlacedPositiveComponent (chartBeta G) ((j - 1) * η.period.toNat)
          ((j - 1) * η.period.toNat + (η.period.toNat + η.width)))).card +
      2 * (SkewRibbonPeriod.interior C).card = span C - 1 := by
  set p := η.period.toNat with hp
  set M := span C with hMdef
  have hr := occupied_slots_card hη hq hC hC₂ hd hne hG hwhole (hspan.trans hN)
  have := free_grid_card_of_occ
    (fun j => PlacedPositiveComponent (chartBeta G) (j * p) (j * p + (p + η.width))) (M := M)
    (by
      intro j h1 h2
      refine cells_placed_disjoint h1 h2 ?_ ?_ <;>
        · have : (j + 1) * p = j * p + p := by ring
          omega)
    (by
      intro h
      have := cellsStart_zero G p (p + η.width)
      rw [cellsStartIndicator_eq_ite, if_pos (by simpa using h)] at this
      omega)
    (by
      intro j hj
      have h := placed_end_lt hG hspan hj
      by_contra hge
      have : M * p ≤ (j + 1) * p := Nat.mul_le_mul_right p (by omega)
      have e : (j + 1) * p = j * p + p := by ring
      omega)
  rw [hr] at this
  exact this

open scoped Classical in
theorem free_heads_card_eq {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hd : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose C)) {n : ℕ} (hM : 1 ≤ span C)
    (hspan : span H = n + 1) (hN : n + 1 = span C * η.period.toNat + η.width) :
    ((Finset.Icc 1 (span C - 1)).filter (fun j =>
        ¬ PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
          (j * η.period.toNat + (η.period.toNat + η.width)) ∧
        ¬ PlacedPositiveComponent (chartBeta H) ((j - 1) * η.period.toNat)
          ((j - 1) * η.period.toNat + (η.period.toNat + η.width)))).card =
      ((Finset.Icc 1 (span C - 1)).filter
        (fun j => coarseX C j = 1 ∧ coarseY C j = 1)).card +
      ((Finset.Icc 1 (span C - 1)).filter
        (fun j => coarseX C j = 0 ∧ coarseY C j = 0)).card := by
  have hF : IsConnectedSkew (η.compose C) := hη.isConnectedSkew_compose hC
  have hspanF : span (η.compose C) = n + 1 := by
    rw [← hspan]; exact span_eq_of_cellSchur_eq hF hH hwhole.symm
  have e1 := free_card_generic hη hq hC hC₂ hd hne hH hwhole hspan hN
  have e2 := free_card_generic hη hq hC hC₂ hd hne hF rfl hspanF hN
  have hFeq : ((Finset.Icc 1 (span C - 1)).filter (fun j =>
        ¬ PlacedPositiveComponent (chartBeta (η.compose C)) (j * η.period.toNat)
          (j * η.period.toNat + (η.period.toNat + η.width)) ∧
        ¬ PlacedPositiveComponent (chartBeta (η.compose C)) ((j - 1) * η.period.toNat)
          ((j - 1) * η.period.toNat + (η.period.toNat + η.width)))) =
      (Finset.Icc 1 (span C - 1)).filter (fun j => coarseX C j = 1 ∧ coarseY C j = 1) ∪
      (Finset.Icc 1 (span C - 1)).filter (fun j => coarseX C j = 0 ∧ coarseY C j = 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
    constructor
    · rintro ⟨hj, h⟩
      rcases (free_grid_iff_bits hη hq hC hC₂ hd hne hj.1 (by omega)).mp h with h | h
      · exact Or.inl ⟨hj, h⟩
      · exact Or.inr ⟨hj, h⟩
    · rintro (⟨hj, h⟩ | ⟨hj, h⟩)
      · exact ⟨hj, (free_grid_iff_bits hη hq hC hC₂ hd hne hj.1 (by omega)).mpr (Or.inl h)⟩
      · exact ⟨hj, (free_grid_iff_bits hη hq hC hC₂ hd hne hj.1 (by omega)).mpr (Or.inr h)⟩
  have hdis : Disjoint
      ((Finset.Icc 1 (span C - 1)).filter (fun j => coarseX C j = 1 ∧ coarseY C j = 1))
      ((Finset.Icc 1 (span C - 1)).filter (fun j => coarseX C j = 0 ∧ coarseY C j = 0)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  rw [hFeq, Finset.card_union_of_disjoint hdis] at e2
  omega

end SkewRestorationBash
