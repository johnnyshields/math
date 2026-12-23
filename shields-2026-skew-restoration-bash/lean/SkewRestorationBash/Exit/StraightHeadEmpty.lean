/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadSlotRank
import SkewRestorationBash.Exit.StraightHeadSlotCount
import SkewRestorationBash.Exit.StraightHeadFreeHeads
import SkewRestorationBash.Exit.StraightHeadBudget

/-!
# Heads of width zero are absence or the unit

A balanced window of the proper square of length one has at most one row and one column, both at
the same position; its determinant is one and its rank is zero or one
(`a27geometry:straight-head-consumer`, the EMPTY case).
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField letterOf)

open scoped Classical in
theorem properWindow_len_one {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ)) (a : ℕ)
    (hcw : ∀ i, (a ≤ (wholeProperRows P hT i).val ∧ (wholeProperRows P hT i).val < a + 1) ↔
      (a ≤ (wholeProperCols P hT i).val ∧ (wholeProperCols P hT i).val < a + 1)) :
    properWindowDet P hT a (a + 1) = 1 ∧ properWindowRank P hT a (a + 1) ≤ 1 := by
  have hrank : properWindowRank P hT a (a + 1) ≤ 1 := by
    rw [properWindowRank_eq_windowSet]
    apply Finset.card_le_one.mpr
    intro i hi j hj
    simp only [windowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact (wholeProperRows P hT).injective (Fin.ext (by omega))
  refine ⟨?_, hrank⟩
  by_cases hex : ∃ i, a ≤ (wholeProperRows P hT i).val ∧ (wholeProperRows P hT i).val < a + 1
  · obtain ⟨i0, hi0⟩ := hex
    have hcol := (hcw i0).1 hi0
    unfold properWindowDet blockDet
    let U : Unique {i : Fin r // a ≤ (wholeProperRows P hT i).val ∧
        (wholeProperRows P hT i).val < a + 1} :=
      { default := ⟨i0, hi0⟩
        uniq := fun x => Subtype.ext ((wholeProperRows P hT).injective
          (Fin.ext (by
            have h1 := x.2
            have h2 := hi0
            show (wholeProperRows P hT x.1).val = (wholeProperRows P hT i0).val
            omega))) }
    rw [Matrix.det_unique]
    have e1 : (wholeProperRows P hT i0).val = a := by omega
    have e2 : (wholeProperCols P hT i0).val = a := by omega
    have hd : (default : {i : Fin r // a ≤ (wholeProperRows P hT i).val ∧
        (wholeProperRows P hT i).val < a + 1}) = ⟨i0, hi0⟩ := rfl
    simp only [Matrix.toSquareBlockProp, Matrix.of_apply, Matrix.toBlock_apply]
    rw [hd]
    show letterOf physicalLetters (((wholeProperRows P hT i0).val : ℤ) -
      ((wholeProperCols P hT i0).val : ℤ)) = 1
    rw [e1, e2, sub_self]
    simp [letterOf, physicalLetters]
  · push Not at hex
    exact properWindowDet_empty P hT (fun i h => absurd h.2 (not_lt.mpr (by
      have := hex i h.1; omega)))

open scoped Classical in
/-- At width zero every free head of the mate is absence or its genuine unit: determinant one and
rank at most one. -/
theorem cells_free_heads_native_empty {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n : ℕ} (hspan : span H = n + 1) (hN : n + 1 = span C * η.period.toNat + η.width)
    (hw0 : η.width = 0) (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {j : ℕ} (hj : j ∈ freeHeadGrids (fun j => PlacedPositiveComponent (chartBeta H)
      (j * η.period.toNat) (j * η.period.toNat + (η.period.toNat + η.width))) (span C)) :
    properWindowDet (cellProfile H).2 hTH (j * η.period.toNat) (j * η.period.toNat + (η.width + 1))
        = 1 ∧
      properWindowRank (cellProfile H).2 hTH (j * η.period.toNat)
        (j * η.period.toNat + (η.width + 1)) ≤ 1 := by
  set p := η.period.toNat with hpdef
  set M := span C with hMdef
  rw [freeHeadGrids, Finset.mem_filter, Finset.mem_range] at hj
  obtain ⟨hjM, hjv, hjp⟩ := hj
  change j < M + 1 at hjM
  change n + 1 = M * p + η.width at hN
  have hgrid : ∀ j, j < M → GridBoundaryReturn H (j * p) (p + η.width) (η.width + 1) ∧
      GridBoundaryReturn H (j * p) (p + η.width) p := by
    intro j hj
    have h1 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inl rfl)
    have h2 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inr rfl)
    exact ⟨h1.2.1, h2.2.1⟩
  have hbeyond : ∀ L, n + 1 ≤ L → ∀ i,
      (wholeProperRows (cellProfile H).2 hTH i).val < L ↔
        (wholeProperCols (cellProfile H).2 hTH i).val < L := by
    intro L hL i
    have h1 := (wholeProperRows (cellProfile H).2 hTH i).isLt
    have h2 := (wholeProperCols (cellProfile H).2 hTH i).isLt
    constructor <;> intro _ <;> omega
  have cut1 : ∀ i, (wholeProperRows (cellProfile H).2 hTH i).val < j * p ↔
      (wholeProperCols (cellProfile H).2 hTH i).val < j * p := by
    by_cases h0 : j = 0
    · subst h0
      intro i; simp
    · have hv : ¬ PlacedPositiveComponent (chartBeta H) ((j - 1) * p)
          ((j - 1) * p + (p + η.width)) := hjp.resolve_left h0
      have hj1 : j - 1 < M := by omega
      have := actual_vacant_grid_cut' (hgrid (j - 1) hj1).2 hv
      have e : (j - 1) * p + p = j * p := by
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      rw [e] at this
      exact properFlags_cut hTH this
  have cut2 : ∀ i, (wholeProperRows (cellProfile H).2 hTH i).val < j * p + (η.width + 1) ↔
      (wholeProperCols (cellProfile H).2 hTH i).val < j * p + (η.width + 1) := by
    by_cases hlt : j < M
    · have := actual_vacant_grid_cut' (hgrid j hlt).1 hjv
      exact properFlags_cut hTH (by simpa [Nat.add_assoc] using this)
    · have hjeq : j = M := by omega
      apply hbeyond
      subst hjeq
      omega
  rw [hw0] at cut2 ⊢
  exact properWindow_len_one _ hTH (j * p) (fun i => by
    have a1 := cut1 i
    have a2 := cut2 i
    constructor <;> rintro ⟨x, y⟩ <;> refine ⟨?_, ?_⟩ <;> omega)

end SkewRestorationBash
