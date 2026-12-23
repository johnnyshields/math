/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadHeadBits
import SkewRestorationBash.Exit.StraightHeadSlotCentral

/-!
# The free heads of the source are `a^u b^z`

The free interior grids of `η.compose C` are exactly the grids whose two coarse bits are `(1,1)`
or `(0,0)`; all head windows at grids with the same bits agree in determinant and in row count.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem exists_const_on {K : Type*} [Inhabited K] (S : Finset ℕ) (f : ℕ → K)
    (h : ∀ j ∈ S, ∀ j' ∈ S, f j = f j') : ∃ a, ∀ j ∈ S, f j = a := by
  by_cases hS : S.Nonempty
  · obtain ⟨j0, hj0⟩ := hS
    exact ⟨f j0, fun j hj => h j hj j0 hj0⟩
  · exact ⟨default, fun j hj => absurd ⟨j, hj⟩ hS⟩

open scoped Classical in
theorem free_heads_source_eval {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hd : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) {n : ℕ}
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hGF : ∀ j, j < span C → GridBoundaryReturn (η.compose C) (j * η.period.toNat)
        (η.period.toNat + η.width) (η.width + 1) ∧
      GridBoundaryReturn (η.compose C) (j * η.period.toNat) (η.period.toNat + η.width)
        η.period.toNat) :
    ∃ (a b : CohField) (ra rb : ℕ),
      (∏ j ∈ (Finset.Icc 1 (span C - 1)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta (η.compose C)) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)) ∧
          ¬ PlacedPositiveComponent (chartBeta (η.compose C)) ((j - 1) * η.period.toNat)
            ((j - 1) * η.period.toNat + (η.period.toNat + η.width))),
        properWindowDet (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1))) =
        a ^ ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 1 ∧ coarseY C j = 1)).card *
          b ^ ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 0 ∧ coarseY C j = 0)).card ∧
      (∑ j ∈ (Finset.Icc 1 (span C - 1)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta (η.compose C)) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)) ∧
          ¬ PlacedPositiveComponent (chartBeta (η.compose C)) ((j - 1) * η.period.toNat)
            ((j - 1) * η.period.toNat + (η.period.toNat + η.width))),
        (properWindowRows (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1))).card) =
        ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 1 ∧ coarseY C j = 1)).card * ra +
          ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 0 ∧ coarseY C j = 0)).card * rb ∧
      (∀ j ∈ (Finset.Icc 1 (span C - 1)).filter (fun j => coarseX C j = 1 ∧ coarseY C j = 1),
        properWindowDet (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1)) = a ∧
        (properWindowRows (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1))).card = ra) ∧
      (∀ j ∈ (Finset.Icc 1 (span C - 1)).filter (fun j => coarseX C j = 0 ∧ coarseY C j = 0),
        properWindowDet (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1)) = b ∧
        (properWindowRows (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1))).card = rb) := by
  set p := η.period.toNat with hp
  set w₀ := η.width with hw₀
  set M := span C with hM
  -- balance of the head window at every free grid
  have hbal : ∀ j, 1 ≤ j → j < M →
      (¬ PlacedPositiveComponent (chartBeta (η.compose C)) (j * p) (j * p + (p + w₀)) ∧
        ¬ PlacedPositiveComponent (chartBeta (η.compose C)) ((j - 1) * p)
          ((j - 1) * p + (p + w₀))) →
      ∀ i, (j * p ≤ (wholeProperRows (cellProfile (η.compose C)).2 hTF i).val ∧
          (wholeProperRows (cellProfile (η.compose C)).2 hTF i).val < j * p + (w₀ + 1)) ↔
        (j * p ≤ (wholeProperCols (cellProfile (η.compose C)).2 hTF i).val ∧
          (wholeProperCols (cellProfile (η.compose C)).2 hTF i).val < j * p + (w₀ + 1)) := by
    intro j hj hjM ⟨hv, hv'⟩
    have cut1 : HasSquareCutBefore (fun i => (wholeProperRows (cellProfile (η.compose C)).2 hTF i).val)
        (fun i => (wholeProperCols (cellProfile (η.compose C)).2 hTF i).val) (j * p) :=
      properFlags_cut hTF (by
        have := actual_vacant_grid_cut' (hGF (j - 1) (by omega)).2 hv'
        have e : (j - 1) * p + p = j * p := by
          obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; ring
        rw [e] at this; exact this)
    have cut2 : HasSquareCutBefore (fun i => (wholeProperRows (cellProfile (η.compose C)).2 hTF i).val)
        (fun i => (wholeProperCols (cellProfile (η.compose C)).2 hTF i).val)
        (j * p + (w₀ + 1)) :=
      properFlags_cut hTF (by
        have := actual_vacant_grid_cut' (hGF j hjM).1 hv
        simpa [Nat.add_assoc] using this)
    exact window_balanced_of_cuts cut1 cut2
  have hdisj : Disjoint ((Finset.Icc 1 (M - 1)).filter (fun j => coarseX C j = 1 ∧ coarseY C j = 1))
      ((Finset.Icc 1 (M - 1)).filter (fun j => coarseX C j = 0 ∧ coarseY C j = 0)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    omega
  have hset : (Finset.Icc 1 (M - 1)).filter (fun j =>
        ¬ PlacedPositiveComponent (chartBeta (η.compose C)) (j * p) (j * p + (p + w₀)) ∧
        ¬ PlacedPositiveComponent (chartBeta (η.compose C)) ((j - 1) * p)
          ((j - 1) * p + (p + w₀))) =
      (Finset.Icc 1 (M - 1)).filter (fun j => coarseX C j = 1 ∧ coarseY C j = 1) ∪
        (Finset.Icc 1 (M - 1)).filter (fun j => coarseX C j = 0 ∧ coarseY C j = 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨hj, hf⟩
      have := (free_grid_iff_bits hη hq hC hC₂ hd hne hj.1 (by omega)).mp hf
      rcases this with h | h
      · exact Or.inl ⟨hj, h⟩
      · exact Or.inr ⟨hj, h⟩
    · rintro (⟨hj, h⟩ | ⟨hj, h⟩)
      · exact ⟨hj, (free_grid_iff_bits hη hq hC hC₂ hd hne hj.1 (by omega)).mpr (Or.inl h)⟩
      · exact ⟨hj, (free_grid_iff_bits hη hq hC hC₂ hd hne hj.1 (by omega)).mpr (Or.inr h)⟩
  -- constants on the two classes
  have hcls : ∀ (x y : ℕ), (∃ S : Finset ℕ, S = (Finset.Icc 1 (M - 1)).filter
      (fun j => coarseX C j = x ∧ coarseY C j = y)) →
      (x = y) → ∃ (a : CohField) (ra : ℕ), ∀ j ∈ (Finset.Icc 1 (M - 1)).filter
        (fun j => coarseX C j = x ∧ coarseY C j = y),
        properWindowDet (cellProfile (η.compose C)).2 hTF (j * p) (j * p + (w₀ + 1)) = a ∧
        (properWindowRows (cellProfile (η.compose C)).2 hTF (j * p) (j * p + (w₀ + 1))).card = ra := by
    intro x y _ hxy
    have key : ∀ j ∈ (Finset.Icc 1 (M - 1)).filter (fun j => coarseX C j = x ∧ coarseY C j = y),
        ∀ j' ∈ (Finset.Icc 1 (M - 1)).filter (fun j => coarseX C j = x ∧ coarseY C j = y),
        properWindowDet (cellProfile (η.compose C)).2 hTF (j * p) (j * p + (w₀ + 1)) =
          properWindowDet (cellProfile (η.compose C)).2 hTF (j' * p) (j' * p + (w₀ + 1)) ∧
        (properWindowRows (cellProfile (η.compose C)).2 hTF (j * p) (j * p + (w₀ + 1))).card =
          (properWindowRows (cellProfile (η.compose C)).2 hTF (j' * p) (j' * p + (w₀ + 1))).card := by
      intro j hj j' hj'
      obtain ⟨hj1, hjb⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj1', hjb'⟩ := Finset.mem_filter.mp hj'
      have hjr := Finset.mem_Icc.mp hj1
      have hjr' := Finset.mem_Icc.mp hj1'
      have hfree : ∀ jj, 1 ≤ jj → jj < M → coarseX C jj = x → coarseY C jj = y →
          (¬ PlacedPositiveComponent (chartBeta (η.compose C)) (jj * p) (jj * p + (p + w₀)) ∧
            ¬ PlacedPositiveComponent (chartBeta (η.compose C)) ((jj - 1) * p)
              ((jj - 1) * p + (p + w₀))) := by
        intro jj h1 h2 hx hy
        have hcells : ∀ Y ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
            Y.card = 1 := (hasDiscreteInterior_iff_singleton_components C).mp hd
        have hpat := cellBitPattern_of_single_cells hC hcells
        have hb := hpat.1 jj h1 (by have : CornerGluing.span C = span C := rfl; omega)
        refine (free_grid_iff_bits hη hq hC hC₂ hd hne h1 h2).mpr ?_
        omega
      refine head_window_eq_of_bits hη hq hC hM hN hw hTF (by omega) (by omega) (by omega) (by omega) ?_ ?_
        (hbal j (by omega) (by omega) (hfree j (by omega) (by omega) hjb.1 hjb.2))
        (hbal j' (by omega) (by omega) (hfree j' (by omega) (by omega) hjb'.1 hjb'.2))
      · have e1 : (Xw C (j : ℤ)).toNat = x := hjb.1
        have e2 : (Xw C (j' : ℤ)).toNat = x := hjb'.1
        have b1 := Xw_bit hC (show (0 : ℤ) ≤ j by positivity) (by exact_mod_cast (by omega : j ≤ span C))
        have b2 := Xw_bit hC (show (0 : ℤ) ≤ j' by positivity) (by exact_mod_cast (by omega : j' ≤ span C))
        omega
      · have e1 : (Yw C (j : ℤ)).toNat = y := hjb.2
        have e2 : (Yw C (j' : ℤ)).toNat = y := hjb'.2
        have b1 := Yw_bit hC (show (0 : ℤ) ≤ j by positivity) (by exact_mod_cast (by omega : j ≤ span C))
        have b2 := Yw_bit hC (show (0 : ℤ) ≤ j' by positivity) (by exact_mod_cast (by omega : j' ≤ span C))
        omega
    obtain ⟨a, ha⟩ := exists_const_on _
      (fun j => properWindowDet (cellProfile (η.compose C)).2 hTF (j * p) (j * p + (w₀ + 1)))
      (fun j hj j' hj' => (key j hj j' hj').1)
    obtain ⟨ra, hra⟩ := exists_const_on _
      (fun j => (properWindowRows (cellProfile (η.compose C)).2 hTF (j * p)
        (j * p + (w₀ + 1))).card) (fun j hj j' hj' => (key j hj j' hj').2)
    exact ⟨a, ra, fun j hj => ⟨ha j hj, hra j hj⟩⟩
  obtain ⟨a, ra, h11⟩ := hcls 1 1 ⟨_, rfl⟩ rfl
  obtain ⟨b, rb, h00⟩ := hcls 0 0 ⟨_, rfl⟩ rfl
  refine ⟨a, b, ra, rb, ?_, ?_, h11, h00⟩
  · rw [hset, Finset.prod_union hdisj,
      Finset.prod_eq_pow_card (b := a) fun j hj => (h11 j hj).1,
      Finset.prod_eq_pow_card (b := b) fun j hj => (h00 j hj).1]
  · rw [hset, Finset.sum_union hdisj,
      Finset.sum_eq_card_nsmul (b := ra) fun j hj => (h11 j hj).2,
      Finset.sum_eq_card_nsmul (b := rb) fun j hj => (h00 j hj).2]
    simp [smul_eq_mul]

end SkewRestorationBash
