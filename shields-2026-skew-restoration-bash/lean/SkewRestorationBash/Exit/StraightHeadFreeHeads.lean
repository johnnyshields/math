/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadCellsBudget
import SkewRestorationBash.Exit.StraightHeadBandBits

/-!
# The free heads as windows at grid positions

The free-head boundaries `s = 2j` of the surviving boundaries are the heads at grid `j` with
neither the slot `j` nor the slot `j - 1` occupied, and the window there is `[jp, jp + w + 1)`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The grids `0 ≤ j ≤ M` carrying a free head: neither this slot nor the previous one is
occupied. -/
def freeHeadGrids (occ : ℕ → Prop) [DecidablePred occ] (M : ℕ) : Finset ℕ :=
  (Finset.range (M + 1)).filter fun j => ¬ occ j ∧ (j = 0 ∨ ¬ occ (j - 1))

open scoped Classical in
theorem slotWin_head (G : Diagram) {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (p w₀ j : ℕ) (hj : ¬ PlacedPositiveComponent (chartBeta G) (j * p) (j * p + (p + w₀))) :
    slotWin G P hT p w₀ (2 * j) = properWindowDet P hT (j * p) (j * p + (w₀ + 1)) := by
  unfold slotWin
  rw [slotNext_vacant _ j hj, headCutSeq_even, headCutSeq_odd]
  congr 1

open scoped Classical in
theorem prod_free_heads_eq_grids (G : Diagram) {r n : ℕ} (P : Profile r)
    (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w₀ M : ℕ) :
    ∏ s ∈ (Finset.range (2 * M + 1)).filter
        (fun s => ¬ slotSkipped (fun j => PlacedPositiveComponent (chartBeta G)
          (j * p) (j * p + (p + w₀))) s ∧ s % 2 = 0 ∧
          ¬ PlacedPositiveComponent (chartBeta G) ((s / 2) * p) ((s / 2) * p + (p + w₀))),
        slotWin G P hT p w₀ s =
      ∏ j ∈ freeHeadGrids (fun j => PlacedPositiveComponent (chartBeta G) (j * p)
          (j * p + (p + w₀))) M, properWindowDet P hT (j * p) (j * p + (w₀ + 1)) := by
  have hset : (Finset.range (2 * M + 1)).filter
        (fun s => ¬ slotSkipped (fun j => PlacedPositiveComponent (chartBeta G)
          (j * p) (j * p + (p + w₀))) s ∧ s % 2 = 0 ∧
          ¬ PlacedPositiveComponent (chartBeta G) ((s / 2) * p) ((s / 2) * p + (p + w₀))) =
      (freeHeadGrids (fun j => PlacedPositiveComponent (chartBeta G) (j * p)
          (j * p + (p + w₀))) M).image (fun j => 2 * j) := by
    ext s
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hs, hn, he, ho⟩
      have hs' := Finset.mem_range.mp hs
      refine ⟨s / 2, ?_, by omega⟩
      rw [freeHeadGrids, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ho, ?_⟩
      rcases Nat.eq_zero_or_pos (s / 2) with h0 | hpos
      · exact Or.inl h0
      · right
        intro hocc
        apply hn
        exact ⟨s / 2 - 1, hocc, Or.inr (by omega)⟩
    · rintro ⟨j, hjm, rfl⟩
      rw [freeHeadGrids, Finset.mem_filter, Finset.mem_range] at hjm
      obtain ⟨hj, ho, hj0⟩ := hjm
      refine ⟨Finset.mem_range.mpr (by omega), ?_, by omega, by simpa using ho⟩
      rintro ⟨j', hj', h | h⟩
      · omega
      · have hj1 : j = j' + 1 := by omega
        rcases hj0 with h0 | h0
        · omega
        · apply h0
          rw [hj1]; simpa using hj'
  rw [hset, Finset.prod_image (fun a _ b _ h => by omega)]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjo := (Finset.mem_filter.mp hj).2.1
  exact slotWin_head G P hT p w₀ j hjo

open scoped Classical in
/-- As `cells_free_head_grids_prod_eq`, given the product of the mate's vacant central windows. -/
theorem cells_free_head_grids_prod_eq_of_vac {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 ≤ η.period.toNat)
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hvH : ∏ j ∈ (Finset.range (span C)).filter (fun j => ¬ PlacedPositiveComponent (chartBeta H)
        (j * η.period.toNat) (j * η.period.toNat + (η.period.toNat + η.width))),
      properWindowDet (cellProfile H).2 hTH (headCutSeq η.period.toNat η.width (2 * j + 1))
        (headCutSeq η.period.toNat η.width (2 * j + 2)) =
      (completeIntoCohField (middleWeakCap (profileProperCap (cellProfile η.E).2)
        η.period.toNat η.width).detA) ^ ((Finset.range (span C)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)))).card) :
    ∏ j ∈ freeHeadGrids (fun j => PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
        (j * η.period.toNat + (η.period.toNat + η.width))) (span C),
      properWindowDet (cellProfile H).2 hTH (j * η.period.toNat)
        (j * η.period.toNat + (η.width + 1)) =
    ∏ j ∈ freeHeadGrids (fun j => PlacedPositiveComponent (chartBeta (η.compose C))
        (j * η.period.toNat) (j * η.period.toNat + (η.period.toNat + η.width))) (span C),
      properWindowDet (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
        (j * η.period.toNat + (η.width + 1)) := by
  have h := cells_free_heads_prod_eq_of_vac hη hq hC hC₂ hd hne hH hwhole hM hspan hp hN hw hTH hTF hvH
  rwa [prod_free_heads_eq_grids, prod_free_heads_eq_grids] at h

open scoped Classical in
/-- The free-head windows of the pure-cell mate and of its source, as windows at grid positions,
have the same product. -/
theorem cells_free_head_grids_prod_eq {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 ≤ η.period.toNat)
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    ∏ j ∈ freeHeadGrids (fun j => PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
        (j * η.period.toNat + (η.period.toNat + η.width))) (span C),
      properWindowDet (cellProfile H).2 hTH (j * η.period.toNat)
        (j * η.period.toNat + (η.width + 1)) =
    ∏ j ∈ freeHeadGrids (fun j => PlacedPositiveComponent (chartBeta (η.compose C))
        (j * η.period.toNat) (j * η.period.toNat + (η.period.toNat + η.width))) (span C),
      properWindowDet (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
        (j * η.period.toNat + (η.width + 1)) := by
  have h := cells_free_heads_prod_eq hη hq hC hC₂ hd hne hH hwhole hM hspan hp hN hw hTH hTF
  rwa [prod_free_heads_eq_grids, prod_free_heads_eq_grids] at h

end SkewRestorationBash
