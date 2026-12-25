/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/PlacedAssembly.lean (cited tensor)
import SkewRestorationTensor.CanonicalRiseReadout
import SkewRestorationTensor.PlacedEuler
import SkewRestorationTensor.PlacedPaired
import SkewRestorationTensor.RibbonRestoration

/-!
# The actual placed readouts from the rotated solves

Each rise gets its own constructed rotated square. The same choices supply the increment,
paired equation, weak sectors, and weighted Euler identity in `lem:rise`. The resulting
period upgrade closes the domino comparison.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Domino SkewRestorationClock.Operators
  SkewRestorationClock.Words PowerSeries PeriodPromotion CanonicalUnionMasks
  PlacedLogReadout RiseJoin

/-- The actual rotated squares supply the canonical placed readouts for every admissible
period, including the doubled and Euler readouts. -/
theorem canonicalPlacedReadouts : CanonicalPlacedReadouts := by
  classical
  intro B χ k g c S hB hχ hch hp hD hL hproper hcp hc least
  let p := k + 1
  let X := unionX hc S
  let Y := unionY hc S
  let A := PlacedSupport.projection (by omega : 0 < p) S
  have hgc : g ∣ c := Int.natCast_dvd_natCast.mp least.period.1
  have hcle := Nat.le_of_dvd (by omega : 0 < p) hcp
  have period : PrivatePeriodThrough p g c ((c : ℤ) - 1) A := by
    intro v hv y hy
    have he := least.period.2 v hv y
    have hy' : ¬ (g : ℤ) ∣ y + c := fun d => hy (by
      simpa using Int.dvd_sub d least.period.1)
    change FirstMotion.maskedRow (matrixEntry p A) g v (y + c) = _ at he
    simpa only [FirstMotion.maskedRow, ite_eq_right hy, ite_eq_right hy', matrixEntry,
      sub_sub_cancel] using he
  obtain ⟨walk, _, hzero⟩ := chart_canonical_union_walk hB hχ hch hp hD S hL hproper hc hcp
  have zeroRise : (0 : ℤ) ∈ unionRises X Y := by
    rw [unionRises, permanentRises, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨le_rfl, by omega⟩, hzero⟩
  let solve (r : ℕ) (hr : (r : ℤ) ∈ unionRises X Y) : RotatedSquare hc X Y r :=
    Classical.choice (rotated_square_of_rise walk hr)
  let placed (r : ℕ) (hr : (r : ℤ) ∈ unionRises X Y) :
      PlacedRise (matrixEntry p A) jtSeries (PlacedSupport.signal S) g c p (c + p) r :=
    let T := solve r hr
    ⟨T.signal, T.entries, T.increment S hgc period,
      PlacedPaired.placedProjection S T hcle hgc period, T.euler S⟩
  refine ⟨UnionReadouts.ofJt hc zeroRise placed ?_⟩
  intro b doubled multiples h₀ h₁
  exact ⟨doubledActualCutSectors walk doubled multiples (solve 0 h₀) (solve (b + 1) h₁)⟩

/-- The one-step common divisor is produced for the two actual canonical domino charts. -/
theorem domino_comparison : DominoComparisonStep :=
  domino_comparison_of_rise canonicalPlacedReadouts.riseUpgrade

/-- The common-divisor alternative for normalized connected diagrams (`thm:divisor`). -/
theorem normal_common_divisor_alternative
    {B H E K : NormalDiagram} {p : ℕ} (hB : NormalChart B p E) (hH : NormalChart H p K)
    (hs : cellSchur B.val = cellSchur H.val) :
    cellSchur E.val = cellSchur K.val ∧
      (K ≠ E → K ≠ normalTurn E →
        ∃ g T, g ∣ p ∧ 1 < g ∧ g < p ∧ DivisorFree NormalChart T g ∧
          ∀ X ∈ [B, H, E, K], NormalChart X g T ∨ NormalChart X g (normalTurn T)) :=
  normal_common_divisor_alternative_of_domino domino_comparison hB hH hs

/-- For the marked fiber only the variation bound for the specified Schur mates remains
as a geometric input (`cor:fiber`). -/
theorem fiber_class_eq_of_divisor_free_and_variation {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p)
    (free : ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g)
    (variation : ∀ H, connectedClass (cellSchur χ.parent) H → (diagramVariesSet H p).card ≤ 2) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) :=
  fiber_class_eq_of_divisor_free_and_rise hχ hp free variation canonicalPlacedReadouts.riseUpgrade

/-- At zero overlap the whole Schur class of a ribbon composition is the prescribed fiber
whenever its inner has no proper dividing pitch. The pitch need not be prime. -/
theorem empty_overlap_ribbon_class_eq {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (free : ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) :=
  empty_overlap_ribbon_class_eq_of_domino hχ hp hw ribbon free domino_comparison

open scoped Classical in
/-- The two-slot bound on every specified mate gives the class size, not just the
individual marked-fiber count. -/
theorem normalized_class_ncard_of_divisor_free_and_variation {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p)
    (free : ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g)
    (variation : ∀ H, connectedClass (cellSchur χ.parent) H → (diagramVariesSet H p).card ≤ 2) :
    (normalizedSchurClass χ.parent).ncard =
      if (∃ t, rotate χ.ω.E = translate t χ.ω.E)
      then (normalizedSchurClass χ.D).ncard else 2 * (normalizedSchurClass χ.D).ncard := by
  classical
  exact normalized_class_ncard_of_fiber_eq hχ
    (fiber_class_eq_of_divisor_free_and_variation hχ hp free variation)

end SkewRestorationTensor
