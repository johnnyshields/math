/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.PackedExit

/-!
# The parent numerator is not regular at the span-7 child

For the packed parent `packedH` the interior has the two components `packedH_A` and `packedH_B`.
At a selected coordinate of `packedH_B` (the prime of span `7`, the maximal noncell whole prime of
the packed source) the derivative of the parent's Schur function in its top generator is
`± s_A s_B`, divisible by the selected prime, so the parent profile is not a numerator regular at
that coordinate.  The cap and link numerators of the selected occurrence replace it.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewRibbonPeriod

theorem packedH_B_connected : CornerGluing.IsConnectedSkew packedH_B := by
  have hs : CornerGluing.IsSkew (CornerGluing.diagramInterior packedH) :=
    CornerGluing.IsSkew.interior packedH_connected.1
  have hC : packedH_B ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior packedH) := by
    have h := packedH_components
    have : packedH_B ∈ SkewGluing.edgeComponents (SkewRibbonPeriod.interior packedH) := by
      rw [h]; simp
    exact this
  exact CornerGluing.isConnectedSkew_component hs hC

theorem packedH_A_connected : CornerGluing.IsConnectedSkew packedH_A := by
  have hs : CornerGluing.IsSkew (CornerGluing.diagramInterior packedH) :=
    CornerGluing.IsSkew.interior packedH_connected.1
  have hC : packedH_A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior packedH) := by
    have h := packedH_components
    have : packedH_A ∈ SkewGluing.edgeComponents (SkewRibbonPeriod.interior packedH) := by
      rw [h]; simp
    exact this
  exact CornerGluing.isConnectedSkew_component hs hC

theorem cellSchur_congr {D E : CornerGluing.Diagram} (h : D = E) (hD : CornerGluing.IsSkew D)
    (hE : CornerGluing.IsSkew E) : CornerGluing.cellSchur D hD = CornerGluing.cellSchur E hE := by
  subst h; rfl

theorem packedH_interior_schur :
    CornerGluing.cellSchur (CornerGluing.diagramInterior packedH)
        (CornerGluing.IsSkew.interior packedH_connected.1) =
      CornerGluing.cellSchur packedH_A packedH_A_connected.1 *
        CornerGluing.cellSchur packedH_B packedH_B_connected.1 := by
  have e : CornerGluing.diagramInterior packedH = packedH_A ∪ packedH_B := packedH_interior
  have hu : CornerGluing.IsSkew (packedH_A ∪ packedH_B) := by
    rw [← e]; exact CornerGluing.IsSkew.interior packedH_connected.1
  rw [cellSchur_congr e _ hu]
  refine CornerGluing.cellSchur_union packedH_A_connected.1 packedH_B_connected.1 hu ?_ ?_
  · unfold packedH_A packedH_B; decide +kernel
  · unfold packedH_A packedH_B; decide +kernel

theorem packedH_cells_eq :
    (toCornerProfile packedHProfile).cells = CornerGluing.translate (8, 8) packedH := by
  have h : packedH = translate (-8, -8) packedHProfile.cells := packedH_translate
  change packedHProfile.cells = CornerGluing.translate (8, 8) packedH
  rw [h]
  change packedHProfile.cells = CornerGluing.translate (8, 8)
    (CornerGluing.translate (-8, -8) packedHProfile.cells)
  rw [CornerGluing.translate_translate]
  have : ((8 : ℤ), (8 : ℤ)) + (-8, -8) = 0 := by norm_num
  rw [this, CornerGluing.translate_zero]

/-- **The parent numerator is not regular at a coordinate of the span-7 child.**  The derivative of
the parent's Schur function in its top generator is `s_A s_B`, and the selected prime divides it
modulo the selected coordinate of `B`. -/
theorem packedH_parent_not_regular (c : SelectedCoordinate packedH_B packedH_B_connected) :
    c.residueMap (MvPolynomial.pderiv (toCornerProfile packedHProfile).topVar
      (toCornerProfile packedHProfile).schur) = 0 := by
  rw [c.residueMap_eq_zero_iff, (toCornerProfile packedHProfile).pderiv_schur_top,
    (toCornerProfile packedHProfile).minorDet_eq_interiorSchur]
  have e : CornerGluing.diagramInterior (toCornerProfile packedHProfile).cells =
      CornerGluing.translate (8, 8) (CornerGluing.diagramInterior packedH) := by
    rw [packedH_cells_eq, CornerGluing.interior_translate]
  have hs := CornerGluing.IsSkew.interior packedH_connected.1
  rw [cellSchur_congr e _ (CornerGluing.isSkew_translate _ hs),
    CornerGluing.cellSchur_translate _ hs, packedH_interior_schur]
  exact Dvd.dvd.mul_left (Dvd.intro_left _ rfl) _

end SkewRestorationBash
