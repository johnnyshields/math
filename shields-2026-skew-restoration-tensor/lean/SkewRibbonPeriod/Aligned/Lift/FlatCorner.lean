-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/FlatCorner.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/FlatCorner.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/FlatCorner.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.FineFactor
import SkewRibbonPeriod.Aligned.Conormal.AlignedFactor
import SkewRibbonPeriod.Aligned.Conormal.FlatMod

/-!
# A fine composition is spectator-flat

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "These two
identities express `s_F` and its complete proper product as polynomials in the `y_j` over the low
fraction field, independent of the high spectators."

For a legal fine mark `η` of period `q` and a connected outer `Z`, the row map sends `s_Z` into the
flat algebra of the mark's pivot system and equals the low normalizer times `s_{Z ∘_η U}`.  The
normalizer lies below `q`, so every high nonpivot compensator kills `s_{Z ∘_η U}`
(`Dlt_cellSchur_compose`).  The same holds for every member of the full fiber
`𝓕(η, s_Z)` (`Dlt_of_mem_fiberClass`), so the occurrences produced by `fine_factor` are
spectator-flat.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response

namespace Response.PivotSystem

theorem flatAlg_mono (P : Response.PivotSystem) {J J' : ℕ} (h : J ≤ J') : P.flatAlg J ≤ P.flatAlg J' := by
  unfold flatAlg
  refine Algebra.adjoin_mono ?_
  rintro f (hf | ⟨j, hj1, hjJ, hf⟩)
  · exact Or.inl hf
  · exact Or.inr ⟨j, hj1, by omega, hf⟩

/-- A flat polynomial times a nonzero low polynomial has a flat quotient. -/
theorem Dlt_eq_zero_of_low_mul {P : Response.PivotSystem} {s : ℕ+} (hsq : P.q ≤ (s : ℕ)) {J : ℕ}
    {N g : Lambda} (hN : N ≠ 0) (hNlow : ∀ k ∈ N.vars, (k : ℕ) < P.q)
    (h : P.Dlt s J (N * g) = 0) : P.Dlt s J g = 0 := by
  rw [P.Dlt_mul, Dlt_low hsq J hNlow, zero_mul, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left (Response.PivotSystem.iota_ne_zero hN)

end Response.PivotSystem

/-- **A fine composition is spectator-flat.**  For a legal mark `η` and a connected outer `Z`, every
compensator at a high nonpivot spectator kills `s_{Z ∘_η U}`. -/
theorem Dlt_cellSchur_compose {η : MarkedInner} (hη : η.IsLegal) {Z : Diagram}
    (hZ : IsConnectedSkew Z) {s : ℕ+} (hsq : η.period.toNat ≤ (s : ℕ))
    (hs : ∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark hη).x i) {J : ℕ} (hJ : span Z + 1 ≤ J) :
    (pivotSystemOfMark hη).Dlt s J (cellSchur (η.compose Z)) = 0 := by
  have hF := (pivotSystemOfMark hη).flatAlg_mono hJ
    (compositionMap_mem_flatAlg hη (cellSchur_mem_smallGens hZ.1))
  have h0 := PivotSystem.Dlt_flat (P := pivotSystemOfMark hη) hsq hs J hF
  rw [compositionMap_cellSchur hη hZ] at h0
  refine PivotSystem.Dlt_eq_zero_of_low_mul (P := pivotSystemOfMark hη) hsq
    (fullNormalizer_ne_zero hη Z) (fun k hk => ?_) h0
  exact (mem_supported.mp (fullNormalizer_mem_supported hη Z)) (Finset.mem_coe.mpr hk)

/-- **Every member of the full fiber is spectator-flat.** -/
theorem Dlt_of_mem_fiberClass {η : MarkedInner} (hη : η.IsLegal) {Z G : Diagram}
    (hZ : IsConnectedSkew Z) (hG : G ∈ fiberClass cellSchur η (cellSchur Z)) {s : ℕ+}
    (hsq : η.period.toNat ≤ (s : ℕ)) (hs : ∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark hη).x i) {J : ℕ}
    (hJ : span Z + 1 ≤ J) : (pivotSystemOfMark hη).Dlt s J (cellSchur G) = 0 := by
  obtain ⟨F', ⟨A, hA, hA2, hAs, hF'⟩, t, rfl⟩ := hG
  have hspan : span A = span Z := span_eq_of_cellSchur_eq hA hZ hAs
  rcases hF' with rfl | rfl
  · rw [cellSchur_translate]
    exact Dlt_cellSchur_compose hη hA hsq hs (by omega)
  · rw [cellSchur_translate]
    have hr := isConnectedSkew_rotate hA
    have hne : (SkewGluing.rotate A).Nonempty := (Finset.card_pos.mp (by omega)).image _
    have hc : η.rotate.compose A = SkewGluing.rotate (η.compose (SkewGluing.rotate A)) := by
      rw [← SkewGluing.MarkedInner.rotate_compose hne]
      rw [rotate_rotate]
    rw [hc, cellSchur_rotate]
    exact Dlt_cellSchur_compose hη hr hsq hs (by rw [span_rotate]; omega)

/-- **The whole parent is spectator-flat.**  The function of a diagram with a proper legal chart
`χ'` is killed by every high nonpivot compensator of the chart's pivot system, once the cutoff
exceeds the span of the outer. -/
theorem Dlt_of_isChartOf {χ' : Chart} (hχ' : χ'.IsProperLegal) {H : Diagram}
    (hH : χ'.IsChartOf H) {s : ℕ+} (hsq : χ'.ω.period.toNat ≤ (s : ℕ))
    (hs : ∀ i, 1 ≤ i → s ≠ (pivotSystemOfMark hχ'.2.2.2).x i) {J : ℕ}
    (hJ : span χ'.D + 1 ≤ J) : (pivotSystemOfMark hχ'.2.2.2).Dlt s J (cellSchur H) = 0 := by
  obtain ⟨t, rfl⟩ := hH
  rw [cellSchur_translate]
  exact Dlt_cellSchur_compose hχ'.2.2.2 hχ'.1 hsq hs hJ

end SkewRibbonPeriod
