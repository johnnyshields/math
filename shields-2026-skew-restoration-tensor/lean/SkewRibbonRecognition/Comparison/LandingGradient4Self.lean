-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingGradient4Self.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingGradient4Self.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingGradient4Self.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingGradient4Map
import SkewRibbonRecognition.Comparison.LandingGradient3Current

/-!
# The baseline identity of a self-reflecting landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, equation
`ph:ordinary-baseline` ("after summing the two coarse orientations").

Under `SelfData` (the flag data of `J` and `J*` agree and `s + t = v`) the half-turn landing
satisfies the baseline hypotheses with the same data (`baselineHyp_rotate`), the returned
coordinates and row record are transported (`rotTransport_of_selfData`), and the two coarse
orientations sum to `∑_n T_n J_{M-n+1+τ} = 0` (`landing_baseline_J_of_selfData`).  The only input
not proved here is `SelfData` itself, which is the self-reflection of the finer.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing SkewRibbonRecognition.Endpoints

variable {L : LandingData} {s t : ℕ}

theorem landingPhi_baseAlphabet (S : SelfData L s t) (m : ℤ) :
    landingPhi (availableRows_rotate' S.betaX_eq) (availableCols_rotate' S.betaY_eq)
        (landingBaseAlphabet L.rotate s t m) = landingBaseAlphabet L s t m := by
  have := chartAlphabet_map
    (landingPhi (availableRows_rotate' S.betaX_eq) (availableCols_rotate' S.betaY_eq))
    (landingBaseP L.rotate s) (landingBaseG L.rotate s t) m
  rw [map_landingBaseP S.betaX_eq S.betaY_eq, map_landingBaseG S.betaX_eq S.betaY_eq] at this
  exact this

/-- **The transport of the half-turn landing.** -/
noncomputable def rotTransport_of_selfData (S : SelfData L s t) (r : ℕ) {k' : ℕ}
    (B₀ C₀ : Fin k' → ℕ) (β : ℕ) : RotTransport L s t r B₀ C₀ β where
  φ := landingPhi (availableRows_rotate' S.betaX_eq) (availableCols_rotate' S.betaY_eq)
  rho := landingPhi_rho _ _ s
  ret := fun ℓ _ => landingPhi_R _ _ ℓ
  record := fun n => by
    have hA : landingBaseAlphabet L s t = fun m =>
        landingPhi (availableRows_rotate' S.betaX_eq) (availableCols_rotate' S.betaY_eq)
          (landingBaseAlphabet L.rotate s t m) :=
      funext fun m => (landingPhi_baseAlphabet S m).symm
    rw [hA, rowRecordAt_mapField, PowerSeries.coeff_map]

/-- The baseline hypotheses at the half-turn landing, from those at the landing and `SelfData`. -/
noncomputable def baselineHyp_rotate {r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ}
    (H : BaselineHyp L s t r v B₀ C₀ Q β τ) (S : SelfData L s t) :
    BaselineHyp L.rotate s t r v B₀ C₀ Q β τ where
  o := ⟨H.o.ω.rotate, MarkedInner.isLegal_rotate H.o.legal, by
      rw [LandingData.rotate_E, ← H.o.inner]; rfl, by
      rw [MarkedInner.width_rotate]; exact H.o.width_eq⟩
  hcurE := (currentEq_rotate L).mpr H.hcurE
  hc := by
    change L.μ.case.rotate = .a
    rw [H.hc]; rfl
  hph := hasPhases_rotate L.legal H.hph S.phase_sum
  hr := H.hr
  hv := by rw [rotate_width]; exact H.hv
  hBinj := H.hBinj
  hCinj := H.hCinj
  hρ := fun y => by rw [nativeRows_rotate S.betaX_eq]; exact H.hρ y
  hκ := fun y => by rw [nativeCols_rotate S.betaY_eq]; exact H.hκ y
  hBset := fun x => by
    have hrn : r = L.μ.period.toNat := by have := H.hr; omega
    have h' : FoldSupplied.mixRowSet L.rotate.μ.E L.μ.period.toNat =
        FoldSupplied.mixRowSet L.μ.E L.μ.period.toNat := mixRowSet_rotate S.betaX_eq
    rw [hrn, h', ← hrn]
    exact H.hBset x
  hCset := fun y => by
    have hrn : r = L.μ.period.toNat := by have := H.hr; omega
    have h' : FoldSupplied.nativeColSet L.rotate.μ.E L.μ.period.toNat =
        FoldSupplied.nativeColSet L.μ.E L.μ.period.toNat := nativeColSet_rotate S.betaY_eq
    rw [hrn, h', ← hrn]
    exact H.hCset y
  hlo := H.hlo
  hδ := by rw [rotate_δ]; exact H.hδ
  hQ := by rw [rotate_Q]; exact H.hQ
  hβ := H.hβ
  hQβ := by rw [rotate_M]; exact H.hQβ
  hsβ := H.hsβ

/-- The data under which the two orientations sum, from the baseline hypotheses at the landing and
`SelfData`. -/
noncomputable def rotSameData_of_selfData {r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ}
    (H : BaselineHyp L s t r v B₀ C₀ Q β τ) (S : SelfData L s t) :
    RotSameData L s t r v B₀ C₀ Q β τ where
  H := H
  Hrot := baselineHyp_rotate H S
  tr := rotTransport_of_selfData S r B₀ C₀ β

/-- **`ph:ordinary-baseline` for a self-reflecting landing.**  Under `SelfData`, the two coarse
orientations of the whole comparison sum to `∑_n T_n J_{M-n+1+τ} = 0`. -/
theorem landing_baseline_J_of_selfData {r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ}
    (H : BaselineHyp L s t r v B₀ C₀ Q β τ) (S : SelfData L s t) (hτ : τ ≤ 1) :
    BaselineJ (landingArray L s) (landingR L) (landingRecord L s t r B₀ C₀ β) L.M τ :=
  landing_baseline_J_of_rotSame L (rotSameData_of_selfData H S) hτ

end SkewRibbonRecognition.Comparison
