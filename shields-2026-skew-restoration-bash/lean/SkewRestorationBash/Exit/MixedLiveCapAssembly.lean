/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LiveCapAssembly
import SkewRestorationBash.LiveCapFlags
import SkewRestorationBash.Exit.LiveCapTwoWindows

/-!
# The true caps of a live head from the paired pole comparison, caps of ranks `r` and `r + 1`

`mixed_live_cap_assembly` is `live_cap_assembly` with the flag count of two caps of the same rank
replaced by the count of caps of ranks `r` and `r + 1` (`mixed_live_cap_flags_of_pole_coframes`): the
original paired head comparison and the paired product fix both cap gauges at the pole
(`live_gauges_of_original_pair`), and the cap flags follow from the two inclusions and the paired
trace `2r + 1`.

Sorry-free.
-/

open scoped BigOperators Matrix Polynomial

namespace SkewRestorationBash

open Polynomial

section ActualCaps

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (span rowSet colSet)
open SkewAreaInduction (PhysicalCoframeField physicalCoframe physicalCoframeLetters
  physicalCoframeLetters_zero physicalEmbed physicalEmbed_letter physicalCoframe_map
  physicalCoframe_coeff_zero)

local notation "Kphys" => PhysicalCoframeField
variable {w : ℕ}
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1))
local notation "Low" => markedCapLowerField w
local notation "incl" => algebraMap Low Kphys

/-- **The true caps of a live head, caps of ranks `r` and `r + 1`.** -/
theorem mixed_live_cap_assembly {r : ℕ} (hw : 0 < w)
    (D : Bool → BetaDiagram (r + 1)) (hD : ∀ σ, (D σ).Connected) (hwidth : ∀ σ, span (D σ) = w)
    (α : Low) (rows cols : Bool → Finset (Fin (w + 1)))
    (B : ∀ σ, Matrix (↥(cols σ)) (↥(rows σ)) Low) (hz : ∀ σ, 0 ∉ cols σ)
    (hAB : ∀ σ, (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag (rows σ)) (capFlag (cols σ)) * B σ = 1)
    (hBA : ∀ σ, B σ * (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag (rows σ)) (capFlag (cols σ)) = 1)
    (R : Bool → PowerSeries Low) (S : PowerSeries Low)
    (hS : PowerSeries.constantCoeff S = 1)
    (hcoframe : ∀ σ (i : Fin (w + 1)), incl (PowerSeries.coeff i.val (R σ)) =
      (physicalCoframe (D σ)).coeff i.val)
    (hcap : PowerSeries.trunc (w + 1)
        ((liveCapGaugeResidue α (B false) (hz false) : PowerSeries Low) *
          (liveCapGaugeResidue α (B true) (hz true) : PowerSeries Low)) =
        PowerSeries.trunc (w + 1) (R false * R true))
    (F : Mat Kphys) (H : Bool → Mat Kphys) (hpair : F = H false + H true)
    (hres : LiveCapResidueBranch (markedCapRawEval w) α F H
      (fun σ => liveCapGaugeResidue α (B σ) (hz σ)) R S)
    (htrace : -Matrix.trace ((liveCapNormalized ((B false).map incl) (hz false) +
      liveCapNormalized ((B true).map incl) (hz true)) * rawBeforePole w) = ((r + (r + 1) : ℕ) : Kphys)) :
    ∃ τ : Bool,
      ((cols τ).map Fin.valEmbedding = colSet (D τ) ∧
        ∃ s ∈ insert w (rowSet (D τ)), s ∉ (rows τ).map Fin.valEmbedding ∧
          (rows τ).map Fin.valEmbedding = (insert w (rowSet (D τ))).erase s) ∧
      (∃ u, u ∉ colSet (D (!τ)) ∧
        (cols (!τ)).map Fin.valEmbedding = insert u (colSet (D (!τ))) ∧
        (rows (!τ)).map Fin.valEmbedding = insert w (rowSet (D (!τ)))) := by
  let g := fun σ => liveCapGaugeResidue α (B σ) (hz σ)
  have hg σ : PowerSeries.constantCoeff (g σ : PowerSeries Low) = 1 := by
    change PowerSeries.constantCoeff (PowerSeries.map (evalRingHom α)
      (liveCapPolynomialGauge (livePhysicalLowerLetters w) (B σ) (hz σ) :
        PowerSeries Low[X])) = 1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change (evalRingHom α) (PowerSeries.constantCoeff
      (liveCapPolynomialSeries (livePhysicalLowerLetters w) (B σ))) = 1
    rw [live_cap_polynomial_constant' _ (B σ) (hz σ), map_one]
  have hr σ : PowerSeries.constantCoeff (R σ) = 1 := by
    apply (incl : Low →+* Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using hcoframe σ 0
  have ht := live_gauges_of_original_pair (markedCapRawEval w) (marked_cap_raw_eval_injective hw)
    α F H g R S hpair hg hr hS hcap hres
  apply mixed_live_cap_flags_of_pole_coframes D hD hwidth (α : Kphys) rows cols
    (fun σ => (B σ).map incl) hz ?_ ?_ ?_ htrace
  · intro σ
    rw [live_cap_lower_raw_map (hz σ), ← Matrix.map_mul, hAB σ]
    exact Matrix.map_one incl (map_zero incl) (map_one incl)
  · intro σ
    rw [live_cap_lower_raw_map (hz σ), ← Matrix.map_mul, hBA σ]
    exact Matrix.map_one incl (map_zero incl) (map_one incl)
  · intro σ
    funext i
    have h := congrArg (fun p : Low[X] => p.coeff i.val) (ht σ)
    simp only [PowerSeries.coeff_trunc, ite_eq_left i.isLt] at h
    rw [← live_cap_residue_coeff α (B σ) (hz σ) i]
    exact (congrArg incl h).trans (hcoframe σ i)

end ActualCaps

end SkewRestorationBash
