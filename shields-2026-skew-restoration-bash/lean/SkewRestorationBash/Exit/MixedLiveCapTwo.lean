/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LiveCapAssembly
import SkewRestorationBash.Exit.MixedLiveCapAssembly
import SkewRestorationBash.Exit.LiveCapTwoWindows

/-!
# The cap gauges when both heads carry the pole, without the paired cap product

In the `two` branch of `LiveCapResidueBranch` the paired cap product is not used:
`live_gauges_of_original_pair` takes it only for the `one` branch.  `live_gauges_of_pair_two` is the
`two` branch alone, with the data of the constructor as hypotheses and no `hcap`;
`mixed_live_cap_assembly_two` is `mixed_live_cap_assembly` through it.

Sorry-free.
-/

open scoped BigOperators Matrix Polynomial

namespace SkewRestorationBash

open Polynomial

section Polarization

variable {L K : Type*} [Field L] [Field K] {w : ℕ}
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1))

private theorem mixed_normalized_output_constant (g : (PowerSeries L)ˣ) (r : PowerSeries L)
    (hg : PowerSeries.constantCoeff (g : PowerSeries L) = 1)
    (hr : PowerSeries.constantCoeff r = 1) :
    PowerSeries.constantCoeff ((↑g⁻¹ : PowerSeries L) * r) = 1 := by
  have hi : PowerSeries.constantCoeff (↑g⁻¹ : PowerSeries L) = 1 := by
    simpa only [map_mul, map_one, hg, mul_one] using
      congrArg (fun p : PowerSeries L => PowerSeries.constantCoeff p) (Units.inv_mul g)
  rw [map_mul, hi, hr, mul_one]

private theorem mixed_trunc_gauge_of_normalized_output (n : ℕ) (g : (PowerSeries L)ˣ)
    (r : PowerSeries L)
    (h : PowerSeries.trunc n ((↑g⁻¹ : PowerSeries L) * r) = PowerSeries.trunc n 1) :
    PowerSeries.trunc n (g : PowerSeries L) = PowerSeries.trunc n r := by
  have hh := congrArg (fun p : L[X] =>
    PowerSeries.trunc n ((g : PowerSeries L) * (p : PowerSeries L))) h
  simpa only [PowerSeries.trunc_mul_trunc, ← mul_assoc, Units.mul_inv, one_mul, mul_one] using
    hh.symm

variable [CharZero L]

/-- **Both cap gauges at the live pole when both heads carry it.** -/
theorem live_gauges_of_pair_two (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    (F : Mat K) (H : Bool → Mat K) (g : Bool → (PowerSeries L)ˣ)
    (r : Bool → PowerSeries L) (S : PowerSeries L)
    (hpair : F = H false + H true)
    (hg : ∀ σ, PowerSeries.constantCoeff (g σ : PowerSeries L) = 1)
    (hr : ∀ σ, PowerSeries.constantCoeff (r σ) = 1)
    (hS : PowerSeries.constantCoeff S = 1)
    (v₀ v₁ : PowerSeries L)
    (hF : HasClearedLiveMatrix e α F (-(coframeTensor w 1 S + coframeTensor w 1 S)))
    (h₀ : HasClearedLiveMatrix e α (H false)
      (-coframeTensor w ((↑(g false)⁻¹ : PowerSeries L) * r false) v₀))
    (h₁ : HasClearedLiveMatrix e α (H true)
      (-coframeTensor w ((↑(g true)⁻¹ : PowerSeries L) * r true) v₁))
    (hv₀ : PowerSeries.constantCoeff v₀ = 1) (hv₁ : PowerSeries.constantCoeff v₁ = 1)
    (hprod₀ : PowerSeries.trunc (w + 1) (((↑(g false)⁻¹ : PowerSeries L) * r false) * v₀) =
      PowerSeries.trunc (w + 1) S)
    (hprod₁ : PowerSeries.trunc (w + 1) (((↑(g true)⁻¹ : PowerSeries L) * r true) * v₁) =
      PowerSeries.trunc (w + 1) S) :
    ∀ σ, PowerSeries.trunc (w + 1) (g σ : PowerSeries L) =
      PowerSeries.trunc (w + 1) (r σ) := by
  have h := cleared_live_matrix_add e α h₀ h₁
  rw [← hpair] at h
  have ht := cleared_live_matrix_unique e he α h hF
  have ht' : coframeTensor w ((↑(g false)⁻¹ : PowerSeries L) * r false) v₀ +
      coframeTensor w ((↑(g true)⁻¹ : PowerSeries L) * r true) v₁ =
        2 • coframeTensor w 1 S := by
    rw [two_smul]
    exact neg_injective (by simpa only [neg_add] using ht)
  have hp₀ : PowerSeries.trunc (w + 1) (((↑(g false)⁻¹ : PowerSeries L) * r false) * v₀) =
      PowerSeries.trunc (w + 1) (1 * S) := by rw [one_mul]; exact hprod₀
  have hp₁ : PowerSeries.trunc (w + 1) (((↑(g true)⁻¹ : PowerSeries L) * r true) * v₁) =
      PowerSeries.trunc (w + 1) (1 * S) := by rw [one_mul]; exact hprod₁
  obtain ⟨hzero, hone⟩ := trunc_factors_of_normalized_coframe_pair_eq_two w
    (mixed_normalized_output_constant (g false) (r false) (hg false) (hr false))
    (mixed_normalized_output_constant (g true) (r true) (hg true) (hr true)) hv₀ hv₁
    (map_one _) hS two_ne_zero ht' hp₀ hp₁
  intro τ
  cases τ
  · exact mixed_trunc_gauge_of_normalized_output (w + 1) (g false) (r false) hzero.1
  · exact mixed_trunc_gauge_of_normalized_output (w + 1) (g true) (r true) hone.1


end Polarization

section ActualCapsTwo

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

/-- **The true caps of a live head, caps of ranks `r` and `r + 1`, both heads carrying the pole.** -/
theorem mixed_live_cap_assembly_two {r : ℕ} (hw : 0 < w)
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
    (F : Mat Kphys) (H : Bool → Mat Kphys) (hpair : F = H false + H true)
    (v₀ v₁ : PowerSeries Low)
    (hF : HasClearedLiveMatrix (markedCapRawEval w) α F
      (-(coframeTensor w 1 S + coframeTensor w 1 S)))
    (h₀ : HasClearedLiveMatrix (markedCapRawEval w) α (H false)
      (-coframeTensor w ((↑(liveCapGaugeResidue α (B false) (hz false))⁻¹ : PowerSeries Low) *
        R false) v₀))
    (h₁ : HasClearedLiveMatrix (markedCapRawEval w) α (H true)
      (-coframeTensor w ((↑(liveCapGaugeResidue α (B true) (hz true))⁻¹ : PowerSeries Low) *
        R true) v₁))
    (hv₀ : PowerSeries.constantCoeff v₀ = 1) (hv₁ : PowerSeries.constantCoeff v₁ = 1)
    (hprod₀ : PowerSeries.trunc (w + 1)
      (((↑(liveCapGaugeResidue α (B false) (hz false))⁻¹ : PowerSeries Low) * R false) * v₀) =
        PowerSeries.trunc (w + 1) S)
    (hprod₁ : PowerSeries.trunc (w + 1)
      (((↑(liveCapGaugeResidue α (B true) (hz true))⁻¹ : PowerSeries Low) * R true) * v₁) =
        PowerSeries.trunc (w + 1) S)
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
  have ht := live_gauges_of_pair_two (markedCapRawEval w) (marked_cap_raw_eval_injective hw)
    α F H g R S hpair hg hr hS v₀ v₁ hF h₀ h₁ hv₀ hv₁ hprod₀ hprod₁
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

end ActualCapsTwo

end SkewRestorationBash
