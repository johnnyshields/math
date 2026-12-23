/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveCapTwoWindows
import SkewRestorationBash.Exit.ZeroCapFlags

/-!
# Cap flags of the two heads at the root of a spanning zero head

Two occupied heads of the mate at the root of the spanning zero head, with the source residue
\(-2\,\mathrm{tensor}(1,S)\), give the gauge equalities of the two caps.  The cap creation
columns at the root are then the coframes of the heads, and with the exact paired trace
\(2(r + 1)\) each cap has the full row list of its head, all its proper columns, and exactly one
further column (`zero_cap_flags_of_pole_coframes`).

Sorry-free.
-/

open scoped BigOperators Matrix Polynomial

namespace SkewRestorationBash

open Polynomial
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (span rowSet colSet)
open SkewAreaInduction (PhysicalCoframeField physicalCoframe physicalCoframe_coeff_zero)

local notation "Kphys" => PhysicalCoframeField
variable {w : ℕ}
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1))
local notation "Low" => markedCapLowerField w
local notation "incl" => algebraMap Low Kphys

/-- **Two occupied heads at the root of the spanning zero head.**  The two-live argument with
the trace \(2(r + 1)\): the caps carry the full row list, the proper columns, and one extra
column. -/
theorem zero_cap_flags_of_two_live {r : ℕ} (hw : 0 < w)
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
    (htrace : -Matrix.trace ((liveCapNormalized ((B false).map incl) (hz false) +
      liveCapNormalized ((B true).map incl) (hz true)) * rawBeforePole w) =
      (((r + 1) + (r + 1) : ℕ) : Kphys))
    (V : Bool → Mat Low)
    (hF : HasClearedLiveMatrix (markedCapRawEval w) α F
      (-(coframeTensor w 1 S + coframeTensor w 1 S)))
    (hH : ∀ σ, HasClearedLiveMatrix (markedCapRawEval w) α (H σ) (V σ))
    (hform : ∀ σ, V σ = 0 ∨ ∃ q : PowerSeries Low, PowerSeries.constantCoeff q = 1 ∧
      V σ = -coframeTensor w ((↑(liveCapGaugeResidue α (B σ) (hz σ))⁻¹ : PowerSeries Low) * R σ) q)
    (hu : ∀ σ, PowerSeries.constantCoeff
      ((↑(liveCapGaugeResidue α (B σ) (hz σ))⁻¹ : PowerSeries Low) * R σ) = 1)
    (hprod : ∀ σ (q : PowerSeries Low),
      V σ = -coframeTensor w ((↑(liveCapGaugeResidue α (B σ) (hz σ))⁻¹ : PowerSeries Low) * R σ) q →
      PowerSeries.trunc (w + 1)
        (((↑(liveCapGaugeResidue α (B σ) (hz σ))⁻¹ : PowerSeries Low) * R σ) * q) =
        PowerSeries.trunc (w + 1) S) :
    ∀ σ, (rows σ).map Fin.valEmbedding = insert w (rowSet (D σ)) ∧
      colSet (D σ) ⊆ (cols σ).map Fin.valEmbedding ∧ (cols σ).card = r + 1 ∧
      ∃ u ∈ (cols σ).map Fin.valEmbedding, u ∉ colSet (D σ) ∧
        colSet (D σ) = ((cols σ).map Fin.valEmbedding).erase u := by
  classical
  have hF' : HasClearedLiveMatrix (markedCapRawEval w) α F
      ((-((2 : ℕ) : Low)) • coframeTensor w 1 S) := by
    have : ((-((2 : ℕ) : Low)) • coframeTensor w 1 S) =
        -(coframeTensor w 1 S + coframeTensor w 1 S) := by
      rw [neg_smul, Nat.cast_ofNat, two_smul]
    rw [this]; exact hF
  have hcount := matching_head_count (markedCapRawEval w) (marked_cap_raw_eval_injective hw) α 2
    F H V S hS hF' hH (hpair.trans ((add_comm _ _).trans (Fintype.sum_bool H).symm))
    (fun σ => (hform σ).imp id fun ⟨q, hq, h⟩ => ⟨_, q, hu σ, hq, h⟩)
  have hall : ∀ σ, V σ ≠ 0 := by
    intro σ
    have hc2 : (Finset.univ.filter fun i => V i ≠ 0).card = 2 := by convert hcount
    have h2 : (Finset.univ.filter fun i => V i ≠ 0) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hc2]; simp
    have : σ ∈ Finset.univ.filter fun i => V i ≠ 0 := by rw [h2]; exact Finset.mem_univ _
    simpa using this
  obtain ⟨q₀, hq₀, hV₀⟩ := (hform false).resolve_left (hall false)
  obtain ⟨q₁, hq₁, hV₁⟩ := (hform true).resolve_left (hall true)
  have hg σ : PowerSeries.constantCoeff
      (liveCapGaugeResidue α (B σ) (hz σ) : PowerSeries Low) = 1 :=
    liveCapGaugeResidue_const' α (B σ) (hz σ)
  have hr σ : PowerSeries.constantCoeff (R σ) = 1 := by
    apply (incl : Low →+* Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using hcoframe σ 0
  have ht := live_gauges_of_original_pair (markedCapRawEval w) (marked_cap_raw_eval_injective hw)
    α F H (fun σ => liveCapGaugeResidue α (B σ) (hz σ)) R S hpair hg hr hS hcap
    (.two q₀ q₁ hF (by simpa [hV₀] using hH false) (by simpa [hV₁] using hH true) hq₀ hq₁
      (hprod false q₀ hV₀) (hprod true q₁ hV₁))
  apply zero_cap_flags_of_pole_coframes D hD hwidth (α : Kphys) rows cols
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

end SkewRestorationBash
