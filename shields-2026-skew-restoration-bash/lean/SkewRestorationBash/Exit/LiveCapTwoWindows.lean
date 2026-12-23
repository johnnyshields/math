/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.WindowShape
import SkewRestorationBash.Exit.LiveCapOneHead

/-!
# `lem:ordinary-live-cap` with two live heads (`lem:ordinary-live-cap`)

Each live head has a window board `U_σ` with coframe series `Rs_σ` and input series `q_σ`.  The
paired product of each realization is the source product `S`, so each realization has the Schur
function of the source mark `Wd` (`window_shape_and_whole`) and the ranks of the two boards agree
(`window_rank_eq`); `live_cap_flags_of_two_live` then gives the cap flags in both readings.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewAreaInduction SkewGluing
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet)

local notation "Kphys" => PhysicalCoframeField

-- TODO-COPIED from `LiveCapAssembly.lean` (private there): the constant coefficient of the true cap
-- polynomial series is one.
theorem live_cap_polynomial_constant' {w : ℕ} (a : ℕ → markedCapLowerField w)
    {rows cols : Finset (Fin (w + 1))}
    (B : Matrix (↥cols) (↥rows) (markedCapLowerField w)) (hz : 0 ∉ cols) :
    PowerSeries.constantCoeff (liveCapPolynomialSeries a B) = 1 := by
  let P := embeddedNegativeInverse (capFlag rows) (capFlag cols)
    (B.map (C : markedCapLowerField w →+* (markedCapLowerField w)[X]))
  let H := affineHeadRaw w a
  have he (j : ↥cols) :
      ((1 : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w)[X]).submatrix
        (capFlag cols) id).transpose 0 j = 0 := by
    apply Matrix.one_apply_ne
    intro hj
    change (j : Fin (w + 1)) = 0 at hj
    exact hz (hj ▸ j.property)
  have hp (j : Fin (w + 1)) : P 0 j = 0 := by
    change (-(((1 : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w)[X]).submatrix
      (capFlag cols) id).transpose * B.map C *
      (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w)[X]).submatrix
        (capFlag rows) id)) 0 j = 0
    simp only [Matrix.neg_apply, Matrix.mul_apply, he, zero_mul, Finset.sum_const_zero, neg_zero]
  change PowerSeries.constantCoeff (windowSeries (creationColumn P H (Pi.single 0 1))) = 1
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change PowerSeries.coeff (0 : Fin (w + 1)).val
    (windowSeries (creationColumn P H (Pi.single 0 1))) = 1
  rw [show ∀ (v : Fin (w + 1) → (markedCapLowerField w)[X]) (i : Fin (w + 1)),
    PowerSeries.coeff i.val (windowSeries v) = v i from fun v i =>
      congrFun (coframe_column_window_series v) i]
  simp only [creationColumn, Pi.add_apply, Pi.single_eq_same, Matrix.mulVec, dotProduct, hp,
    zero_mul, Finset.sum_const_zero, add_zero]

theorem liveCapGaugeResidue_const' {w : ℕ} (α : markedCapLowerField w)
    {rows cols : Finset (Fin (w + 1))}
    (B : Matrix (↥cols) (↥rows) (markedCapLowerField w)) (hz : 0 ∉ cols) :
    PowerSeries.constantCoeff (liveCapGaugeResidue α B hz : PowerSeries (markedCapLowerField w)) =
      1 := by
  change PowerSeries.constantCoeff (PowerSeries.map (evalRingHom α)
    (liveCapPolynomialGauge (livePhysicalLowerLetters w) B hz :
      PowerSeries (markedCapLowerField w)[X])) = 1
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change (evalRingHom α) (PowerSeries.constantCoeff
    (liveCapPolynomialSeries (livePhysicalLowerLetters w) B)) = 1
  rw [live_cap_polynomial_constant' _ B hz, map_one]

theorem trunc_eq_of_tensor_eq {w : ℕ} (u q₀ q : PowerSeries (markedCapLowerField w))
    (hu : PowerSeries.constantCoeff u = 1) (hq₀ : PowerSeries.constantCoeff q₀ = 1)
    (h : coframeTensor w u q₀ = coframeTensor w u q) :
    PowerSeries.trunc (w + 1) q₀ = PowerSeries.trunc (w + 1) q := by
  have h0 := congrFun (congrFun h 0) (Fin.last w)
  simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow, Fin.rev_last, hu,
    hq₀] at h0
  have hq : PowerSeries.constantCoeff q = 1 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0.symm
  exact (trunc_factors_of_normalized_coframe_tensor_eq w hu hq₀ hu hq h).2

theorem live_cap_flags_of_two_windows {w m₀ m₁ : ℕ} (hw : 0 < w)
    (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1))
    (h₀ : U₀.Connected) (h₁ : U₁.Connected)
    (hs₀ : SkewCoframeRigidity.Coframe.span U₀ = w) (hs₁ : SkewCoframeRigidity.Coframe.span U₁ = w)
    (Wd : Diagram) (hW : IsConnectedSkew Wd) (hsW : span Wd = w)
    (α : markedCapLowerField w)
    (rows cols : Bool → Finset (Fin (w + 1)))
    (B : ∀ σ, Matrix (↥(cols σ)) (↥(rows σ)) (markedCapLowerField w))
    (hz : ∀ σ, 0 ∉ cols σ)
    (hAB : ∀ σ, (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag (rows σ)) (capFlag (cols σ)) * B σ = 1)
    (hBA : ∀ σ, B σ * (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag (rows σ)) (capFlag (cols σ)) = 1)
    (Rs₀ q₀ Rs₁ q₁ S : PowerSeries (markedCapLowerField w)) (hS : PowerSeries.constantCoeff S = 1)
    (hR₀ : ∀ i : Fin (w + 1), algebraMap (markedCapLowerField w) Kphys
      (PowerSeries.coeff i.val Rs₀) = (physicalCoframe U₀).coeff i.val)
    (hR₁ : ∀ i : Fin (w + 1), algebraMap (markedCapLowerField w) Kphys
      (PowerSeries.coeff i.val Rs₁) = (physicalCoframe U₁).coeff i.val)
    (hL₀ : ∀ i : Fin (w + 1), algebraMap (markedCapLowerField w) Kphys
      (PowerSeries.coeff i.val (q₀ * (↑(liveCapGaugeResidue α (B false) (hz false))⁻¹ :
        PowerSeries (markedCapLowerField w)))) = (physicalCoframe U₀.rotation).coeff i.val)
    (hL₁ : ∀ i : Fin (w + 1), algebraMap (markedCapLowerField w) Kphys
      (PowerSeries.coeff i.val (q₁ * (↑(liveCapGaugeResidue α (B true) (hz true))⁻¹ :
        PowerSeries (markedCapLowerField w)))) = (physicalCoframe U₁.rotation).coeff i.val)
    (hq₀ : PowerSeries.constantCoeff q₀ = 1) (hq₁ : PowerSeries.constantCoeff q₁ = 1)
    (hS0 : ∀ k ≤ w, algebraMap (markedCapLowerField w) Kphys (PowerSeries.coeff k S) =
      (cellPhysicalCoframe Wd * cellPhysicalCoframe (rotate Wd)).coeff k)
    (hprod₀ : PowerSeries.trunc (w + 1) (Rs₀ * (q₀ * (↑(liveCapGaugeResidue α (B false) (hz false))⁻¹ :
        PowerSeries (markedCapLowerField w)))) = PowerSeries.trunc (w + 1) S)
    (hprod₁ : PowerSeries.trunc (w + 1) (Rs₁ * (q₁ * (↑(liveCapGaugeResidue α (B true) (hz true))⁻¹ :
        PowerSeries (markedCapLowerField w)))) = PowerSeries.trunc (w + 1) S)
    (hcap : PowerSeries.trunc (w + 1)
        ((liveCapGaugeResidue α (B false) (hz false) : PowerSeries (markedCapLowerField w)) *
          (liveCapGaugeResidue α (B true) (hz true) : PowerSeries (markedCapLowerField w))) =
        PowerSeries.trunc (w + 1) (Rs₀ * Rs₁))
    (F : Matrix (Fin (w + 1)) (Fin (w + 1)) Kphys) (H : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) Kphys)
    (hpair : F = H false + H true)
    (htrace : -Matrix.trace ((liveCapNormalized
      ((B false).map (algebraMap (markedCapLowerField w) Kphys)) (hz false) +
      liveCapNormalized ((B true).map (algebraMap (markedCapLowerField w) Kphys)) (hz true)) *
        rawBeforePole w) = ((m₀ + m₀ : ℕ) : Kphys))
    (hF : HasClearedLiveMatrix (markedCapRawEval w) α F
      (-(coframeTensor w 1 S + coframeTensor w 1 S)))
    (hH₀ : HasClearedLiveMatrix (markedCapRawEval w) α (H false)
      (-coframeTensor w ((↑(liveCapGaugeResidue α (B false) (hz false))⁻¹ :
        PowerSeries (markedCapLowerField w)) * Rs₀) q₀))
    (hH₁ : HasClearedLiveMatrix (markedCapRawEval w) α (H true)
      (-coframeTensor w ((↑(liveCapGaugeResidue α (B true) (hz true))⁻¹ :
        PowerSeries (markedCapLowerField w)) * Rs₁) q₁)) :
    m₁ = m₀ ∧
      ((cols false).map Fin.valEmbedding = colSet U₀ ∧
        ∃ s ∈ insert w (rowSet U₀), s ∉ (rows false).map Fin.valEmbedding ∧
          (rows false).map Fin.valEmbedding = (insert w (rowSet U₀)).erase s) ∧
      ((cols true).map Fin.valEmbedding = colSet U₁ ∧
        ∃ s ∈ insert w (rowSet U₁), s ∉ (rows true).map Fin.valEmbedding ∧
          (rows true).map Fin.valEmbedding = (insert w (rowSet U₁)).erase s) := by
  have hwhole₀ := (window_shape_and_whole U₀ h₀ hs₀ Wd hW hsW Rs₀ _ S hR₀ hL₀ hprod₀ hS0).2.2
  have hwhole₁ := (window_shape_and_whole U₁ h₁ hs₁ Wd hW hsW Rs₁ _ S hR₁ hL₁ hprod₁ hS0).2.2
  obtain ⟨hm₀, hm₁⟩ := window_rank_eq U₀ U₁ h₀ h₁ Wd hW hwhole₀ hwhole₁
  have hm : m₁ = m₀ := hm₁.trans hm₀.symm
  subst hm
  refine ⟨rfl, ?_⟩
  classical
  have hinv : ∀ σ, PowerSeries.constantCoeff
      (↑(liveCapGaugeResidue α (B σ) (hz σ))⁻¹ : PowerSeries (markedCapLowerField w)) = 1 := by
    intro σ
    have h := congrArg PowerSeries.constantCoeff
      (Units.inv_mul (liveCapGaugeResidue α (B σ) (hz σ)))
    rw [map_mul, liveCapGaugeResidue_const' α (B σ) (hz σ), mul_one] at h
    simpa using h
  have hR0 : ∀ {m : ℕ} (U : BetaDiagram (m + 1)) (Rs : PowerSeries (markedCapLowerField w)),
      (∀ i : Fin (w + 1), algebraMap (markedCapLowerField w) Kphys
        (PowerSeries.coeff i.val Rs) = (physicalCoframe U).coeff i.val) →
      PowerSeries.constantCoeff Rs = 1 := by
    intro m U Rs hR
    apply (algebraMap (markedCapLowerField w) Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using hR 0
  have key := live_cap_flags_of_two_live hw (fun σ => if σ then U₁ else U₀)
    (fun σ => by cases σ; exact h₀; exact h₁)
    (fun σ => by cases σ; exact hs₀; exact hs₁)
    α rows cols B hz hAB hBA (fun σ => if σ then Rs₁ else Rs₀) S hS
    (fun σ i => by cases σ; exact hR₀ i; exact hR₁ i) hcap F H hpair htrace
    (fun σ => if σ then
      -coframeTensor w ((↑(liveCapGaugeResidue α (B true) (hz true))⁻¹ :
        PowerSeries (markedCapLowerField w)) * Rs₁) q₁ else
      -coframeTensor w ((↑(liveCapGaugeResidue α (B false) (hz false))⁻¹ :
        PowerSeries (markedCapLowerField w)) * Rs₀) q₀)
    hF (fun σ => by cases σ; exact hH₀; exact hH₁)
    (fun σ => by
      cases σ
      · exact Or.inr ⟨q₀, hq₀, rfl⟩
      · exact Or.inr ⟨q₁, hq₁, rfl⟩)
    (fun σ => by
      cases σ
      · change PowerSeries.constantCoeff (_ * Rs₀) = 1
        rw [map_mul, hinv false, hR0 U₀ Rs₀ hR₀, one_mul]
      · change PowerSeries.constantCoeff (_ * Rs₁) = 1
        rw [map_mul, hinv true, hR0 U₁ Rs₁ hR₁, one_mul])
    (fun σ q hq => by
      cases σ
      · have hu' : PowerSeries.constantCoeff ((↑(liveCapGaugeResidue α (B false) (hz false))⁻¹ :
            PowerSeries (markedCapLowerField w)) * Rs₀) = 1 := by
          rw [map_mul, hinv false, hR0 U₀ Rs₀ hR₀, one_mul]
        have hq' : -coframeTensor w ((↑(liveCapGaugeResidue α (B false) (hz false))⁻¹ :
            PowerSeries (markedCapLowerField w)) * Rs₀) q₀ =
            -coframeTensor w ((↑(liveCapGaugeResidue α (B false) (hz false))⁻¹ :
            PowerSeries (markedCapLowerField w)) * Rs₀) q := hq
        have hqq := trunc_eq_of_tensor_eq _ q₀ q hu' hq₀ (neg_injective hq')
        calc PowerSeries.trunc (w + 1) (((↑(liveCapGaugeResidue α (B false) (hz false))⁻¹ :
            PowerSeries (markedCapLowerField w)) * Rs₀) * q)
            = PowerSeries.trunc (w + 1) (((↑(liveCapGaugeResidue α (B false) (hz false))⁻¹ :
            PowerSeries (markedCapLowerField w)) * Rs₀) * q₀) := by
              rw [← PowerSeries.trunc_mul_trunc, ← hqq, PowerSeries.trunc_mul_trunc]
          _ = PowerSeries.trunc (w + 1) S := by
              rw [← hprod₀]; congr 1; ring
      · have hu' : PowerSeries.constantCoeff ((↑(liveCapGaugeResidue α (B true) (hz true))⁻¹ :
            PowerSeries (markedCapLowerField w)) * Rs₁) = 1 := by
          rw [map_mul, hinv true, hR0 U₁ Rs₁ hR₁, one_mul]
        have hq' : -coframeTensor w ((↑(liveCapGaugeResidue α (B true) (hz true))⁻¹ :
            PowerSeries (markedCapLowerField w)) * Rs₁) q₁ =
            -coframeTensor w ((↑(liveCapGaugeResidue α (B true) (hz true))⁻¹ :
            PowerSeries (markedCapLowerField w)) * Rs₁) q := hq
        have hqq := trunc_eq_of_tensor_eq _ q₁ q hu' hq₁ (neg_injective hq')
        calc PowerSeries.trunc (w + 1) (((↑(liveCapGaugeResidue α (B true) (hz true))⁻¹ :
            PowerSeries (markedCapLowerField w)) * Rs₁) * q)
            = PowerSeries.trunc (w + 1) (((↑(liveCapGaugeResidue α (B true) (hz true))⁻¹ :
            PowerSeries (markedCapLowerField w)) * Rs₁) * q₁) := by
              rw [← PowerSeries.trunc_mul_trunc, ← hqq, PowerSeries.trunc_mul_trunc]
          _ = PowerSeries.trunc (w + 1) S := by
              rw [← hprod₁]; congr 1; ring)
  exact ⟨key false, key true⟩

end SkewRestorationBash
