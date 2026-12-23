-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedOrientationE2Top.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedOrientationE2Top.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedOrientationE2Top.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedOrientationE2
import SkewRibbonRecognition.Cofaces.MixedThetaMarkOnly

/-!
# The borderline second-derivative baseline

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers` ("in the sole
borderline case `τ = 1`, `d = 1` the surviving second derivative is that of the actual mark-only
`T_0`, hence is zero"): at `(M - a) + (M - b) = M` the second-derivative baseline sum only meets
`T₂(M) = ∂_{g₁} ∂_{g₀} [u⁰] Θ_β`; given that this vanishes, the two response parts sum to zero.

* `mixed_respParts_zero_den_top`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

attribute [local instance] Classical.propDecidable
noncomputable local instance (priority := 2000) oreAlgMOE2T {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

set_option maxHeartbeats 12800000 in
theorem mixed_respParts_zero_den_top (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s) (a b : ℕ) (haM : a ≤ L.M)
    (hbM : b ≤ L.M) (g₀ g₁ : OutsideG L.μ.E L.μ.width)
    (hgv₀ : v < g₀.val.toNat) (hgr₀ : g₀.val.toNat < r)
    (hgv₁ : v < g₁.val.toNat) (hgr₁ : g₁.val.toNat < r)
    (hok₀ : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - a) * r + g₀.val.toNat))
    (hok₁ : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - b) * r + g₁.val.toNat))
    (β₀ τ₀ β₁ τ₁ : ℕ) (hβ₀ : β₀ < r) (hτ₀ : τ₀ ≤ 1) (hβ₁ : β₁ < r) (hτ₁ : τ₁ ≤ 1)
    (hQβ₀ : Q + β₀ = (L.M + τ₀) * r + g₀.val.toNat)
    (hQβ₁ : Q + β₁ = (L.M + τ₁) * r + g₁.val.toNat)
    (hwave₀ : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - a) * r + g₀.val.toNat) →
      L.M + τ₀ ≤ (L.M - a) + k.val)
    (hwave₁ : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - b) * r + g₁.val.toNat) →
      L.M + τ₁ ≤ (L.M - b) + k.val)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) false false
      ((L.M - a) * r + g₀.val.toNat) ((L.M - b) * r + g₁.val.toNat) = 1)
    (hcut : (L.M - a) + (L.M - b) = L.M)
    (hT0 : partialField (landingGC L g₁) (partialField (landingGC L g₀)
      (coeff 0 (mixedTheta (alphabet (wholeH L s t)) r (fun b => ((natRows L b : ℕ) : ℤ))
        (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β : ℤ)))) = 0) :
    respPart (mixedArray L s)
        (fun n : ℤ => -mixedRespDer L s t r (natRows L) (natColsMix L s t) σ
          (partialField (landingGC L g₁)) β₀ τ₀ (L.M - b) n) L.M a +
      respPart (mixedArray L s)
        (fun n : ℤ => -mixedRespDer L s t r (natRows L) (natColsMix L s t) σ
          (partialField (landingGC L g₀)) β₁ τ₁ (L.M - a) n) L.M b = 0 := by
  have h := mixed_respOrientation2_den hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ a b haM hbM g₀ g₁
    hgv₀ (by omega) hgv₁ (by omega) hok₀ hok₁ β₀ τ₀ β₁ τ₁ hβ₀ hτ₀ hβ₁ hτ₁ hQβ₀ hQβ₁ hwave₀ hwave₁
    Ginv hGinv
  rw [orientationSum_eq_zero_of_low, add_zero] at h
  · exact h
  · intro n hn
    by_cases hnc : (L.M - a) + (L.M - b) ≤ n
    · have : n = (L.M - a) + (L.M - b) := by omega
      rw [if_pos hnc, this, Nat.sub_self, hT0]
    · rw [if_neg hnc]

set_option maxHeartbeats 12800000 in
/-- **The borderline case `d = 1`**: the surviving baseline term is the second variation of the
mark-only `T_0`, which vanishes. -/
theorem mixed_respParts_zero_den_borderline (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s) (a b : ℕ) (haM : a ≤ L.M)
    (hbM : b ≤ L.M) (g₀ g₁ : OutsideG L.μ.E L.μ.width)
    (hgv₀ : v < g₀.val.toNat) (hgr₀ : g₀.val.toNat < r)
    (hgv₁ : v < g₁.val.toNat) (hgr₁ : g₁.val.toNat < r)
    (hok₀ : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - a) * r + g₀.val.toNat))
    (hok₁ : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - b) * r + g₁.val.toNat))
    (β₀ τ₀ β₁ τ₁ : ℕ) (hβ₀ : β₀ < r) (hτ₀ : τ₀ ≤ 1) (hβ₁ : β₁ < r) (hτ₁ : τ₁ ≤ 1)
    (hQβ₀ : Q + β₀ = (L.M + τ₀) * r + g₀.val.toNat)
    (hQβ₁ : Q + β₁ = (L.M + τ₁) * r + g₁.val.toNat)
    (hwave₀ : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - a) * r + g₀.val.toNat) →
      L.M + τ₀ ≤ (L.M - a) + k.val)
    (hwave₁ : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - b) * r + g₁.val.toNat) →
      L.M + τ₁ ≤ (L.M - b) + k.val)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) false false
      ((L.M - a) * r + g₀.val.toNat) ((L.M - b) * r + g₁.val.toNat) = 1)
    (hcut : (L.M - a) + (L.M - b) = L.M) :
    respPart (mixedArray L s)
        (fun n : ℤ => -mixedRespDer L s t r (natRows L) (natColsMix L s t) σ
          (partialField (landingGC L g₁)) β₀ τ₀ (L.M - b) n) L.M a +
      respPart (mixedArray L s)
        (fun n : ℤ => -mixedRespDer L s t r (natRows L) (natColsMix L s t) σ
          (partialField (landingGC L g₀)) β₁ τ₁ (L.M - a) n) L.M b = 0 := by
  refine mixed_respParts_zero_den_top hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ a b haM hbM
    g₀ g₁ hgv₀ hgr₀ hgv₁ hgr₁ hok₀ hok₁ β₀ τ₀ β₁ τ₁ hβ₀ hτ₀ hβ₁ hτ₁ hQβ₀ hQβ₁ hwave₀ hwave₁
    Ginv hGinv hcut ?_
  have h0 := partialField_mixedThetaRecord_zero_private hc hph σ hσ hr hv β g₀ hgv₀ hgr₀
  have h0' : partialField (landingGC L g₀)
      (coeff 0 (mixedTheta (alphabet (wholeH L s t)) r (fun b => ((natRows L b : ℕ) : ℤ))
        (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β : ℤ))) = 0 := h0
  rw [h0']
  exact map_zero _

set_option maxHeartbeats 12800000 in
/-- **The half-turn-free second-derivative cutoff equation**, for every pair of cutoffs with
`M ≤ (M - a) + (M - b)`: the two response parts sum to zero. -/
theorem mixed_respParts_zero_den_all (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s) (a b : ℕ) (haM : a ≤ L.M)
    (hbM : b ≤ L.M) (g₀ g₁ : OutsideG L.μ.E L.μ.width)
    (hgv₀ : v < g₀.val.toNat) (hgr₀ : g₀.val.toNat < r)
    (hgv₁ : v < g₁.val.toNat) (hgr₁ : g₁.val.toNat < r)
    (hok₀ : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - a) * r + g₀.val.toNat))
    (hok₁ : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - b) * r + g₁.val.toNat))
    (β₀ τ₀ β₁ τ₁ : ℕ) (hβ₀ : β₀ < r) (hτ₀ : τ₀ ≤ 1) (hβ₁ : β₁ < r) (hτ₁ : τ₁ ≤ 1)
    (hQβ₀ : Q + β₀ = (L.M + τ₀) * r + g₀.val.toNat)
    (hQβ₁ : Q + β₁ = (L.M + τ₁) * r + g₁.val.toNat)
    (hwave₀ : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - a) * r + g₀.val.toNat) →
      L.M + τ₀ ≤ (L.M - a) + k.val)
    (hwave₁ : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - b) * r + g₁.val.toNat) →
      L.M + τ₁ ≤ (L.M - b) + k.val)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) false false
      ((L.M - a) * r + g₀.val.toNat) ((L.M - b) * r + g₁.val.toNat) = 1)
    (hcut : L.M ≤ (L.M - a) + (L.M - b)) :
    respPart (mixedArray L s)
        (fun n : ℤ => -mixedRespDer L s t r (natRows L) (natColsMix L s t) σ
          (partialField (landingGC L g₁)) β₀ τ₀ (L.M - b) n) L.M a +
      respPart (mixedArray L s)
        (fun n : ℤ => -mixedRespDer L s t r (natRows L) (natColsMix L s t) σ
          (partialField (landingGC L g₀)) β₁ τ₁ (L.M - a) n) L.M b = 0 := by
  rcases hcut.lt_or_eq with h | h
  · exact mixed_respParts_zero_den hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ a b haM hbM
      g₀ g₁ hgv₀ hgr₀ hgv₁ hgr₁ hok₀ hok₁ β₀ τ₀ β₁ τ₁ hβ₀ hτ₀ hβ₁ hτ₁ hQβ₀ hQβ₁ hwave₀ hwave₁
      Ginv hGinv h
  · exact mixed_respParts_zero_den_borderline hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ a b
      haM hbM g₀ g₁ hgv₀ hgr₀ hgv₁ hgr₁ hok₀ hok₁ β₀ τ₀ β₁ τ₁ hβ₀ hτ₀ hβ₁ hτ₁ hQβ₀ hQβ₁ hwave₀
      hwave₁ Ginv hGinv h.symm

end SkewRibbonRecognition.Comparison
