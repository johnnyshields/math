/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.MixedQ1Antisym
import SkewRibbonRecognition.Cofaces.MixedHkeyQ1

/-!
# The `hcurl` chain at a cutoff `a ≥ 1`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: the antisymmetrized
`q = 1` identity at `(a, M)`, put in keyed-prefix form, gives the `hcurl` of the truncated
products for the data `(G, C)` against `(C, G)`, once the box array is `adjDiff κ M G C`.

* `hcurl_chain`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints SkewRibbonRecognition

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

attribute [local instance] Classical.propDecidable
noncomputable local instance (priority := 2000) oreAlgMHC {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

set_option maxHeartbeats 12800000 in
theorem hcurl_chain (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L)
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
    (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t) (hr0 : L.μ.period.toNat ≠ 0)
    (hl : MixedWholeLists L (fun b => ((natRows L b : ℕ) : ℤ))
      (fun c => ((natColsMix L s t c : ℕ) : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ))).det)
    (hBβ₀ : ∀ b, ((natRows L b : ℕ) : ℤ) - β₀ < (L.μ.period.toNat : ℤ))
    (hBβ₁ : ∀ b, ((natRows L b : ℕ) : ℤ) - β₁ < (L.μ.period.toNat : ℤ))
    (hBβ : ∀ b, ((natRows L b : ℕ) : ℤ) - β < (L.μ.period.toNat : ℤ))
    (hok₀' : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - a) * r + g₁.val.toNat))
    (hok₁' : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - b) * r + g₀.val.toNat))
    (hwave₀' : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - a) * r + g₁.val.toNat) →
      L.M + τ₁ ≤ (L.M - a) + k.val)
    (hwave₁' : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - b) * r + g₀.val.toNat) →
      L.M + τ₀ ≤ (L.M - b) + k.val)
    (Ginv' : PowerSeries (WaveRing F))
    (hGinv' : Ginv' * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) false false
      ((L.M - a) * r + g₁.val.toNat) ((L.M - b) * r + g₀.val.toNat) = 1)
    (c : F) (rho : ℕ → F) (h2 : (2 : F) ≠ 0)
    (hE : Q1Entries
      (fun n => PowerSeries.coeff n (mixedTwistMap L s (partialField (inFine L (.inr g₁))
        (PowerSeries.coeff (τ₀ + 1) (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
          (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
          (β₀ : ℤ))))))
      (fun n => PowerSeries.coeff n (mixedTwistMap L s (partialField (inFine L (.inr g₀))
        (PowerSeries.coeff (τ₁ + 1) (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
          (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
          (β₁ : ℤ))))))
      c rho)
    (hb : b = L.M) (hc0 : c ≠ 0) (κ : F) (hκ : κ ≠ 0) (G C : Polynomial F)
    (hG : ∀ k, L.M ≤ k → G.coeff k = 0) (hC : ∀ k, L.M ≤ k → C.coeff k = 0) (ha : 1 ≤ a)
    (hbox : boxArr L.M (fun j k => mixedArray L s j k)
      = adjDiff κ L.M (fun k => G.coeff k) (fun k => C.coeff k)) :
    ∑ E ∈ Finset.Ico a L.M, G.coeff E * ∑ y ∈ Finset.HasAntidiagonal.antidiagonal (L.M + a - 1 - E),
        (rho y.1 / rho 0) * C.coeff y.2 =
      ∑ E ∈ Finset.Ico a L.M, C.coeff E * ∑ y ∈ Finset.HasAntidiagonal.antidiagonal (L.M + a - 1 - E),
        (rho y.1 / rho 0) * G.coeff y.2 := by
  have hq := mixed_q1_raw_antisym hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ a b haM hbM g₀ g₁
    hgv₀ (by omega) hgv₁ (by omega) hok₀ hok₁ β₀ τ₀ β₁ τ₁ hβ₀ hτ₀ hβ₁ hτ₁ hQβ₀ hQβ₁ hwave₀ hwave₁
    Ginv hGinv
    hmix hs hr0 hl hD hBβ₀ hBβ₁ hBβ hok₀' hok₁' hwave₀' hwave₁' Ginv' hGinv' c rho h2 hE
  subst hb
  have hk := hkey_of_q1 L.M _ _ _ c hc0 rho hE hq
  rw [hbox] at hk
  refine hcurl_of_adjDiff κ hκ L.M G C (fun k => rho k / rho 0) hG hC ha haM ?_
  have hsc : ∀ D, hshift a (fun k => rho k / rho 0) D = (rho 0)⁻¹ * hshift a rho D := by
    intro D; unfold hshift; split_ifs <;> simp [div_eq_inv_mul]
  have e : ∀ D, keyedPrefix (adjDiff κ L.M (fun k => G.coeff k) (fun k => C.coeff k))
      (L.M : ℤ) (a : ℤ) D * hshift a (fun k => rho k / rho 0) D
      = (rho 0)⁻¹ * (keyedPrefix (adjDiff κ L.M (fun k => G.coeff k) (fun k => C.coeff k))
        (L.M : ℤ) (a : ℤ) D * hshift a rho D) := fun D => by rw [hsc]; ring
  simp only [e, ← Finset.mul_sum]
  rw [hk, mul_zero]

end SkewRibbonRecognition.Comparison
