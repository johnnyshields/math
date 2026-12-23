-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedQ1Instances.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedQ1Instances.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedQ1Instances.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedQ1Antisym
import SkewRibbonRecognition.Children.SplTauWave

/-!
# `Q1Raw` at unwrapped wave contacts

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`. For outside
denominator inputs in `(v, r + v)` with `0 ≤ g - δ < r`, the wave contact is
`(g - δ, 0)`. The clipping and wave supports hold at each cutoff, so `Q1Raw` holds
for every `a, b ≤ M`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints SkewRibbonRecognition

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

attribute [local instance] Classical.propDecidable
noncomputable local instance (priority := 2000) oreAlgMQI {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

/-- The clock-substituted entry: `[u^n] ψ(∂_{g'} [u^{τ'+1}] Θ_{β'})` of the fine alphabet. -/
noncomputable def q1Entry (L : LandingData) (s t : ℕ) {k : ℕ} (B₀ C₀ : Fin k → ℕ) (σ : Fin k)
    (g' : OutsideG L.μ.E L.μ.width) (β' τ' : ℕ) (n : ℕ) : CoordField (LandingCoords L) :=
  PowerSeries.coeff n (mixedTwistMap L s (partialField (inFine L (.inr g'))
    (PowerSeries.coeff (τ' + 1) (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
      (fun b => ((B₀ b : ℕ) : ℤ)) (fun c => ((C₀ c : ℕ) : ℤ)) σ (β' : ℤ)))))

theorem cutoff_level_of_wave {M r v a g k : ℕ} (hgr : g < r + v)
    (h : M * r + v < k * r + ((M - a) * r + g)) :
    M ≤ (M - a) + k := by
  by_contra hna
  have h1 : (k + (M - a) + 1) * r ≤ M * r := Nat.mul_le_mul_right r (by omega)
  rw [add_mul, add_mul, one_mul] at h1
  omega

set_option maxHeartbeats 12800000 in
theorem q1Raw_all_cutoffs_unwrapped (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s)
    (g₀ g₁ : OutsideG L.μ.E L.μ.width)
    (hgv₀ : v < g₀.val.toNat) (hgr₀ : g₀.val.toNat < r + v)
    (hgv₁ : v < g₁.val.toNat) (hgr₁ : g₁.val.toNat < r + v)
    (hpriv₀ : 0 ≤ (g₀.val.toNat : ℤ) - L.δ) (hprivr₀ : (g₀.val.toNat : ℤ) - L.δ < r)
    (hpriv₁ : 0 ≤ (g₁.val.toNat : ℤ) - L.δ) (hprivr₁ : (g₁.val.toNat : ℤ) - L.δ < r)
    (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t) (hr0 : L.μ.period.toNat ≠ 0)
    (hl : MixedWholeLists L (fun b => ((natRows L b : ℕ) : ℤ))
      (fun c => ((natColsMix L s t c : ℕ) : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ))).det)
    (hBβ : ∀ b, ((natRows L b : ℕ) : ℤ) - β < (L.μ.period.toNat : ℤ))
    (c : F) (rho : ℕ → F) (h2 : (2 : F) ≠ 0)
    (hE : Q1Entries (q1Entry L s t (natRows L) (natColsMix L s t) σ g₁
        (((g₀.val.toNat : ℤ) - L.δ).toNat) 0)
      (q1Entry L s t (natRows L) (natColsMix L s t) σ g₀
        (((g₁.val.toNat : ℤ) - L.δ).toNat) 0) c rho)
    (a b : ℕ) (haM : a ≤ L.M) (hbM : b ≤ L.M) :
    Q1Raw L.M (fun j k => mixedArray L s j k)
      (q1Entry L s t (natRows L) (natColsMix L s t) σ g₁ (((g₀.val.toNat : ℤ) - L.δ).toNat) 0)
      (q1Entry L s t (natRows L) (natColsMix L s t) σ g₀ (((g₁.val.toNat : ℤ) - L.δ).toNat) 0)
      a b := by
  classical
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have nl := mixedListFacts hc hph
  have hlo : ∀ b, natRows L b ≤ v ↔ natColsMix L s t b ≤ v := fun b => by
    have := nl.hlo b; omega
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt⟩ := mixed_flags_of_lists hc hph hr hv
    (natRows L) (natColsMix L s t) nl.hρ nl.hκ
  have hQM : (Q : ℤ) = L.M * r + L.δ := by
    have hN' : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
      MarkedInner.span_compose L.connV L.legal
    have : L.Q = (span L.E : ℤ) - L.w := rfl
    have hMM : (L.M : ℤ) = span L.V := rfl
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    rw [hQ, this, hN', hMM.symm, hδ, hr]; ring
  have hQβ' : ∀ g : OutsideG L.μ.E L.μ.width, 0 ≤ (g.val.toNat : ℤ) - L.δ →
      (g.val.toNat : ℤ) - L.δ < r →
      Q + ((g.val.toNat : ℤ) - L.δ).toNat = (L.M + 0) * r + g.val.toNat := by
    intro g h1 h2'
    have h0 : (0 : ℤ) ≤ (g.val.toNat : ℤ) - L.δ := by omega
    have : ((Q + ((g.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ) =
        (((L.M + 0) * r + g.val.toNat : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg h0, hQM]; ring
    exact_mod_cast this
  have hβlt : ∀ g : OutsideG L.μ.E L.μ.width, 0 ≤ (g.val.toNat : ℤ) - L.δ →
      (g.val.toNat : ℤ) - L.δ < r → ((g.val.toNat : ℤ) - L.δ).toNat < r := by
    intro g h1 h2'; omega
  have hBβ' : ∀ g : OutsideG L.μ.E L.μ.width, ∀ b', ((natRows L b' : ℕ) : ℤ) -
      (((g.val.toNat : ℤ) - L.δ).toNat : ℕ) < (L.μ.period.toNat : ℤ) := by
    intro g b'
    have := hB b'
    have h0 : (0 : ℤ) ≤ ((((g.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ) := by positivity
    have e : (L.μ.period.toNat : ℤ) = r := by omega
    omega
  have hok : ∀ (g : OutsideG L.μ.E L.μ.width) (c' : ℕ), c' ≤ L.M →
      MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
        ((L.M - c') * r + g.val.toNat) := by
    intro g c' hc'
    have := mixedWaveOK_of_input hM hph hc hr hv (natRows L) (natColsMix L s t) nl.hρ nl.hκ hlo
      c' hc' (Sum.inr g)
    simpa [inKind, inPos] using this
  have hwv : ∀ (g : OutsideG L.μ.E L.μ.width) (c' : ℕ), g.val.toNat < r + v →
      ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - c') * r + g.val.toNat) →
        L.M + 0 ≤ (L.M - c') + k.val := fun _ _ hgr _ h => cutoff_level_of_wave hgr h
  have hGi : ∀ e e' : ℕ, ∃ Ginv : PowerSeries (WaveRing F),
      Ginv * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) false false e e' = 1 :=
    fun e e' => exists_waveGK_inv _ (landingBaseGinv s t) (landingBaseGinv_mul s t) false false e e'
  obtain ⟨Ginv, hGinv⟩ := hGi ((L.M - a) * r + g₀.val.toNat) ((L.M - b) * r + g₁.val.toNat)
  obtain ⟨Ginv', hGinv'⟩ := hGi ((L.M - a) * r + g₁.val.toNat) ((L.M - b) * r + g₀.val.toNat)
  exact mixed_q1_raw_antisym hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ a b haM hbM g₀ g₁
    hgv₀ hgr₀ hgv₁ hgr₁ (hok g₀ a haM) (hok g₁ b hbM)
    (((g₀.val.toNat : ℤ) - L.δ).toNat) 0 (((g₁.val.toNat : ℤ) - L.δ).toNat) 0
    (hβlt g₀ hpriv₀ hprivr₀) (by omega) (hβlt g₁ hpriv₁ hprivr₁) (by omega)
    (hQβ' g₀ hpriv₀ hprivr₀) (hQβ' g₁ hpriv₁ hprivr₁)
    (hwv g₀ a hgr₀) (hwv g₁ b hgr₁) Ginv hGinv hmix hs hr0 hl hD
    (hBβ' g₀) (hBβ' g₁) hBβ (hok g₁ a haM) (hok g₀ b hbM) (hwv g₁ a hgr₁)
    (hwv g₀ b hgr₀) Ginv' hGinv' c rho h2 hE

end SkewRibbonRecognition.Comparison
