-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepLamPoint.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepLamPoint.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepLamPoint.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepLamKernel
import SkewRibbonRecognition.Cofaces.ToepLamDecomp

/-!
# The mixed response value in coface terms, over `Frac Λ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:zero-matrix` and `ph:coface-data`: at a
point of `Frac Λ` whose wave-free alphabet is `hΛ` up to `N_J`, the first response at a denominator
coordinate `g` with `0 < g - δ < N_J` is `-(η Q_{N_J + δ - g} + R Z)`, with `η` the top coefficient
of the one-period row, `Q` the numerator coefficient of the rotated profile of `J`, `R` the
residual of the row at the column `t` and `Z` the correction coefficient.

* `mixedPointValue_coface`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Matrix

theorem mixedPointValue_coface {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ}
    (hph : L.μ.HasPhases s t) (c : LandingCoords L → FractionRing Lambda)
    (hal : ∀ n : ℕ, (n : ℤ) ≤ span L.μ.E →
      PowerSeries.coeff n ((chartBaseP L c s.toNat : PowerSeries (FractionRing Lambda)) *
        (chartBaseG L c s.toNat t.toNat : PowerSeries (FractionRing Lambda))⁻¹) = hΛ n)
    {σ : Fin (landingRows L).card}
    (hσ : listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s)
    (g : OutsideG L.μ.E L.μ.width) (hd : 0 < (g.val : ℤ) - L.δ)
    (hdN : (g.val : ℤ) - L.δ < span L.μ.E) :
    ∃ η R : FractionRing Lambda, η ≠ 0 ∧
      mixedPointValue c s.toNat t.toNat σ g =
        -(η * cofaceP (cellProfile L.μ.E).2.rotate ((span L.μ.E : ℤ) - ((g.val : ℤ) - L.δ)) +
          R * LamPort.cofaceZΛ (cellProfile L.μ.E).2 t ((g.val : ℤ) - L.δ)) := by
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  have hph' := hph
  obtain ⟨hρi, hκi, hρ, hκ⟩ := LamPort.landing_listing_facts hc hph
  set ρ := listOf (landingRows L) (landingRows L).card with hρdef
  set κ := listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card with hκdef
  set h := pointAlphabet c s.toNat t.toNat with hhdef
  have hh : ∀ n : ℤ, n ≤ (span L.μ.E : ℤ) → h n = hΛ n := fun n hn =>
    LamPort.pointAlphabet_eq_hΛ c hal n hn
  obtain ⟨β, hβ, -⟩ := LamPort.native_top_row hl hc hph ρ κ hρi hκi hρ hκ
  obtain ⟨-, htop⟩ := LamPort.leftRow_top hc hph ρ κ hρi hκi hρ hκ h hh hσ hβ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  obtain ⟨-, hYt, -, -⟩ := mixed_slots hl hc hph
  have htY : t ∈ betaY L.μ.E :=
    (mem_betaY_iff_Yw hJ t).2 ⟨ht0, by omega, hYt⟩
  have hdec := LamPort.cofaceDecompΛ L.μ.E hJ (ellResp h L.μ.period.toNat ρ κ σ) t
    (fun x hx => by
      by_contra hn; exact hx (LamPort.leftRow_eq_zero_of_not_mem hc hph ρ κ hρi hκi hρ hκ h hh hσ hn))
    htop htY
    (fun y hy hyt => LamPort.leftRow_kernel hc hph ρ κ hρi hκi hρ hκ h hh hσ hy hyt)
    ((g.val : ℤ) - L.δ) hd hdN
  refine ⟨ellResp h L.μ.period.toNat ρ κ σ (span L.μ.E : ℤ),
    ∑ x ∈ betaX L.μ.E, ellResp h L.μ.period.toNat ρ κ σ x * hΛ (x - t), htop, ?_⟩
  rw [LamPort.mixedPointValue_eq_row hc hph c hal hσ g hd, hdec]

end SkewRibbonRecognition
