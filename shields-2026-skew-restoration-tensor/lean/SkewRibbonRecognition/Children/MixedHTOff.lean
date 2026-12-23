-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedHTOff.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedHTOff.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedHTOff.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.MixedHTFinal
import SkewRibbonRecognition.Children.MixedResidualsOff
import SkewRibbonRecognition.Children.RecognitionFinal
import SkewRibbonRecognition.Completion.CurrentEqBranch

/-!
# The mixed private children at a half-turn pair, off the main fiber

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:vanishing`, `ph:two-copy-equation`,
`ph:CF0`.  `MixedPrivateChildrenHTOff` from the four named statements `MixedRowsOnLine`,
`MixedFirstInterceptExcluded`, `MixedPointCofaceIdentity` in their Off forms (the second response
is `mixedSecondResponseZeroOff`); the current
equality is `currentEq_of_branch`, available off the main fiber, so it is not a premise.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison

attribute [local instance] Classical.propDecidable

/-- The two-copy calculation only needs clock exclusion at a private row with
an actual nonzero partner. -/
def MixedPrivateActiveClockOff : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}
    (σ : Fin (landingRows L).card) (a b : OutsideG L.μ.E L.μ.width),
    BranchCtx n F H χ ψ L → ¬ MainFiber H χ → L.μ.case = .d → HalfTurnPair L →
    L.μ.HasPhases (s : ℤ) (t : ℤ) →
    listOf (landingColsMix L s t) (landingRows L).card σ = s →
    (L.μ.width : ℤ) < a.val - L.δ → a.val - L.δ < L.μ.period →
    (L.μ.width : ℤ) < a.val → a.val < L.μ.period →
    firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr a) (.inr b) ≠ 0 →
    partialField (clockG L s)
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr a)) = 0

theorem mixedPrivateChildrenHTOff_of_residuals
    (hRow : MixedRowsOnLineOff) (hI : MixedPrivateActiveClockOff)
    (hP : MixedPointCofaceIdentityOff) :
    MixedPrivateChildrenHTOff := by
  intro n F H χ ψ L s t j k hb hmf hcd hw hact hph hjk hAct hpr hHT
  have hph' : L.μ.HasPhases s t := Or.inr ⟨nonempty_of_mixed L.legal (Or.inr hcd), hph⟩
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hcd hph'
  lift s to ℕ using (by omega)
  lift t to ℕ using ht0
  obtain ⟨σ, hσ, a, b, haj, hbk, hne⟩ := hAct
  simp only [Int.toNat_natCast] at hσ hne
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨hvj, hvk, hvjd, hvkd, hjr, hkr, hjdr, hkdr⟩ := hpr
  have hcurE := currentEq_of_branch hb hmf
  have hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - L.δ := fun o ho => hin_landing o ho
  have hkline : (b.val : ℤ) = s + L.μ.period.toNat + L.δ + t - a.val := by omega
  have hOL := hRow n F H χ ψ L s t σ a b hb hmf hcd hph' hσ hne
  have hent := active_hent hcd hph' σ hσ a b hne
  have hM2 : 2 ≤ L.M := by have := L.span_ge; unfold LandingData.M; omega
  obtain ⟨a', hA', hAc⟩ := mixed_row_data hb hcurE hcd hph' σ hσ hin (Sum.inr a) hOL
  obtain ⟨p₂, q₂, hq₂, hrem, hev1⟩ := mixed_remainder_data hb hcurE hcd hph' σ hσ hin a
    (by omega) (hAc)
  obtain ⟨g, c0, hg0, hrow, hgz, hG0, hlet, hwave⟩ := lambda_point_amp_mixedΛ L.legal hcd hph'
  let ev : CoordPoly L →+* FractionRing Lambda :=
    MvPolynomial.eval₂Hom (Rat.castHom (FractionRing Lambda)) (ampEmbed L hM2 c0)
  have hev : ∀ i, ev (MvPolynomial.X i) = ampEmbed L hM2 c0 i := fun i => by
    simp [ev]
  have hevq : ev q₂ ≠ 0 := by rw [hev1 (K := FractionRing Lambda) ev]; exact one_ne_zero
  have hD := pointAlphabetW_constBlock_det_ne_zero (K := ℚ) hcd hph' hM2 c0 hlet
  have hpa : (L.μ.width : ℤ) < (a.val : ℤ) - L.δ ∧ (a.val : ℤ) - L.δ < L.μ.period ∧
      (L.μ.width : ℤ) < (a.val : ℤ) ∧ (a.val : ℤ) < L.μ.period := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hz2 := mixedSecondResponseZeroOff n F H χ ψ L s t σ a hb hmf hcd hHT hph' hσ hpa.1 hpa.2.1 hpa.2.2.1 hpa.2.2.2
  have hi1 := hI σ a b hb hmf hcd hHT hph' hσ hpa.1 hpa.2.1 hpa.2.2.1 hpa.2.2.2 hne
  have hrv := hP n F H χ ψ L s t σ a hb hmf hcd hHT hph' hσ hpa.1 hpa.2.1 hpa.2.2.1 hpa.2.2.2 hz2 hi1 hM2 p₂ q₂ c0 ev hev
    hG0 hlet hevq hrem
  have hgk : (b.val : ℤ) < L.μ.period := by omega
  rcases hP : cellProfile (twoCopy L.μ) with ⟨n', P⟩
  obtain ⟨jk, hjk'⟩ := Z_properCol_wave L.legal hcd hph' hP b hgk
  obtain ⟨ξ, c, NW, DW, hξ, hNW, hDW, hNWs, hDWs, hd0, hdN, hbz, hvd, hvc, hh⟩ :=
    mixed_cleared_input_of_line hb hcurE hcd hph' (by omega) σ hσ b hin a hOL hkline hent
      (by omega) (by omega) p₂ q₂ hq₂ hrem c0 ev hev hG0 hlet hD hevq hrv g hg0 hrow hgz hwave
      hgk hP jk hjk'
  have hZ : IsConnectedSkew (L.μ.compose row2) := L.legal.isConnectedSkew_compose row2_connected
  have hspZ : (span (L.μ.compose row2) : ℤ) = 2 * L.μ.period + L.μ.width := by
    rw [MarkedInner.span_compose row2_connected L.legal, span_row2]
  have hN0 : P.xi 0 = 2 * (L.μ.period.toNat : ℤ) + L.μ.width := by
    rw [← xi_zero_profile hZ hP, hspZ, hrz]
  obtain ⟨h', k', b', S, T, hdat⟩ := children_Z_target L.legal hcd hph' hZ L.μ.period.toNat hP
    (by exact_mod_cast hN0) (by omega) hrz jk b.val ((a.val : ℤ) - L.δ)
    (by omega) (by omega) (by omega) (by omega) (by rw [hjk', hrz]) hNW hDW hNWs hDWs
    (by rw [hN0] at hbz; rw [hN0]; simpa [hrz] using hbz) hξ (by rw [hrz]; exact hh)
  obtain ⟨hvh, hhr, hbL, hbd, hvk', hkd, hkh, rest⟩ := hdat
  have hzp := zPacket_of_children (by omega) L.μ.period.toNat hrz h' k' b' S T
    ⟨hvh, hhr, hbL, by omega, hvk', hkh, rest⟩
  obtain ⟨hvh, hhr, hbL, hbr, hvk, hkh, hS, hT, hNS, hNT, cXS, cYS, cXT, cYT, hst, hSc⟩ := hzp
  exact ⟨h', k', b', S, T, hvh, hhr, hbL, hbr, hvk, hkh, hS, hT, hNS, hNT, cXS, cYS, cXT, cYT, hst,
    hSc.trans_le (twoCopy_card_le_branch hb hcd)⟩


end SkewRibbonRecognition
