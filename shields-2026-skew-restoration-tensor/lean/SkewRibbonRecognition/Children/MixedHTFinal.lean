-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedHTFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedHTFinal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedHTFinal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedAssembly
import SkewRibbonRecognition.Children.SecondResponseZero
import SkewRibbonRecognition.Completion.MixedHalfTurn

/-!
# The mixed private children at a half-turn coarse pair, from four named inputs

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:vanishing`, `ph:two-copy-equation`,
`ph:CF0`.  Everything from the geometric exit (`zPacket_of_children`, the cleared equation of
`Z`, the children `S`, `T`) to `MixedPrivateChildrenHT` is proved; it consumes `CurrentEq` and four
named statements, each a separate entry:

* `MixedRowsOnLine`: the weight line at an active row (`ph:matrix-powers`).
* `MixedSecondResponseZero`: the second response of a private input vanishes
  (`ph:vanishing`); `private_second_response_zero` proves it once its wave inputs are supplied.
* `MixedFirstInterceptExcluded`: the first intercept of a private active row is constant in the
  clock (`ph:intercept-exclusion`, the positive-power exclusion).
* `MixedPointCofaceIdentity`: at an amplified point the clock remainder of the second response
  equals the coface term `R Z_d` of `Z` (`ph:two-copy-equation`, `ph:CF0`).

* `mixedPrivateChildrenHT_of_residuals`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison

attribute [local instance] Classical.propDecidable

/-- **`ph:vanishing`: the second response of a private input vanishes.**  At a half-turn
coarse pair, with a private denominator input `go` (`v < go - δ < r`) of the row of `σ`, the
second fine response `F₂` of `go` is zero. -/
def MixedSecondResponseZero : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℕ)
    (σ : Fin (landingRows L).card) (go : OutsideG L.μ.E L.μ.width),
    BranchCtx n F H χ ψ L → L.μ.case = .d → HalfTurnPair L → L.μ.HasPhases (s : ℤ) (t : ℤ) →
    listOf (landingColsMix L s t) (landingRows L).card σ = s →
    (L.μ.width : ℤ) < (go.val : ℤ) - L.δ → (go.val : ℤ) - L.δ < L.μ.period →
    (L.μ.width : ℤ) < (go.val : ℤ) → (go.val : ℤ) < L.μ.period →
    fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 2 (.inr go) = 0

/-- **`ph:intercept-exclusion`: the first intercept of a private active row is constant in the
clock.**  Under the premises of `MixedSecondResponseZero`, the clock derivative of the first
response `F₁` of `go` is zero. -/
def MixedFirstInterceptExcluded : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℕ)
    (σ : Fin (landingRows L).card) (go : OutsideG L.μ.E L.μ.width),
    BranchCtx n F H χ ψ L → L.μ.case = .d → HalfTurnPair L → L.μ.HasPhases (s : ℤ) (t : ℤ) →
    listOf (landingColsMix L s t) (landingRows L).card σ = s →
    (L.μ.width : ℤ) < (go.val : ℤ) - L.δ → (go.val : ℤ) - L.δ < L.μ.period →
    (L.μ.width : ℤ) < (go.val : ℤ) → (go.val : ℤ) < L.μ.period →
    partialField (clockG L s)
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr go)) = 0

/-- **`ph:two-copy-equation`, `ph:CF0`: the point identity.**  At a private active input with
`F₂ = 0` and a constant first intercept, the clock remainder `ev p₂ / ev q₂` of the second
response at an amplified point (with `hG0`, `hlet`, `hD`) equals the coface term
`(∑_x W_x hΛ(x - t)) Z_d` of `Z`.  Equivalently, the numerator coefficient of the rotated profile
of `Z` satisfies `-ℓ_v(0) Q = ∑_j a_j c0_j` there. -/
def MixedPointCofaceIdentity : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℕ)
    (σ : Fin (landingRows L).card) (go : OutsideG L.μ.E L.μ.width),
    BranchCtx n F H χ ψ L → L.μ.case = .d → HalfTurnPair L → L.μ.HasPhases (s : ℤ) (t : ℤ) →
    listOf (landingColsMix L s t) (landingRows L).card σ = s →
    (L.μ.width : ℤ) < (go.val : ℤ) - L.δ → (go.val : ℤ) - L.δ < L.μ.period →
    (L.μ.width : ℤ) < (go.val : ℤ) → (go.val : ℤ) < L.μ.period →
    fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 2 (.inr go) = 0 →
    partialField (clockG L s)
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr go)) = 0 →
    ∀ (hM2 : 2 ≤ L.M) (p₂ q₂ : CoordPoly L)
      (c0 : AmpCoords L.μ 2 → FractionRing Lambda) (ev : CoordPoly L →+* FractionRing Lambda),
    (∀ i, ev (MvPolynomial.X i) = ampEmbed L hM2 c0 i) →
    (ampGcm L.μ 2 c0 s t).coeff 0 ≠ 0 →
    (∀ m : ℕ, (m : ℤ) ≤ 2 * L.μ.period + L.μ.width →
      PowerSeries.coeff m ((ampPcm L.μ 2 c0 s : PowerSeries (FractionRing Lambda)) *
        (ampGcm L.μ 2 c0 s t : PowerSeries (FractionRing Lambda))⁻¹) = hΛ m) →
    ev q₂ ≠ 0 →
    fineMap L (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 2 (.inr go)) -
      fineMap L (partialField (clockG L s)
        (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr go))) *
        PowerSeries.coeff 1 (returnedTail L) =
      algebraMap (CoordPoly L) (CoordField (LandingCoords L)) p₂ /
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) q₂ →
    MixedRemainderVanishes L.μ t ((go.val : ℤ) - L.δ)
      (toeplitzW (mixedEllAt (pointAlphabetW L (ampEmbed L hM2 c0) s t) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ) L.μ.period)
      (ev p₂ / ev q₂)

/-- **The private children of an active mixed pair at a half-turn coarse pair.** -/
theorem mixedPrivateChildrenHT_of_residuals
    (hCur : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → CurrentEq L)
    (hRow : MixedRowsOnLine) (hF2 : MixedSecondResponseZero)
    (hI : MixedFirstInterceptExcluded) (hP : MixedPointCofaceIdentity) :
    MixedPrivateChildrenHT := by
  intro n F H χ ψ L s t j k hb hcd hw hact hph hjk hAct hpr hHT
  have hph' : L.μ.HasPhases s t := Or.inr ⟨nonempty_of_mixed L.legal (Or.inr hcd), hph⟩
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hcd hph'
  lift s to ℕ using (by omega)
  lift t to ℕ using ht0
  obtain ⟨σ, hσ, a, b, haj, hbk, hne⟩ := hAct
  simp only [Int.toNat_natCast] at hσ hne
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨hvj, hvk, hvjd, hvkd, hjr, hkr, hjdr, hkdr⟩ := hpr
  have hcurE := hCur n F H χ ψ L hb
  have hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - L.δ := fun o ho => hin_landing o ho
  have hkline : (b.val : ℤ) = s + L.μ.period.toNat + L.δ + t - a.val := by omega
  have hOL := hRow n F H χ ψ L s t σ a b hb hcd hph' hσ hne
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
  have hz2 := hF2 n F H χ ψ L s t σ a hb hcd hHT hph' hσ hpa.1 hpa.2.1 hpa.2.2.1 hpa.2.2.2
  have hi1 := hI n F H χ ψ L s t σ a hb hcd hHT hph' hσ hpa.1 hpa.2.1 hpa.2.2.1 hpa.2.2.2
  have hrv := hP n F H χ ψ L s t σ a hb hcd hHT hph' hσ hpa.1 hpa.2.1 hpa.2.2.1 hpa.2.2.2 hz2 hi1 hM2 p₂ q₂ c0 ev hev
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
