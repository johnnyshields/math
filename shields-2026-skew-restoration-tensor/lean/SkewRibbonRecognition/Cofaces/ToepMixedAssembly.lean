-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedAssembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedAssembly.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedFinalLine
import SkewRibbonRecognition.Cofaces.ToepMixedBlockHyps
import SkewRibbonRecognition.Cofaces.ToepMixedRemainder
import SkewRibbonRecognition.Cofaces.ToepMixedConv
import SkewRibbonRecognition.Cofaces.ToepMixedColumn
import SkewRibbonRecognition.Cofaces.ToepMixedLam
import SkewRibbonRecognition.Cofaces.ToepMixedPrivateZ
import SkewRibbonRecognition.Completion.ActiveInterface

/-!
# The private children of an active mixed pair from the weight-line premise

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`, `ph:vanishing`,
`ph:two-copy-equation`.  With the weight-line premise for the active row and the vanishing of the
remainder, the active pair gives the equal children of `Z`.

* `mixed_remainder_data`: the remainder of an active row is a ratio of polynomials with
  denominator one at every point.
* `mixedPrivateChildrenZ_of_line`, `mixedPrivateChildrenA_of_line`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem mixed_b2_monomial_landing (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hM3 : 3 ≤ L.M)
    (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - L.δ) (o : OutIn L)
    (hAconst : ∀ j, partialField (clockG L s) (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 o)) = 0)
    (ρ w₂ w₁ : ℕ) (hρ : (ρ : ℤ) = (s : ℤ) - t) (hw₂pos : 0 < w₂) (hw₁pos : 0 < w₁)
    (hw₂ : (w₂ : ℤ) = s - ((inPos L o : ℤ) - L.δ) + L.μ.period.toNat * 2)
    (hw₁ : (w₁ : ℤ) = (L.μ.period.toNat : ℤ) + t - (inPos L o : ℤ) + L.δ) :
    (∃ (c : ℚ) (m : ℕ), 0 < m ∧ fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 2 o =
        (c : CoordField (FineCoords L)) * coordElt (clockG L s) ^ m) ∧
    (∃ (c : ℚ) (m : ℕ), 0 < m ∧
      partialField (clockG L s) (fineMixedF L t L.μ.period.toNat L.δ
          (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 1 o) =
        (c : CoordField (FineCoords L)) * coordElt (clockG L s) ^ m) := by
  obtain ⟨hs, -, hl, hD, -, -⟩ := mixed_private_hyps hc hph σ hσ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  exact mixed_b2_monomial hl hD hin (mixed_lowP_mate hc hph) (mixed_lowG_mate hc hph) σ hσ hs
    (by omega)
    (fun o j => fineMixed_outside_zero_of_block hb hcurE hc hph σ hσ (m := 2) le_rfl
      (by omega) o j)
    (fun o j => fineMixed_outside_zero_of_block hb hcurE hc hph σ hσ (m := 3) (by omega)
      (by omega) o j)
    o hAconst ρ w₂ w₁ hρ hw₂pos hw₁pos hw₂ hw₁

theorem mixed_remainder_data (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - L.δ)
    (go : OutsideG L.μ.E L.μ.width) (hdr : (go.val : ℤ) - L.δ < L.μ.period)
    (hAconst : ∀ j, partialField (clockG L s) (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr go))) = 0) :
    ∃ p₂ q₂ : CoordPoly L, q₂ ≠ 0 ∧
      fineMap L (fineMixedF L t L.μ.period.toNat L.δ
          (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 2 (.inr go)) -
        fineMap L (partialField (clockG L s)
          (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
            (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr go))) *
          PowerSeries.coeff 1 (returnedTail L) =
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) p₂ /
          algebraMap (CoordPoly L) (CoordField (LandingCoords L)) q₂ ∧
      ∀ {K : Type*} [Field K] [CharZero K] (ev : CoordPoly L →+* K), ev q₂ = 1 := by
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  obtain ⟨hr1, -⟩ := period_span L.legal
  have hM3 : 3 ≤ L.M := L.span_ge
  have hgo : (0 : ℤ) ≤ go.val := by
    have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp go.property).1).1; omega
  have hpos : ((inPos L (Sum.inr go) : ℕ) : ℤ) = go.val := by
    simp only [inPos, Sum.elim_inr]; exact Int.toNat_of_nonneg hgo
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨⟨c₂, m₂, -, h₂⟩, ⟨c₁, m₁, -, h₁⟩⟩ := mixed_b2_monomial_landing hb hcurE hc hph hM3 σ hσ
    hin (Sum.inr go) hAconst (s - t) (s + (L.μ.period.toNat * 2 - (go.val - L.δ)).toNat)
    ((L.μ.period.toNat : ℤ) + t - go.val + L.δ).toNat (by omega)
    (by omega) (by omega) (by rw [hpos]; omega) (by rw [hpos]; omega)
  obtain ⟨p₂, q₂, hq, hr, hev⟩ := mixed_remainder_monomial (by omega) (clockG L s) _ _ c₂ c₁ m₂ m₁
    h₂ h₁
  exact ⟨p₂, q₂, hq, hr, hev⟩

/-- **The weight-line premise at every active row.**  Every row of an active pair of a case-(d)
mark satisfies `MixedRowOnLine` (`ph:matrix-powers`, the exclusion of nonconstant clock powers). -/
def MixedRowsOnLine : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℕ)
    (σ : Fin (landingRows L).card) (a b : OutsideG L.μ.E L.μ.width),
    BranchCtx n F H χ ψ L → L.μ.case = .d → L.μ.HasPhases (s : ℤ) (t : ℤ) →
    listOf (landingColsMix L s t) (landingRows L).card σ = s →
    firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr a) (.inr b) ≠ 0 →
    MixedRowOnLine L s t σ (Sum.inr a)

/-- **The vanishing of the remainder at every point of an active row** (`ph:vanishing`): at a
point of the amplified chart, the clock remainder of the second response equals the coface term of
`Z`. -/
def MixedRemaindersVanish : Prop :=
  ∀ (L : LandingData) (s t : ℕ) (hM2 : 2 ≤ L.M) (σ : Fin (landingRows L).card)
    (go : OutsideG L.μ.E L.μ.width) (p₂ q₂ : CoordPoly L)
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

/-- **`MixedPrivateChildrenZ` from the weight-line and remainder premises.** -/
theorem mixedPrivateChildrenZ_of_line
    (hCur : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → CurrentEq L)
    (hRow : MixedRowsOnLine) (hRem : MixedRemaindersVanish) : MixedPrivateChildrenZ := by
  intro n F H χ ψ L s t j k hb hcd hw hact hph hjk hAct hpr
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
  have hrv := hRem L s t hM2 σ a p₂ q₂ c0 ev hev hG0 hlet hevq hrem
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
  exact ⟨h', k', b', S, T, zPacket_of_children (by omega) L.μ.period.toNat hrz h' k' b' S T
    ⟨hvh, hhr, hbL, by omega, hvk', hkh, rest⟩⟩

/-- **The private children of an active mixed pair, conditional on the weight line and the
vanishing of the remainder.**  Besides `CurrentEq`, the premises are `MixedRowsOnLine`
(`ph:matrix-powers`) and `MixedRemaindersVanish` (`ph:vanishing`). -/
theorem mixedPrivateChildrenA_of_line
    (hCur : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → CurrentEq L)
    (hRow : MixedRowsOnLine) (hRem : MixedRemaindersVanish) : MixedPrivateChildrenA :=
  mixedPrivateChildrenA_of_Z (mixedPrivateChildrenZ_of_line hCur hRow hRem)

end SkewRibbonRecognition
