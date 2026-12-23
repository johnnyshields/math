-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedFinalLine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedFinalLine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedFinalLine.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedCleared
import SkewRibbonRecognition.Cofaces.ToepMixedUnique

/-!
# The input of `cleared_children` from the weight-line premise

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`, `ph:vanishing`: at a
branch context with `CurrentEq`, one premise on the active row, `MixedRowOnLine` (every nonzero
entry lies on the weight line, i.e. the exclusion of nonconstant clock powers), gives the
rationality and clock-freeness of the row, its single entry at the partner `g_k`, and with the
remainder `MixedRemainderVanishes` the hypothesis `h` of `cleared_children` on the profile of `Z`.

* `mixed_cleared_input_of_line`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison

variable {L : LandingData} {s t : ℕ}

attribute [local instance] Classical.propDecidable

theorem mixed_cleared_input_of_line {nb : ℕ} {F H : Diagram} {χ ψ : Chart}
    (hb : BranchCtx nb F H χ ψ L) (hcurE : CurrentEq L) (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hM2 : 2 ≤ L.M)
    (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (gk : OutsideG L.μ.E L.μ.width)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - L.δ)
    (go : OutsideG L.μ.E L.μ.width)
    (hOL : MixedRowOnLine L s t σ (Sum.inr go))
    (hkline : (gk.val : ℤ) = s + L.μ.period.toNat + L.δ + t - go.val)
    (hent : partialField (inFine L (Sum.inr gk))
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr go)) ≠ 0)
    (hi : (L.μ.width : ℤ) < (go.val : ℤ) - L.δ) (hdr : (go.val : ℤ) - L.δ < L.μ.period)
    (p₂ q₂ : CoordPoly L) (hq₂ : q₂ ≠ 0)
    (hrem : fineMap L (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 2 (.inr go)) -
      fineMap L (partialField (clockG L s)
        (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr go))) *
        PowerSeries.coeff 1 (returnedTail L) =
      algebraMap (CoordPoly L) (CoordField (LandingCoords L)) p₂ /
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) q₂)
    (c0 : AmpCoords L.μ 2 → FractionRing Lambda) (ev : CoordPoly L →+* FractionRing Lambda)
    (hev : ∀ i, ev (MvPolynomial.X i) = ampEmbed L hM2 c0 i)
    (hG0 : (ampGcm L.μ 2 c0 s t).coeff 0 ≠ 0)
    (hlet : ∀ m : ℕ, (m : ℤ) ≤ 2 * L.μ.period + L.μ.width →
      PowerSeries.coeff m ((ampPcm L.μ 2 c0 s : PowerSeries (FractionRing Lambda)) *
        (ampGcm L.μ 2 c0 s t : PowerSeries (FractionRing Lambda))⁻¹) = hΛ m)
    (hD : (Matrix.of fun b c => pointAlphabetW L (ampEmbed L hM2 c0) s t
      (listOf (landingRows L) (landingRows L).card b -
        listOf (landingColsMix L s t) (landingRows L).card c)).det ≠ 0)
    (hevq : ev q₂ ≠ 0)
    (hrv : MixedRemainderVanishes L.μ t ((go.val : ℤ) - L.δ)
      (toeplitzW (mixedEllAt (pointAlphabetW L (ampEmbed L hM2 c0) s t) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ) L.μ.period)
      (ev p₂ / ev q₂))
    (g : ℤ → FractionRing Lambda) (hg0 : ∀ y, y ∉ mixCols L.μ (s : ℤ) (t : ℤ) → g y = 0)
    (hrow : ∀ x ∈ mixRows L.μ, hΛ (x - t) + ∑ y ∈ mixCols L.μ (s : ℤ) (t : ℤ),
      g y * hΛ (x - y) = 0)
    (hgz : (t : ℤ) ≠ 0 → g 0 ≠ 0)
    (hwave : ∀ o : OutsideG L.μ.E L.μ.width,
      c0 (.inr (.inl (⟨1, by omega⟩, .inr o))) = g ((L.μ.period.toNat : ℤ) + o.val))
    (hgk : (gk.val : ℤ) < L.μ.period)
    {n : ℕ} {P : Profile n} (hP : cellProfile (twoCopy L.μ) = ⟨n, P⟩) (jk : Fin n)
    (hjk : properCols P jk = (L.μ.period.toNat : ℤ) + gk.val)  :
    ∃ (ξ c : ℚ) (NW DW : Diagram), ξ ≠ 0 ∧ IsSkew NW ∧ IsSkew DW ∧
      (∀ C ∈ edgeComponents NW, (span C : ℤ) < L.μ.width) ∧
      (∀ C ∈ edgeComponents DW, (span C : ℤ) < L.μ.width) ∧
      0 < 2 * L.μ.period + L.μ.width - ((go.val : ℤ) - L.δ) ∧
      2 * L.μ.period + L.μ.width - ((go.val : ℤ) - L.δ) < P.xi 0 ∧
      (∀ j, P.zeta j ≠ P.xi 0 - (2 * L.μ.period + L.μ.width - ((go.val : ℤ) - L.δ))) ∧
      (L.μ.width : ℤ) < 2 * L.μ.period + L.μ.width - ((go.val : ℤ) - L.δ) ∧
      (L.μ.width : ℤ) < properCols P jk ∧
      cofaceP P.rotate (2 * L.μ.period + L.μ.width - ((go.val : ℤ) - L.δ)) *
        ((ξ : FractionRing Lambda) * algebraMap Lambda (FractionRing Lambda) (cellSchur NW) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur DW)) =
      (c : FractionRing Lambda) * cofaceG P jk := by
  classical
  obtain ⟨a, hA, -⟩ := mixed_row_data hb hcurE hc hph σ hσ hin (Sum.inr go) hOL
  have hinj : Function.Injective (fineMap L) := (fineMap L).injective
  have hline : ∀ g' : OutsideG L.μ.E L.μ.width, a (Sum.inr g') ≠ 0 →
      (go.val : ℤ) + g'.val = s + L.μ.period.toNat + L.δ + t := by
    intro g' hg'
    have hne : partialField (inFine L (Sum.inr g'))
        (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr go)) ≠ 0 := by
      intro h0
      apply hg'
      have := hA (Sum.inr g')
      rw [h0, map_zero] at this
      haveI hcz := charZero_coordField (LandingCoords L)
      exact_mod_cast this.symm
    have := hOL _ hne
    simp only [inPos, Sum.elim_inr] at this
    have hg1 : (((go.val.toNat : ℕ) : ℤ)) = go.val := Int.toNat_of_nonneg (by
      have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp go.property).1).1; omega)
    have hg2 : (((g'.val.toNat : ℕ) : ℤ)) = g'.val := Int.toNat_of_nonneg (by
      have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g'.property).1).1; omega)
    omega
  have hunique := mixed_row_unique hb hcurE hc hph σ hσ hin go gk
    (s + L.μ.period.toNat + L.δ + t) a hA hkline hline
  have hanz : a (Sum.inr gk) ≠ 0 := by
    intro h0
    apply hent
    apply hinj
    have := hA (Sum.inr gk)
    rw [h0] at this
    simpa using this
  exact mixed_cleared_input hc hph hM2 σ hσ go hi hdr a hA p₂ q₂ hq₂ hrem c0 ev hev hG0 hlet hD hevq
    hrv g hg0 hrow hgz hwave gk hunique hgk hP jk hjk hanz

end SkewRibbonRecognition
