-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedCoface.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedCoface.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedCoface.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedCollapse
import SkewRibbonRecognition.Cofaces.ToepMixedLink

/-!
# The coface equation of an active mixed pair on the profile of `Z`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response` (`ph:CF0`): with the
remainder of the second response vanishing, the numerator coefficient of the rotated profile of `Z`
at `2r + v - d` is proportional to the coframe coordinate `G_{jk}` of `Z` at the active column:
`-ℓ_v(0) Q_Z(2r+v-d) = a_{g_k} γ G_{jk}`, `γ ≠ 0`.

* `mixed_cofaceP_eq_cofaceG`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison

variable {L : LandingData} {s t : ℕ}

attribute [local instance] Classical.propDecidable

theorem mixed_cofaceP_eq_cofaceG (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hM2 : 2 ≤ L.M)
    (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (go : OutsideG L.μ.E L.μ.width)
    (hi : (L.μ.width : ℤ) < (go.val : ℤ) - L.δ) (hdr : (go.val : ℤ) - L.δ < L.μ.period)
    (a : OutIn L → ℚ)
    (hA : ∀ j, fineMap L (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr go))) =
          (a j : CoordField (LandingCoords L)))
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
    (gk : OutsideG L.μ.E L.μ.width)
    (hunique : ∀ j, j ≠ (Sum.inr gk : OutIn L) → a j = 0)
    (hgk : (gk.val : ℤ) < L.μ.period)
    {n : ℕ} {P : Profile n} (hP : cellProfile (twoCopy L.μ) = ⟨n, P⟩) (jk : Fin n)
    (hjk : properCols P jk = (L.μ.period.toNat : ℤ) + gk.val) :
    ∃ γ : FractionRing Lambda, γ ≠ 0 ∧ ((γ = 1 ∧ (t : ℤ) = 0) ∨ ((t : ℤ) ≠ 0 ∧ γ = g 0)) ∧
      mixedEllAt (pointAlphabetW L (ampEmbed L hM2 c0) s t) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ L.μ.width 0 ≠ 0 ∧
      -(mixedEllAt (pointAlphabetW L (ampEmbed L hM2 c0) s t) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ L.μ.width 0) *
        cofaceP P.rotate (2 * L.μ.period + L.μ.width - ((go.val : ℤ) - L.δ)) =
      (a (Sum.inr gk) : FractionRing Lambda) * γ * cofaceG P jk := by
  obtain ⟨hη, hrel⟩ := mixed_active_relation hc hph hM2 σ hσ go hi hdr a hA p₂ q₂ hq₂ hrem c0 ev
    hev hG0 hlet hD hevq
  rw [active_sum_collapse hM2 a gk hunique c0 g hwave] at hrel
  unfold MixedRemainderVanishes at hrv
  have hrv' : ev p₂ / ev q₂ - (∑ x ∈ mixRows L.μ, toeplitzW
      (mixedEllAt (pointAlphabetW L (ampEmbed L hM2 c0) s t) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ) L.μ.period x * hΛ (x - (t : ℤ))) *
      LamPort.cofaceZΛ (cellProfile (twoCopy L.μ)).2 (t : ℤ) ((go.val : ℤ) - L.δ) = 0 :=
    sub_eq_zero.mpr hrv
  rw [hrv', add_zero] at hrel
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hgo : (L.μ.width : ℤ) < gk.val := (Finset.mem_Ioo.mp (Finset.mem_filter.mp gk.property).1).1
  obtain ⟨γ, hγ, hγc, hGγ⟩ := Z_cofaceG_wave L.legal hc hph hP g hg0 hrow hgz
    ((L.μ.period.toNat : ℤ) + gk.val) (by omega) (by omega) jk hjk
  refine ⟨γ, hγ, hγc, hη, ?_⟩
  have hkey : ∀ (Q : AnyProfile) (Y : FractionRing Lambda), Q = ⟨n, P⟩ →
      -(mixedEllAt (pointAlphabetW L (ampEmbed L hM2 c0) s t) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ L.μ.width 0) *
        cofaceP Q.2.rotate (2 * L.μ.period + L.μ.width - ((go.val : ℤ) - L.δ)) = Y →
      -(mixedEllAt (pointAlphabetW L (ampEmbed L hM2 c0) s t) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ L.μ.width 0) *
        cofaceP P.rotate (2 * L.μ.period + L.μ.width - ((go.val : ℤ) - L.δ)) = Y := by
    rintro Q Y rfl h; exact h
  refine (hkey _ _ hP hrel).trans ?_
  rw [← hGγ]; ring

end SkewRibbonRecognition
