-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedActive.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedActive.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedActive.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedFinal
import SkewRibbonRecognition.Cofaces.ToepLamKernel

/-!
# The coface equation of an active mixed pair

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response` and
`ph:two-copy-equation`: at the landing point of a horizon-two amplified point, the second response
of a mixed denominator input is `-ℓ_v(0) Q_Z + R Z`, with `Q_Z` the numerator coefficient of the
rotated profile of the two-copy diagram `Z`; it also equals the `ϑ`-remainder plus the active row
read against the wave coordinates.  The two agree up to the named hypothesis
an explicit remainder term `b₂ = P(ev)/Q(ev) - R Z`, which is not assumed to vanish.

* `nativeRows_eq_ord`, `nativeCols_eq_ord`: the native sets are the ordinary sets of `Z`.
* `mixed_active_relation`: `-ℓ_v(0) Q_Z(2r+v-d) = ∑_j a_j c_{wave j} + b₂`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison Finset

/-- **The vanishing of the second-response remainder of an active pair (interface).**  The `ϑ`-remainder `b₂` of the
second response at a point equals the clock residual term of the coface decomposition of `Z`.
This is the conclusion of the stationary vanishing of the supplied second response, not an input:
it is proved from the cutoff equations (`stationary_vanishing`) and is never a hypothesis of the
final theorem. -/
def MixedRemainderVanishes (ω : MarkedInner) (t d : ℤ) (W : ℤ → FractionRing Lambda)
    (b₂ : FractionRing Lambda) : Prop :=
  b₂ = (∑ x ∈ mixRows ω, W x * hΛ (x - t)) * LamPort.cofaceZΛ (cellProfile (twoCopy ω)).2 t d

section Sets

variable {ω : MarkedInner}

theorem nativeRows_eq_ord (hl : ω.IsLegal) :
    nativeRows ω = ordBp ω ∪ ordBm ω := by
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hvr : (ω.width : ℤ) < ω.period := by
    have := hl.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  have hJ : IsConnectedSkew ω.E := hl.1.1
  ext x
  unfold nativeRows
  rw [Finset.mem_filter, mem_betaX_iff_Xw hJ, Finset.mem_union, mem_ordBp, mem_ordBm]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    by_cases hx : x ≤ ω.width
    · exact Or.inl ⟨⟨h1, hx⟩, h3⟩
    · exact Or.inr ⟨⟨by omega, h4⟩, h3⟩
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · exact ⟨⟨h1, by omega, h3⟩, by omega⟩
    · exact ⟨⟨by omega, by omega, h3⟩, h2⟩

theorem nativeCols_eq_ord (hl : ω.IsLegal) (t : ℤ) (ht : t ≤ ω.width) :
    nativeCols ω t = ordCp ω t ∪ ordCm ω := by
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hvr : (ω.width : ℤ) < ω.period := by
    have := hl.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  have hJ : IsConnectedSkew ω.E := hl.1.1
  ext x
  unfold nativeCols
  rw [Finset.mem_erase, Finset.mem_filter, mem_betaY_iff_Yw hJ, Finset.mem_union, mem_ordCp,
    mem_ordCm]
  constructor
  · rintro ⟨hxt, ⟨h1, h2, h3⟩, h4⟩
    by_cases hx : x ≤ ω.width
    · exact Or.inl ⟨⟨h1, hx⟩, h3, hxt⟩
    · exact Or.inr ⟨⟨by omega, h4⟩, h3⟩
  · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · exact ⟨h4, ⟨h1, by omega, h3⟩, by omega⟩
    · refine ⟨?_, ⟨by omega, by omega, h3⟩, h2⟩
      omega

end Sets

section Active

variable {L : LandingData} {s t : ℕ}

attribute [local instance] Classical.propDecidable

theorem mixed_active_relation (hc : L.μ.case = .d)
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
    (hevq : ev q₂ ≠ 0) :
    mixedEllAt (pointAlphabetW L (ampEmbed L hM2 c0) s t) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ L.μ.width 0 ≠ 0 ∧
      -(mixedEllAt (pointAlphabetW L (ampEmbed L hM2 c0) s t) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ L.μ.width 0) *
        cofaceP (cellProfile (twoCopy L.μ)).2.rotate
          (2 * L.μ.period + L.μ.width - ((go.val : ℤ) - L.δ)) =
      ∑ j, (a j : FractionRing Lambda) *
        ampEmbed L hM2 c0 (.inr (.inl (⟨L.M - 1, by omega⟩, j))) +
      (ev p₂ / ev q₂ -
        (∑ x ∈ mixRows L.μ, toeplitzW (mixedEllAt (pointAlphabetW L (ampEmbed L hM2 c0) s t)
          L.μ.period.toNat (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ) L.μ.period x *
            hΛ (x - (t : ℤ))) *
          LamPort.cofaceZΛ (cellProfile (twoCopy L.μ)).2 (t : ℤ) ((go.val : ℤ) - L.δ)) := by
  classical
  set cZ := ampEmbed L hM2 c0 with hcZ
  set h := pointAlphabetW L cZ s t with hh
  set B₀ := listOf (landingRows L) (landingRows L).card with hB₀
  set C₀ := listOf (landingColsMix L s t) (landingRows L).card with hC₀
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hvr : (L.μ.width : ℤ) < L.μ.period := by
    have := hl.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hneg : ∀ m, m < 0 → h m = 0 := fun m hm => by
    simp only [hh, pointAlphabetW]; rw [if_pos hm]
  have hag : ∀ m, m ≤ 2 * L.μ.period + L.μ.width → h m = hΛ m := by
    intro m hm
    rw [hh, hcZ, pointAlphabetW_ampEmbed_mixed hc hM2]
    by_cases hm0 : m < 0
    · rw [if_pos hm0, hΛ_of_neg hm0]
    · rw [if_neg hm0]
      obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hm0)
      simpa using hlet m' hm
  obtain ⟨hρi, hκi, hρ, hκ⟩ := LamPort.landing_listing_facts hc hph
  simp only [Int.toNat_natCast] at hρi hκi hρ hκ
  have hBr : Finset.univ.image B₀ = ordBp L.μ ∪ ordBm L.μ := by
    ext y
    rw [← nativeRows_eq_ord hl, hρ y]
    simp [hB₀]
  have hCr : Finset.univ.image C₀ = ordCp L.μ (t : ℤ) ∪ ordCm L.μ := by
    ext y
    rw [← nativeCols_eq_ord hl (t : ℤ) (by omega), hκ y]
    simp [hC₀]
  obtain ⟨-, -, -, -, hlo, hσlow⟩ := mixed_private_hyps hc hph σ hσ
  simp only [← hB₀, ← hC₀] at hlo hσlow
  have hdet : (jtG h B₀ C₀).det ≠ 0 := hD
  have hpriv : ∀ b ∈ ordBm L.μ, mixedEllAt h L.μ.period.toNat B₀ C₀ σ b 0 = 0 := by
    intro b hbm
    have hbi : b ∈ Finset.univ.image B₀ := by rw [hBr]; exact Finset.mem_union_right _ hbm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hbi
    have hv : (L.μ.width : ℤ) < B₀ i := (mem_ordBm.mp hbm).1.1
    rw [mixedEllAt_listed h _ B₀ C₀ σ hρi]
    refine mixedEll_coeff_zero_private h L.μ.period.toNat B₀ C₀ (fun b => B₀ b ≤ L.μ.width)
      (fun b c hb hc' => hneg _ ?_) hdet σ hσlow i (by omega)
    have := (hlo c).not.mp hc'
    omega
  -- the top coefficient of the row
  have hη : mixedEllAt h L.μ.period.toNat B₀ C₀ σ L.μ.width 0 ≠ 0 := by
    obtain ⟨β, hβ, -⟩ := LamPort.native_top_row hl hc hph B₀ C₀ hρi hκi hρ hκ
    have hhh : ∀ n : ℤ, n ≤ (span L.μ.E : ℤ) → h n = hΛ n := fun n hn => hag n (by omega)
    obtain ⟨-, htop⟩ := LamPort.leftRow_top hc hph B₀ C₀ hρi hκi hρ hκ h hhh hσ hβ
    have e1 := LamPort.leftRow_top hc hph B₀ C₀ hρi hκi hρ hκ h hhh hσ hβ
    rw [← hβ, mixedEllAt_listed h _ B₀ C₀ σ hρi,
      mixedEll_coeff_zero h L.μ.period.toNat B₀ C₀ σ β hdet,
      LamPort.jtG_h_eq hc hph B₀ C₀ hρi hκi hρ hκ h hhh hσ]
    rw [← e1.1]; exact htop
  refine ⟨hη, ?_⟩
  have hgo : (L.μ.width : ℤ) < go.val := (Finset.mem_Ioo.mp (Finset.mem_filter.mp go.property).1).1
  have hjv : ((inPos L (Sum.inr go : OutIn L) : ℕ) : ℤ) = go.val := by
    simp only [inPos, Sum.elim_inr]
    exact Int.toNat_of_nonneg (by omega)
  have hsecond := mixed_second_response_point hc hph hM2 σ hσ (Sum.inr go)
    (by rw [hjv]; exact hi) a hA p₂ q₂ hq₂ hrem c0 ev hev hG0 hD hevq
  have hcoef := coeffZ_two_mixedFG_eq_toeplitz h hvr B₀ C₀ σ hρi hBr hpriv L.δ
    ((inPos L (Sum.inr go : OutIn L) : ℕ) : ℤ)
  have hkind : mixedKindF (inKind L (Sum.inr go : OutIn L)) h L.μ.period.toNat B₀ C₀ σ L.δ
      (inPos L (Sum.inr go : OutIn L)) = mixedFG h L.μ.period.toNat B₀ C₀ σ L.δ
        ((inPos L (Sum.inr go : OutIn L) : ℕ) : ℤ) := by
    simp [mixedKindF, inKind]
  rw [hkind, hcoef, hjv, toeplitzRows_eq_mixRows hl hc hph] at hsecond
  have hxb : ∀ x ∈ mixRows L.μ, x ≤ 2 * L.μ.period + L.μ.width := fun x hx => by
    have hZc : IsConnectedSkew (twoCopy L.μ) := hl.isConnectedSkew_compose row2_connected
    rw [← betaX_twoCopy_d_eq hl hc hph] at hx
    have := ((mem_betaX_iff_Xw hZc x).mp hx).2.1
    rw [span_twoCopy hl] at this
    omega
  have hconv : ∑ x ∈ mixRows L.μ, toeplitzW (mixedEllAt h L.μ.period.toNat B₀ C₀ σ) L.μ.period x *
      h (x - ((go.val : ℤ) - L.δ)) =
      ∑ x ∈ mixRows L.μ, toeplitzW (mixedEllAt h L.μ.period.toNat B₀ C₀ σ) L.μ.period x *
      hΛ (x - ((go.val : ℤ) - L.δ)) :=
    Finset.sum_congr rfl fun x hx => by
      rw [hag (x - ((go.val : ℤ) - L.δ)) (by have := hxb x hx; omega)]
  rw [hconv] at hsecond
  have hdec := mixed_toep_decomp_h hl hc hph h hneg hag B₀ C₀ σ hρi hκi hBr hCr hσ hlo hσlow hdet hη
    ((go.val : ℤ) - L.δ) (by omega) (by omega)
  rw [hdec] at hsecond
  linear_combination hsecond

end Active

end SkewRibbonRecognition
