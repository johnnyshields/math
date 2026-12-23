-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedCleared.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedCleared.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedCleared.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedCoface
import SkewRibbonRecognition.Cofaces.MixedEllEta
import SkewRibbonRecognition.Cofaces.ToepLowBlockGJ
import SkewRibbonRecognition.Cofaces.ThetaPointCofaceP
import SkewRibbonRecognition.Cofaces.MixedNormalization

/-!
# The coface equation of an active mixed pair in the shape consumed by `cleared_children`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response` (`ph:CF0`) on the
two-copy diagram: with the remainder of the second response vanishing, the numerator coefficient of
the rotated profile of `Z` at `2r + v - d` times `ξ N_W / D_W` is a nonzero rational multiple of the
coframe coordinate `G_{jk}`.

* `mixedEll_top_eq_eta`: `ℓ_v(0)` at the point is `mixedEta`.
* `mixed_cleared_shape`: the hypothesis `h` of `cleared_children`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison

variable {L : LandingData} {s t : ℕ}

attribute [local instance] Classical.propDecidable

/-- **`ℓ_v(0) = η` at a good point**: the top coefficient of the left row of the baseline of the
point alphabet is the normalizer `mixedEta`. -/
theorem mixedEll_top_eq_eta (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hM2 : 2 ≤ L.M)
    (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    {K : Type*} [Field K] (c0 : AmpCoords L.μ 2 → FractionRing Lambda)
    (hlet : ∀ m : ℕ, (m : ℤ) ≤ 2 * L.μ.period + L.μ.width →
      PowerSeries.coeff m ((ampPcm L.μ 2 c0 s : PowerSeries (FractionRing Lambda)) *
        (ampGcm L.μ 2 c0 s t : PowerSeries (FractionRing Lambda))⁻¹) = hΛ m)
    (hD : (Matrix.of fun b c => pointAlphabetW L (ampEmbed L hM2 c0) s t
      (listOf (landingRows L) (landingRows L).card b -
        listOf (landingColsMix L s t) (landingRows L).card c)).det ≠ 0) :
    mixedEllAt (pointAlphabetW L (ampEmbed L hM2 c0) s t) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ L.μ.width 0 =
      mixedEta L.μ (s : ℤ) (t : ℤ) := by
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
  have hXv : Xw L.μ.E (L.μ.width : ℤ) = 1 := by
    rw [← mixed_Xw_high hl hc hph (x := (L.μ.width : ℤ)) (by omega) le_rfl,
      show (L.μ.period + L.μ.width : ℤ) = (span L.μ.E : ℤ) by omega,
      Xw_span (P := L.μ.E) (by omega)]
  have hvB : (L.μ.width : ℤ) ∈ ordBp L.μ := mem_ordBp.mpr ⟨⟨by omega, le_rfl⟩, hXv⟩
  exact mixedEllZero_eq_mixedEta h hneg hag hvr B₀ C₀ σ hρi hκi hBr hCr hσ hlo hσlow hD hvB

theorem mixed_cleared_shape (hc : L.μ.case = .d)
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
    (hjk : properCols P jk = (L.μ.period.toNat : ℤ) + gk.val) 
    (hanz : a (Sum.inr gk) ≠ 0) :
    ∃ (ξ c : ℚ) (NW DW : Diagram), ξ ≠ 0 ∧ c ≠ 0 ∧ IsSkew NW ∧ IsSkew DW ∧
      (∀ C ∈ edgeComponents NW, (span C : ℤ) < L.μ.width) ∧
      (∀ C ∈ edgeComponents DW, (span C : ℤ) < L.μ.width) ∧
      cofaceP P.rotate (2 * L.μ.period + L.μ.width - ((go.val : ℤ) - L.δ)) *
        ((ξ : FractionRing Lambda) * algebraMap Lambda (FractionRing Lambda) (cellSchur NW) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur DW)) =
      (c : FractionRing Lambda) * cofaceG P jk := by
  have hν : (t : ℤ) ≠ 0 → ∃ ν : ℚ, ν ≠ 0 ∧
      g 0 * mixedGt L.μ.E (t : ℤ) = (ν : FractionRing Lambda) := by
    intro ht
    have htY : (t : ℤ) ∈ betaY (twoCopy L.μ) := by
      rw [betaY_twoCopy_d_eq L.legal hc hph]; exact Finset.mem_insert_self _ _
    obtain ⟨i, hi⟩ := (mem_betaY_profile hP (t : ℤ)).mp htY
    rcases Fin.eq_castSucc_or_eq_last i with ⟨jt, rfl⟩ | rfl
    · have hjt : properCols P jt = (t : ℤ) := hi
      refine ⟨1, one_ne_zero, ?_⟩
      rw [mixedGt_eq_cofaceG_Z L.legal hc hph hP jt hjt, mul_comm, Z_cofaceG_t L.legal hc hph hP g hg0 hrow ht jt hjt]
      simp
    · rw [Profile.zeta_last] at hi
      exact absurd hi.symm ht
  obtain ⟨γ, hγ, hγc, hη, hrel⟩ := mixed_cofaceP_eq_cofaceG hc hph hM2 σ hσ go hi hdr a hA p₂ q₂
    hq₂ hrem c0 ev hev hG0 hlet hD hevq hrv g hg0 hrow hgz hwave gk hunique hgk hP jk hjk
  rw [mixedEll_top_eq_eta hc hph hM2 σ hσ (K := FractionRing Lambda) c0 hlet hD] at hrel hη
  obtain ⟨ξ, NW, DW, hξ, hNW, hDW, hNWs, hDWs, hgt, hegt⟩ := mixed_eta_gt (μ := L.μ) L.legal hc hph
  -- γ · g_t is a nonzero rational
  have hγg : ∃ ν : ℚ, ν ≠ 0 ∧ γ * mixedGt L.μ.E (t : ℤ) = (ν : FractionRing Lambda) := by
    rcases hγc with ⟨rfl, ht0⟩ | ⟨ht0, rfl⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      have : mixedGt L.μ.E (t : ℤ) = 1 := by
        rw [ht0]
        unfold mixedGt
        rw [dif_neg]
        rintro ⟨j, hj⟩
        have := zeta_castSucc_ne_zero (cellProfile L.μ.E).2 j
        exact this (by rw [← hj]; rfl)
      simp [this]
    · exact hν ht0
  obtain ⟨ν, hν0, hγν⟩ := hγg
  have hξ0 : ξ ≠ 0 := by rcases hξ with rfl | rfl <;> norm_num
  refine ⟨-ξ, (a (Sum.inr gk)) * ν, NW, DW, neg_ne_zero.mpr hξ0, mul_ne_zero hanz hν0, hNW, hDW,
    hNWs, hDWs, ?_⟩
  have hmul := congrArg (· * mixedGt L.μ.E (t : ℤ)) hrel
  push_cast
  calc _ = -((mixedEta L.μ (s : ℤ) (t : ℤ) * mixedGt L.μ.E (t : ℤ)) *
        cofaceP P.rotate (2 * L.μ.period + L.μ.width - ((go.val : ℤ) - L.δ))) := by
        rw [hegt]; ring
    _ = _ := by
        linear_combination hmul + (a (Sum.inr gk) : FractionRing Lambda) * cofaceG P jk * hγν


theorem mixed_cleared_input (hc : L.μ.case = .d)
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
    (hjk : properCols P jk = (L.μ.period.toNat : ℤ) + gk.val) 
    (hanz : a (Sum.inr gk) ≠ 0) :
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
  obtain ⟨ξ, c, NW, DW, hξ, hc0, hNW, hDW, hNWs, hDWs, hh⟩ := mixed_cleared_shape hc hph hM2 σ hσ
    go hi hdr a hA p₂ q₂ hq₂ hrem c0 ev hev hG0 hlet hD hevq hrv g hg0 hrow hgz hwave gk hunique hgk
    hP jk hjk hanz
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hgo : (L.μ.width : ℤ) < gk.val := (Finset.mem_Ioo.mp (Finset.mem_filter.mp gk.property).1).1
  have hN0 : P.xi 0 = 2 * L.μ.period + L.μ.width := by
    have hZ : IsConnectedSkew (twoCopy L.μ) := L.legal.isConnectedSkew_compose row2_connected
    have key : ∀ Q : AnyProfile, Q = ⟨n, P⟩ → (span (twoCopy L.μ) : ℤ) = Q.2.xi 0 →
        (span (twoCopy L.μ) : ℤ) = P.xi 0 := by
      rintro Q rfl h; exact h
    rw [← key _ hP (span_eq_xi_zero hZ)]
    exact span_twoCopy L.legal
  have hQne : cofaceP P.rotate (2 * L.μ.period + L.μ.width - ((go.val : ℤ) - L.δ)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hh
    exact mul_ne_zero (by exact_mod_cast hc0) (cofaceG_ne_zero P jk) hh.symm
  have hd0 : 0 < (go.val : ℤ) - L.δ := by omega
  refine ⟨ξ, c, NW, DW, hξ, hNW, hDW, hNWs, hDWs, by omega, by omega, ?_, by omega, ?_, hh⟩
  · intro j hj
    apply hQne
    rw [hN0] at hj
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · have := cofaceP_row_zero P.rotate j'.rev
      rw [Profile.xi_rotate] at this
      rw [← this]
      congr 1
      rw [Fin.rev_succ, Fin.rev_rev, hj, hN0]
      omega
    · rw [Profile.zeta_last] at hj; omega
  · rw [hjk]; omega

end SkewRibbonRecognition
