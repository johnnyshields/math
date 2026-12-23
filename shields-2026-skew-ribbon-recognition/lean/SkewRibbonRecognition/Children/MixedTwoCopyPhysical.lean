/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.MixedActiveClock
import SkewRibbonRecognition.Children.MixedPointCoface
import SkewRibbonRecognition.Cofaces.ToepMixedFinalLine

/-!
# The mixed amplified equations in their physical gauge

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`.

The zero-response rows of `ph:two-copy-equation` keep the coefficient of the original
first matrix, rather than replacing it with an unnamed rational multiple after clearing.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

private theorem mixed_twoCopy_zero_row_off {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ) (hc : L.μ.case = .d)
    (hHT : HalfTurnPair L) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (j k : OutsideG L.μ.E L.μ.width) (hline : j.val + k.val = L.μ.period + s + t + L.δ)
    (hjr : j.val < L.μ.period) (hkr : k.val < L.μ.period)
    (hjdv : (L.μ.width : ℤ) < j.val - L.δ) (hjdr : j.val - L.δ < L.μ.period)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr j) (.inr k) ≠ 0) :
    ∃ q : ℚ, q ≠ 0 ∧
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr j) (.inr k) =
        (q : CoordField (LandingCoords L)) ∧
      mixedEta L.μ s t * mixedQ (twoCopy L.μ) (L.μ.period + k.val + (L.μ.width - (s : ℤ) - t)) =
        -(q : FractionRing Lambda) * mixedG (twoCopy L.μ) (L.μ.period + k.val) / mixedGt L.μ.E t := by
  classical
  have hjv := (Finset.mem_Ioo.mp (Finset.mem_filter.mp j.2).1).1
  have hrz := L.legal.period_toNat_cast
  have hM2 : 2 ≤ L.M := le_trans (by decide) L.span_ge
  have hcur := currentEq_of_branch hb hmf
  have hOn := mixedRowsOnLineOff n F H χ ψ L s t σ j k hb hmf hc hph hσ hne
  have hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - L.δ := fun o ho => hin_landing o ho
  obtain ⟨a, hA, hAc⟩ := mixed_row_data hb hcur hc hph σ hσ hin (.inr j) hOn
  have hq : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr j) (.inr k) =
      (a (.inr k) : CoordField (LandingCoords L)) := by
    rw [firstMatrix_mixed_fine hc hph σ hσ]; exact hA _
  have hq0 : a (.inr k) ≠ 0 := by
    intro h0; apply hne; rw [hq, h0, Rat.cast_zero]
  have hu := mixed_row_unique hb hcur hc hph σ hσ hin j k (s + L.μ.period.toNat + L.δ + t)
    a hA (by omega) (by
      intro g hg
      have he : partialField (inFine L (.inr g))
          (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
            (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr j)) ≠ 0 := by
        intro hz
        have h := hA (.inr g)
        rw [hz, map_zero] at h
        have := charZero_coordField (LandingCoords L)
        exact hg (by exact_mod_cast h.symm)
      have h := hOn (.inr g) he
      have hgv := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
      simp only [inPos, Sum.elim_inr] at h
      omega)
  obtain ⟨p₂, q₂, hq₂, hrem, hev1⟩ := mixed_remainder_data hb hcur hc hph σ hσ hin j hjdr hAc
  obtain ⟨g, c0, hg0, hrow, hgz, hG0, hlet, hwave⟩ := lambda_point_amp_mixedΛ L.legal hc hph
  let ev : CoordPoly L →+* FractionRing Lambda :=
    MvPolynomial.eval₂Hom (Rat.castHom (FractionRing Lambda)) (ampEmbed L hM2 c0)
  have hev : ∀ i, ev (MvPolynomial.X i) = ampEmbed L hM2 c0 i := fun i => by simp [ev]
  have hevq : ev q₂ ≠ 0 := by rw [hev1 (K := FractionRing Lambda) ev]; exact one_ne_zero
  have hD := pointAlphabetW_constBlock_det_ne_zero (K := ℚ) hc hph hM2 c0 hlet
  have hz2 := mixedSecondResponseZeroOff n F H χ ψ L s t σ j hb hmf hc hHT hph hσ hjdv hjdr hjv hjr
  have hi1 := mixedClockAtActiveOff_proved hb hmf hc hHT hph σ hσ j k hne
  have hrv := mixedPointCofaceIdentityOff n F H χ ψ L s t σ j hb hmf hc hHT hph hσ
    hjdv hjdr hjv hjr hz2 hi1 hM2 p₂ q₂ c0 ev hev hG0 hlet hevq hrem
  obtain ⟨jk, hjk⟩ := Z_properCol_wave L.legal hc hph (n := (cellProfile (twoCopy L.μ)).1)
    (P := (cellProfile (twoCopy L.μ)).2) rfl k hkr
  obtain ⟨γ, _, hγc, _, heq⟩ := mixed_cofaceP_eq_cofaceG hc hph hM2 σ hσ j hjdv hjdr
    a hA p₂ q₂ hq₂ hrem c0 ev hev hG0 hlet hD hevq hrv g hg0 hrow hgz hwave k hu hkr rfl jk hjk
  rw [mixedEll_top_eq_eta hc hph hM2 σ hσ (K := FractionRing Lambda) c0 hlet hD] at heq
  have hγgt : γ * mixedGt L.μ.E t = 1 := by
    rcases hγc with ⟨rfl, ht⟩ | ⟨ht, rfl⟩
    · rw [ht, one_mul, mixedGt_eq_P]
      unfold mixedGtP
      rw [dite_eq_right]
      rintro ⟨i, hi⟩
      exact zeta_castSucc_ne_zero (cellProfile L.μ.E).2 i hi
    · have htY : (t : ℤ) ∈ betaY (twoCopy L.μ) := by
        rw [betaY_twoCopy_d_eq L.legal hc hph]; exact Finset.mem_insert_self _ _
      obtain ⟨i, hi⟩ := Endpoints.mem_betaY_iff.mp htY
      rcases Fin.eq_castSucc_or_eq_last i with ⟨jt, rfl⟩ | rfl
      · have hcol : properCols (cellProfile (twoCopy L.μ)).2 jt = t := hi
        rw [mixedGt_eq_cofaceG_Z L.legal hc hph rfl jt hcol, mul_comm]
        exact Z_cofaceG_t L.legal hc hph rfl g hg0 hrow ht jt hcol
      · rw [Profile.zeta_last] at hi
        exact absurd hi.symm ht
  have hγ : γ = 1 / mixedGt L.μ.E t :=
    (eq_div_iff (right_ne_zero_of_mul (hγgt ▸ one_ne_zero))).mpr hγgt
  have hcol : properCols (cellProfile (twoCopy L.μ)).2 jk = L.μ.period + k.val := by
    rw [← hrz]; exact hjk
  have hG : mixedG (twoCopy L.μ) (L.μ.period + k.val) = cofaceG (cellProfile (twoCopy L.μ)).2 jk := by
    unfold mixedG
    have hex : ∃ i, properCols (cellProfile (twoCopy L.μ)).2 i = L.μ.period + k.val := ⟨jk, hcol⟩
    rw [dite_eq_left hex, (properCols_strictAnti _).injective (hex.choose_spec.trans hcol.symm)]
  have hidx : 2 * L.μ.period + L.μ.width - (j.val - L.δ) =
      L.μ.period + k.val + (L.μ.width - (s : ℤ) - t) := by omega
  change -mixedEta L.μ s t * mixedQ (twoCopy L.μ)
      (2 * L.μ.period + L.μ.width - (j.val - L.δ)) =
      (a (.inr k) : FractionRing Lambda) * γ * cofaceG (cellProfile (twoCopy L.μ)).2 jk at heq
  rw [hγ, hidx, ← hG] at heq
  exact ⟨a (.inr k), hq0, hq, by linear_combination -heq⟩

/-- Both equations of `ph:two-copy-equation` at a private active pair in an actual original
branch. Their scalar is the signed first-matrix entry, and the second-response terms vanish. -/
theorem mixed_twoCopy_physical_off {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}
    (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ) (hc : L.μ.case = .d)
    (hp : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (j k : OutsideG L.μ.E L.μ.width) (hpriv : PrivateMixed L.μ L.δ j.val k.val)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr j) (.inr k) ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr j) (.inr k) =
        -(c : CoordField (LandingCoords L)) ∧
      mixedEta L.μ s t * mixedQ (twoCopy L.μ) (L.μ.period + k.val + (L.μ.width - (s : ℤ) - t)) =
        (c : FractionRing Lambda) * mixedG (twoCopy L.μ) (L.μ.period + k.val) / mixedGt L.μ.E t ∧
      mixedEta L.μ s t * mixedQ (twoCopy L.μ) (L.μ.period + j.val + (L.μ.width - (s : ℤ) - t)) =
        -(c : FractionRing Lambda) * mixedG (twoCopy L.μ) (L.μ.period + j.val) / mixedGt L.μ.E t := by
  have hact : ActiveGGAt L s t j.val k.val := ⟨σ, by simpa, j, k, rfl, rfl, by simpa⟩
  obtain ⟨hline, hHT⟩ := activeOnLine_unwrapped_off n F H χ ψ s t j.val k.val hb hc hmf hp hact
  have hph := hasPhases_of_isPhases hc hp
  have hsk := mixedSkewGG_of_current hb (currentEq_of_branch hb hmf) hc hp σ (by simpa using hσ) k j
  simp only [Int.toNat_natCast] at hsk
  have hne' : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr k) (.inr j) ≠ 0 := by
    rw [hsk]; exact neg_ne_zero.mpr hne
  obtain ⟨_, _, hjdv, hkdv, hjr, hkr, hjdr, hkdr⟩ := hpriv
  obtain ⟨q, hq0, hq, hqj⟩ := mixed_twoCopy_zero_row_off hb hmf hc hHT hph σ hσ j k
    hline hjr hkr hjdv hjdr hne
  obtain ⟨q', _, hq', hqk⟩ := mixed_twoCopy_zero_row_off hb hmf hc hHT hph σ hσ k j
    (by omega) hkr hjr hkdv hkdr hne'
  rw [hq', hq] at hsk
  have := charZero_coordField (LandingCoords L)
  have hqneg : q' = -q := by exact_mod_cast hsk
  refine ⟨-q, neg_ne_zero.mpr hq0, ?_, ?_, ?_⟩
  · simpa using hq
  · simpa using hqj
  · simpa [hqneg] using hqk

end SkewRibbonRecognition
