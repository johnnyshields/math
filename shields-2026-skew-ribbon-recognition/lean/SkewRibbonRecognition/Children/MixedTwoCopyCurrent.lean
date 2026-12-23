/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.MixedActiveClock
import SkewRibbonRecognition.Children.MixedPointCoface
import SkewRibbonRecognition.Cofaces.ToepMixedAssembly

/-!
# Mixed two-copy equations with their second responses

Formalizes `ph:two-copy-equation` in `shields-2026-skew-ribbon-recognition.tex`.
The two active responses are evaluated at the actual amplified point without
assuming either second response vanishes.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewCoframeRigidity Matrix
attribute [local instance] Classical.propDecidable

private theorem cofaceZ_zero_of_square_cut {n : ℕ} (P : Profile n) (v : ℕ) (t d : ℤ)
    (ht : t ≤ v) (hd : (v : ℤ) < d)
    (hcard : (Finset.univ.filter fun i => (v : ℤ) + 1 ≤ properRows P i).card =
      (Finset.univ.filter fun i => (v : ℤ) + 1 ≤ properCols P i).card) :
    LamPort.cofaceZΛ P t d = 0 := by
  classical
  unfold LamPort.cofaceZΛ
  split_ifs with h <;> try rfl
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : (v : ℤ) + 1 ≤ properRows P i
  · let T := jtG hΛ (properRows P) (properCols P)
    have hz : T⁻¹ h.choose i = 0 :=
      inv_entry_eq_zero_of_block T (LamPort.proper_det_ne_zeroΛ P)
        (fun i => (v : ℤ) + 1 ≤ properRows P i) (fun j => (v : ℤ) + 1 ≤ properCols P j)
        (by simpa only [Fintype.card_subtype] using hcard)
        (fun b j hb hj => by
          change hΛ (properRows P b - properCols P j) = 0
          exact hΛ_of_neg (by omega)) (by rw [h.choose_spec]; omega) hi
    exact mul_eq_zero.mpr (Or.inl hz)
  · exact mul_eq_zero.mpr (Or.inr (hΛ_of_neg (by omega)))

private theorem twoCopy_cofaceZ_zero {μ : MarkedInner} (hl : μ.IsLegal) {t d : ℤ}
    (ht : t ≤ μ.width) (hd : (μ.width : ℤ) < d) :
    LamPort.cofaceZΛ (cellProfile (twoCopy μ)).2 t d = 0 := by
  have hZ : IsConnectedSkew (twoCopy μ) := hl.isConnectedSkew_compose row2_connected
  obtain ⟨hr, hJ⟩ := period_span hl
  have hv := hl.2.2.1.2
  have hw : (μ.width : ℤ) < μ.period := hv
  have hZspan : (span (twoCopy μ) : ℤ) = 2 * μ.period + μ.width := by
    change (span (μ.compose row2) : ℤ) = _
    rw [MarkedInner.span_compose row2_connected hl, span_row2]
  have hwJ : (μ.width : ℤ) < span μ.E := by omega
  have hwZ : μ.width < span (twoCopy μ) := by omega
  have hheight := Endpoints.height_compose_first hl row2_connected
    (j := μ.width) (by positivity) (by omega)
  have hs : heightWord (fun k : ℕ => wordA (twoCopy μ) k)
      (fun k : ℕ => wordB (twoCopy μ) k) μ.width = 1 := by
    rw [SkewRibbonPeriod.heightWord_words hZ hwZ]
    change height (μ.compose row2) (minContent (μ.compose row2) + μ.width) = 1
    rw [hheight, ← hwd_eq_height hl.1.1 (by positivity) hwJ]
    exact (mixed_heights hl).1
  apply cofaceZ_zero_of_square_cut _ μ.width t d ht hd
  simpa only [Nat.cast_add, Nat.cast_one] using
    card_high_eq_of_height hZ (θ := μ.width + 1) (by omega) (by omega) (by simpa using hs)

/-- The second response evaluated in the actual amplified alphabet. The affine correction
from the first intercept is already zero; the second clock monomial is not set to zero. -/
def MixedTwoCopyResponse (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card)
    (go : OutsideG L.μ.E L.μ.width) (b₂ : FractionRing Lambda) : Prop :=
  ∃ (hM2 : 2 ≤ L.M) (c0 : AmpCoords L.μ 2 → FractionRing Lambda) (q : ℚ) (m : ℕ),
    (ampGcm L.μ 2 c0 s t).coeff 0 ≠ 0 ∧
    (∀ d : ℕ, (d : ℤ) ≤ 2 * L.μ.period + L.μ.width →
      PowerSeries.coeff d ((ampPcm L.μ 2 c0 s : PowerSeries (FractionRing Lambda)) *
        (ampGcm L.μ 2 c0 s t : PowerSeries (FractionRing Lambda))⁻¹) = hΛ d) ∧
    0 < m ∧
    fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 2 (.inr go) =
      (q : CoordField (FineCoords L)) * coordElt (clockG L s) ^ m ∧
    b₂ = (q : FractionRing Lambda) * (ampEmbed L hM2 c0 (fineEmb L (clockG L s))) ^ m

set_option maxHeartbeats 7000000 in
private theorem mixed_twoCopy_row_current {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d)
    (hp : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (j k : OutsideG L.μ.E L.μ.width) (hline : j.val + k.val = L.μ.period + s + t + L.δ)
    (hkr : k.val < L.μ.period)
    (hjdv : (L.μ.width : ℤ) < j.val - L.δ) (hjdr : j.val - L.δ < L.μ.period)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr j) (.inr k) ≠ 0) :
    ∃ (q : ℚ) (b₂ : FractionRing Lambda), q ≠ 0 ∧
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr j) (.inr k) =
        (q : CoordField (LandingCoords L)) ∧ MixedTwoCopyResponse L s t σ j b₂ ∧
      mixedEta L.μ s t * mixedQ (twoCopy L.μ) (L.μ.period + k.val + (L.μ.width - (s : ℤ) - t)) =
        -(q : FractionRing Lambda) * mixedG (twoCopy L.μ) (L.μ.period + k.val) / mixedGt L.μ.E t - b₂ := by
  classical
  have hph := hasPhases_of_isPhases hc hp
  have hjv := (Finset.mem_Ioo.mp (Finset.mem_filter.mp j.2).1).1
  have hrz := L.legal.period_toNat_cast
  have hM2 : 2 ≤ L.M := le_trans (by decide) L.span_ge
  have hOn := mixed_row_on_line_of_current hb hcur hc hp σ hσ j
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
  obtain ⟨ht0, hts, hsv, -⟩ := mixed_phases L.legal hc hph
  have hM3 := L.span_ge
  have hpos := active_input_pos_eq j
  obtain ⟨⟨q₂, m, hm, hF₂⟩, _⟩ := mixed_b2_monomial_landing hb hcur hc hph hM3 σ hσ hin (.inr j)
    hAc (s - t) (s + (L.μ.period.toNat * 2 - (j.val - L.δ)).toNat)
    ((L.μ.period.toNat : ℤ) + t - j.val + L.δ).toNat (by omega)
    (by omega) (by omega) (by rw [hpos]; omega) (by rw [hpos]; omega)
  have hi1 := mixed_clock_at_active_of_current hb hcur hc hp σ hσ j k hne
  let p₂ := clockPoly L (clockG L s) (Polynomial.C q₂ * Polynomial.X ^ m)
  have hrem : fineMap L (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 2 (.inr j)) -
      fineMap L (partialField (clockG L s)
        (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr j))) *
        PowerSeries.coeff 1 (returnedTail L) =
      algebraMap (CoordPoly L) (CoordField (LandingCoords L)) p₂ /
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) (1 : CoordPoly L) := by
    rw [hi1, map_zero, zero_mul, sub_zero, map_one, div_one]
    change _ = algebraMap (CoordPoly L) (CoordField (LandingCoords L)) (clockPoly L _ _)
    rw [← fineMap_eval₂]
    congr 1
    simpa using hF₂
  obtain ⟨g, c0, hg0, hrow, hgz, hG0, hlet, hwave⟩ := lambda_point_amp_mixedΛ L.legal hc hph
  let ev : CoordPoly L →+* FractionRing Lambda :=
    MvPolynomial.eval₂Hom (Rat.castHom (FractionRing Lambda)) (ampEmbed L hM2 c0)
  have hev : ∀ i, ev (MvPolynomial.X i) = ampEmbed L hM2 c0 i := fun i => by simp [ev]
  have hD := pointAlphabetW_constBlock_det_ne_zero (K := ℚ) hc hph hM2 c0 hlet
  obtain ⟨_, heq⟩ := mixed_active_relation hc hph hM2 σ hσ j hjdv hjdr a hA p₂ 1 one_ne_zero
    hrem c0 ev hev hG0 hlet hD (by simp)
  rw [mixedEll_top_eq_eta hc hph hM2 σ hσ (K := FractionRing Lambda) c0 hlet hD,
    active_sum_collapse hM2 a k hu c0 g hwave,
    twoCopy_cofaceZ_zero L.legal (by omega : (t : ℤ) ≤ L.μ.width) hjdv,
    mul_zero, sub_zero, map_one, div_one] at heq
  obtain ⟨jk, hjk⟩ := Z_properCol_wave L.legal hc hph (n := (cellProfile (twoCopy L.μ)).1)
    (P := (cellProfile (twoCopy L.μ)).2) rfl k hkr
  have hkv := (Finset.mem_Ioo.mp (Finset.mem_filter.mp k.2).1).1
  obtain ⟨γ, _, hγc, hGγ⟩ := Z_cofaceG_wave L.legal hc hph rfl g hg0 hrow hgz
    ((L.μ.period.toNat : ℤ) + k.val) (by omega) (by omega) jk hjk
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
  have hb₂ : ev p₂ = (q₂ : FractionRing Lambda) *
        (ampEmbed L hM2 c0 (fineEmb L (clockG L s))) ^ m := by
    dsimp only [p₂]
    rw [ev_clockPoly, hev]
    simp
  change -mixedEta L.μ s t * mixedQ (twoCopy L.μ)
      (2 * L.μ.period + L.μ.width - (j.val - L.δ)) =
      (a (.inr k) : FractionRing Lambda) * g ((L.μ.period.toNat : ℤ) + k.val) + ev p₂ at heq
  change cofaceG (cellProfile (twoCopy L.μ)).2 jk * γ =
    g ((L.μ.period.toNat : ℤ) + k.val) at hGγ
  have hnorm : mixedG (twoCopy L.μ) (L.μ.period + k.val) * γ =
      g ((L.μ.period.toNat : ℤ) + k.val) := by rw [hG]; exact hGγ
  rw [← hnorm, hγ, hidx] at heq
  exact ⟨a (.inr k), ev p₂, hq0, hq, ⟨hM2, c0, q₂, m, hG0, hlet, hm, hF₂, hb₂⟩,
    by simp only [div_eq_mul_inv, one_mul] at heq ⊢; linear_combination -heq⟩

/-- Both physical rows, retaining their own second responses and the signed matrix entry. -/
theorem mixed_twoCopy_physical_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d)
    (hp : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (j k : OutsideG L.μ.E L.μ.width) (hpriv : PrivateMixed L.μ L.δ j.val k.val)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr j) (.inr k) ≠ 0) :
    ∃ (c : ℚ) (b₂j b₂k : FractionRing Lambda), c ≠ 0 ∧
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr j) (.inr k) =
        -(c : CoordField (LandingCoords L)) ∧
      MixedTwoCopyResponse L s t σ j b₂j ∧ MixedTwoCopyResponse L s t σ k b₂k ∧
      mixedEta L.μ s t * mixedQ (twoCopy L.μ) (L.μ.period + k.val + (L.μ.width - (s : ℤ) - t)) =
        (c : FractionRing Lambda) * mixedG (twoCopy L.μ) (L.μ.period + k.val) / mixedGt L.μ.E t - b₂j ∧
      mixedEta L.μ s t * mixedQ (twoCopy L.μ) (L.μ.period + j.val + (L.μ.width - (s : ℤ) - t)) =
        -(c : FractionRing Lambda) * mixedG (twoCopy L.μ) (L.μ.period + j.val) / mixedGt L.μ.E t - b₂k := by
  obtain ⟨hline, _⟩ := mixed_active_line_of_current hb hcur hc hp σ hσ j k hne
  have hsk := mixedSkewGG_of_current hb hcur hc hp σ (by simpa using hσ) k j
  simp only [Int.toNat_natCast] at hsk
  have hne' : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr k) (.inr j) ≠ 0 := by
    rw [hsk]; exact neg_ne_zero.mpr hne
  obtain ⟨_, _, hjdv, hkdv, hjr, hkr, hjdr, hkdr⟩ := hpriv
  obtain ⟨q, b₂j, hq0, hq, hbj, hqj⟩ := mixed_twoCopy_row_current hb hcur hc hp σ hσ j k
    hline hkr hjdv hjdr hne
  obtain ⟨q', b₂k, _, hq', hbk, hqk⟩ := mixed_twoCopy_row_current hb hcur hc hp σ hσ k j
    (by omega) hjr hkdv hkdr hne'
  rw [hq', hq] at hsk
  have := charZero_coordField (LandingCoords L)
  have hqneg : q' = -q := by exact_mod_cast hsk
  exact ⟨-q, b₂j, b₂k, neg_ne_zero.mpr hq0, by simpa using hq, hbj, hbk, by simpa using hqj,
    by simpa [hqneg] using hqk⟩

end SkewRibbonRecognition
