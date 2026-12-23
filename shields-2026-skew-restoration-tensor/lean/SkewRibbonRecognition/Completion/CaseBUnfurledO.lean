-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBUnfurledO.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBUnfurledO.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBUnfurledO.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBDenCurrentO
import SkewRibbonRecognition.Completion.LineDeckEmpty

/-!
# The unfurled cutoff equation of the opposite field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, for the opposite field of a
finer of case `(b)` over the coarse pair `(V†, V'†)`.  Source: `unfurled_whole_cutoff_empty` and
`unfurled_blocks_empty` (`Completion/LineDeckEmpty.lean`), with the case-(a) phase pair `(s, t)` read
as `(t, s)`, the difference array `landingArray`, the sums `W_n`, `K_a` and the current `J_a` taken
over `(V†, V'†)` (`CaseBArrayO`).  The phase `v - t` is not used.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

/-- **One coarse orientation of the wave equation, grouped by the order of the whole response.**
For every outside input `o` of either kind,
`∑_{n=0}^{M} W_n F_{n,o} + ∂_o S = 0`, with `W_n = ∑_{j-k+a=n, k≥a} ΔA(j,k)` and `S` the
baseline form of the shifted record. -/
theorem unfurled_whole_cutoff_emptyBO {t s r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ}
    (H : EmptyBaselineHypB L t s r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat) (a : ℕ) (ha : 1 ≤ a)
    (haM : a ≤ L.M) (hden : ∀ g, DenWaveCurrentO L t s r v B₀ C₀ Q g a) (o : OutIn L) :
    ∑ n ∈ Finset.range (L.M + 1), unfWO L t a n *
        wholeResp L t s L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) n o
      + partialField (inCoord L o) (orientationSum (landingArrayO L t) (landingR L)
          (shiftedRecord L t s r B₀ C₀ β a) L.M τ false) = 0 := by
  rw [orientationSum_derO]
  rcases o with p | g
  · have E := empty_wave_numerator_rangeBO L H p a ha haM
    rw [respPart_eq_sum _ _ (fun n hn => by simp [landingResp, coeffZ, hn])] at E
    have hrec : (fun n => partialField (inCoord L (.inl p)) (shiftedRecord L t s r B₀ C₀ β a n))
        = waveRecord L t s r B₀ C₀ β p a := funext fun n => (waveRecord_eq t s r B₀ C₀ β a p n).symm
    rw [hrec]
    convert E using 2
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold unfWO
    have := outResp_eq_wholeResp (L := L) t s r hr B₀ C₀ (.inl p) n
    rw [← this]; rfl
  · have E := empty_wave_denominator_rangeBO L H g a haM (hden g)
    rw [respPart_eq_sum _ _ (fun n hn => by simp [landingRespG, coeffZ, hn])] at E
    have hrec : (fun n => partialField (inCoord L (.inr g)) (shiftedRecord L t s r B₀ C₀ β a n))
        = waveRecordG L t s r B₀ C₀ β g a := funext fun n => (waveRecordG_eq t s r B₀ C₀ β a g n).symm
    rw [hrec]
    convert E using 2
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold unfWO
    have := outResp_eq_wholeResp (L := L) t s r hr B₀ C₀ (.inr g) n
    rw [← this]; rfl

/-- **The blocks of the first matrix from one coarse orientation of the wave equation.**  With the
baseline data, the denominator wave currents and the whole data of the native lists, the
unfurled cutoff equation at the cutoff `a` gives
`J_a A_GG = 0` (with `J_a` of `ph:all-J`), `K_a A_PG = 0`, and `H_a A_PP = 0` for the numerator
weight `H_a = R_0 ∑_{n ≥ 1} (-W_n) U_{n-1}`. -/
theorem unfurled_blocks_emptyBO {t s r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ}
    (Hb : EmptyBaselineHypB L t s r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat) (a : ℕ) (ha : 1 ≤ a)
    (haM : a ≤ L.M) (hden : ∀ g, DenWaveCurrentO L t s r v B₀ C₀ Q g a)
    (d : WholeData L t s L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) L.M)
    (hk : FineKilling L t s L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))) :
    (∀ g g' : OutsideG L.μ.E L.μ.width,
      LineTail.genMap L t (allJ (oppP_caseB L) (oppP_caseB' L) (a : ℤ)) *
        partialField (inCoord L (.inr g')) (wholeResp L t s L.δ (fun b => (B₀ b : ℤ))
          (fun c => (C₀ c : ℤ)) 1 (.inr g)) = 0) ∧
    (∀ (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width),
      landingKO L t a * partialField (inCoord L (.inr g))
        (wholeResp L t s L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) 1 (.inl p)) = 0) ∧
    (∀ p p' : OutsideP L.μ.E L.μ.width,
      (clockElt L t * ∑ n ∈ (Finset.range (L.M + 1)).filter (1 ≤ ·),
        (-unfWO L t a n) * PowerSeries.coeff (n - 1) (clockSeries L t)⁻¹) *
        partialField (inCoord L (.inl p')) (wholeResp L t s L.δ (fun b => (B₀ b : ℤ))
          (fun c => (C₀ c : ℤ)) 1 (.inl p)) = 0) := by
  obtain ⟨H, J, Km, Φ, hHe, hJe, hKe, hHc, hJc, hKc, hΦc, heq⟩ :=
    gradientEqK_of_cutoff d (Finset.range (L.M + 1)) (fun n hn => by
      rw [Finset.mem_range] at hn; omega) (fun n => -unfWO L t a n)
      (fun j n => by rw [map_neg, unfWO_const, neg_zero])
      (-orientationSum (landingArrayO L t) (landingR L) (shiftedRecord L t s r B₀ C₀ β a) L.M τ
        false)
      (fun o => by
        have := unfurled_whole_cutoff_emptyBO Hb hr a ha haM hden o
        rw [map_neg]
        simp only [neg_mul]
        rw [Finset.sum_neg_distrib]
        linear_combination (-1 : CoordField (LandingCoords L)) * this)
  obtain ⟨hPP, hGG, hPG⟩ := blocks_of_gradientEqK hk d H J Km Φ _ hHc hJc hKc hΦc heq
  have hcl := clockElt_ne_zero (L := L) t
  have hJ : J = (clockElt L t)⁻¹ * LineTail.genMap L t
      (allJ (oppP_caseB L) (oppP_caseB' L) (a : ℤ)) := by
    rw [hJe, genMap_allJO, ← J_sum_eqO]
  have hM : 1 ≤ L.M := by have := L.span_ge; unfold LandingData.M; omega
  refine ⟨fun g g' => ?_, fun p g => ?_, fun p p' => ?_⟩
  · have := hGG g g'
    rw [hJ, mul_assoc] at this
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hcl)
  · have := hPG p g
    rw [hKe, if_pos (Finset.mem_range.mpr (by omega)), neg_mul] at this
    rw [unfWO_one] at this
    simpa using this
  · have := hPP p p'
    rw [hHe] at this
    exact this


end SkewRibbonRecognition.Comparison
