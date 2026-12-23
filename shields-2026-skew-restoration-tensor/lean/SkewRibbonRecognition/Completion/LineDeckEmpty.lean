-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckEmpty.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckEmpty.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckEmpty.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckBranch
import SkewRibbonRecognition.Comparison.LandingEmptyCutoff

/-!
# The unfurled cutoff equation and the denominator block without `0 < δ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, negative and empty cases:
the statements of `LineDeckOrient` and `LineDeckBranch` over `EmptyBaselineHyp`, which drops the
hypothesis `0 < δ` of the baseline data.

* `unfurled_whole_cutoff_empty`, `unfurled_blocks_empty`: the grouped orientation equation and
  the three block identities.
* `landingGG_zero_empty`, `landingPurePG_of_PP_empty`, `landingBranchI_of_PP_empty`: the
  denominator block and `LandingBranchI` from the numerator block.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

/-- **One coarse orientation of the wave equation, grouped by the order of the whole response.**
For every outside input `o` of either kind,
`∑_{n=0}^{M} W_n F_{n,o} + ∂_o S = 0`, with `W_n = ∑_{j-k+a=n, k≥a} ΔA(j,k)` and `S` the
baseline form of the shifted record. -/
theorem unfurled_whole_cutoff_empty {s t r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ}
    (H : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat) (a : ℕ) (ha : 1 ≤ a)
    (haM : a ≤ L.M) (hden : ∀ g, DenWaveCurrent L s t r v B₀ C₀ Q g a) (o : OutIn L) :
    ∑ n ∈ Finset.range (L.M + 1), unfW L s a n *
        wholeResp L s t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) n o
      + partialField (inCoord L o) (orientationSum (landingArray L s) (landingR L)
          (shiftedRecord L s t r B₀ C₀ β a) L.M τ false) = 0 := by
  rw [orientationSum_der]
  rcases o with p | g
  · have E := empty_wave_numerator_range L H p a ha haM
    rw [respPart_eq_sum _ _ (fun n hn => by simp [landingResp, coeffZ, hn])] at E
    have hrec : (fun n => partialField (inCoord L (.inl p)) (shiftedRecord L s t r B₀ C₀ β a n))
        = waveRecord L s t r B₀ C₀ β p a := funext fun n => (waveRecord_eq s t r B₀ C₀ β a p n).symm
    rw [hrec]
    convert E using 2
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold unfW
    have := outResp_eq_wholeResp (L := L) s t r hr B₀ C₀ (.inl p) n
    rw [← this]; rfl
  · have E := empty_wave_denominator_range L H g a haM (hden g)
    rw [respPart_eq_sum _ _ (fun n hn => by simp [landingRespG, coeffZ, hn])] at E
    have hrec : (fun n => partialField (inCoord L (.inr g)) (shiftedRecord L s t r B₀ C₀ β a n))
        = waveRecordG L s t r B₀ C₀ β g a := funext fun n => (waveRecordG_eq s t r B₀ C₀ β a g n).symm
    rw [hrec]
    convert E using 2
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold unfW
    have := outResp_eq_wholeResp (L := L) s t r hr B₀ C₀ (.inr g) n
    rw [← this]; rfl

/-- **The blocks of the first matrix from one coarse orientation of the wave equation.**  With the
baseline data, the denominator wave currents and the whole data of the native lists, the
unfurled cutoff equation at the cutoff `a` gives
`J_a A_GG = 0` (with `J_a` of `ph:all-J`), `K_a A_PG = 0`, and `H_a A_PP = 0` for the numerator
weight `H_a = R_0 ∑_{n ≥ 1} (-W_n) U_{n-1}`. -/
theorem unfurled_blocks_empty {s t r v : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ}
    (Hb : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat) (a : ℕ) (ha : 1 ≤ a)
    (haM : a ≤ L.M) (hden : ∀ g, DenWaveCurrent L s t r v B₀ C₀ Q g a)
    (d : WholeData L s t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) L.M)
    (hk : FineKilling L s t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))) :
    (∀ g g' : OutsideG L.μ.E L.μ.width,
      LineTail.genMap L s (allJ (cellProfile L.V).2 (cellProfile L.V').2 (a : ℤ)) *
        partialField (inCoord L (.inr g')) (wholeResp L s t L.δ (fun b => (B₀ b : ℤ))
          (fun c => (C₀ c : ℤ)) 1 (.inr g)) = 0) ∧
    (∀ (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width),
      LineTail.landingK L s a * partialField (inCoord L (.inr g))
        (wholeResp L s t L.δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) 1 (.inl p)) = 0) ∧
    (∀ p p' : OutsideP L.μ.E L.μ.width,
      (clockElt L s * ∑ n ∈ (Finset.range (L.M + 1)).filter (1 ≤ ·),
        (-unfW L s a n) * PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹) *
        partialField (inCoord L (.inl p')) (wholeResp L s t L.δ (fun b => (B₀ b : ℤ))
          (fun c => (C₀ c : ℤ)) 1 (.inl p)) = 0) := by
  obtain ⟨H, J, Km, Φ, hHe, hJe, hKe, hHc, hJc, hKc, hΦc, heq⟩ :=
    gradientEqK_of_cutoff d (Finset.range (L.M + 1)) (fun n hn => by
      rw [Finset.mem_range] at hn; omega) (fun n => -unfW L s a n)
      (fun j n => by rw [map_neg, unfW_const, neg_zero])
      (-orientationSum (landingArray L s) (landingR L) (shiftedRecord L s t r B₀ C₀ β a) L.M τ
        false)
      (fun o => by
        have := unfurled_whole_cutoff_empty Hb hr a ha haM hden o
        rw [map_neg]
        simp only [neg_mul]
        rw [Finset.sum_neg_distrib]
        linear_combination (-1 : CoordField (LandingCoords L)) * this)
  obtain ⟨hPP, hGG, hPG⟩ := blocks_of_gradientEqK hk d H J Km Φ _ hHc hJc hKc hΦc heq
  have hcl := clockElt_ne_zero (L := L) s
  have hJ : J = (clockElt L s)⁻¹ * LineTail.genMap L s
      (allJ (cellProfile L.V).2 (cellProfile L.V').2 (a : ℤ)) := by
    rw [hJe, LineTail.genMap_allJ, ← J_sum_eq]
  have hM : 1 ≤ L.M := by have := L.span_ge; unfold LandingData.M; omega
  refine ⟨fun g g' => ?_, fun p g => ?_, fun p p' => ?_⟩
  · have := hGG g g'
    rw [hJ, mul_assoc] at this
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hcl)
  · have := hPG p g
    rw [hKe, if_pos (Finset.mem_range.mpr (by omega)), neg_mul] at this
    rw [unfW_one] at this
    simpa using this
  · have := hPP p p'
    rw [hHe] at this
    exact this

/-- **The denominator block of the first matrix vanishes** (`ph:all-J` and one coarse orientation
of the denominator wave equation). -/
theorem landingGG_zero_empty {s t r v : ℕ} {B₀ C₀ : Fin (landingRows L).card → ℕ} {Q β τ : ℕ}
    (Hb : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat)
    (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (hk : FineKilling L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card))
    (hden : ∀ a, 1 ≤ a → a ≤ L.M → ∀ g, DenWaveCurrent L s t r v B₀ C₀ Q g a) :
    ∀ g g' : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inr g') = 0 := by
  classical
  have hBf : (fun b => (B₀ b : ℤ)) = listOf (landingRows L) (landingRows L).card := funext hB
  have hCf : (fun c => (C₀ c : ℤ)) = listOf (landingColsOrd L t) (landingRows L).card :=
    funext hC
  obtain ⟨a, ha2, haM, hJ⟩ := LineTail.exists_allJ_ne_zero L s
  have ha1 : 1 ≤ a.toNat := by omega
  have haM' : a.toNat ≤ L.M := by omega
  have haz : ((a.toNat : ℕ) : ℤ) = a := by omega
  obtain ⟨hGG, -, -⟩ := unfurled_blocks_empty (L := L) Hb hr a.toNat ha1 haM' (hden _ ha1 haM')
    (by rw [hBf, hCf]; exact d) (by rw [hBf, hCf]; exact hk)
  intro g g'
  rw [hBf, hCf] at hGG
  have hmix : ¬ L.μ.case.IsMixed := d.hmix
  have := hGG g g'
  rw [haz] at this
  have h0 := (mul_eq_zero.mp this).resolve_left hJ
  unfold firstMatrix
  rw [outsideDer_eq, landingF₁_eq_wholeResp hmix hw s t σ]
  exact h0

/-- **Pure `PG` from the numerator block.** -/
theorem landingPurePG_of_PP_empty {s t r v : ℕ} {B₀ C₀ : Fin (landingRows L).card → ℕ} {Q β τ : ℕ}
    (Hb : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat)
    (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (hk : FineKilling L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card))
    (hden : ∀ a, 1 ≤ a → a ≤ L.M → ∀ g, DenWaveCurrent L s t r v B₀ C₀ Q g a)
    (hPP : ∀ p p' : OutsideP L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inl p') = 0) :
    LandingPurePG L s t σ :=
  ⟨hPP, landingGG_zero_empty Hb hr hw σ hB hC d hk hden⟩

/-- **`LandingBranchI` from the numerator block alone.**  When some `K_a` is nonzero, the
vanishing of the numerator block of the first matrix is the only input beyond the proved
denominator block. -/
theorem landingBranchI_of_PP_empty {s t r v : ℕ} {B₀ C₀ : Fin (landingRows L).card → ℕ} {Q β τ : ℕ}
    (Hb : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat)
    (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (hk : FineKilling L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card))
    (hden : ∀ a, 1 ≤ a → a ≤ L.M → ∀ g, DenWaveCurrent L s t r v B₀ C₀ Q g a)
    (hopp : ¬ LineTail.LandingAllKZero L s → ∀ p p' : OutsideP L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inl p') = 0) :
    LandingBranchI L s t σ :=
  fun hK => landingPurePG_of_PP_empty Hb hr hw σ hB hC d hk hden (hopp hK)

end SkewRibbonRecognition.Comparison
