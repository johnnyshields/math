-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckBranch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckBranch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckBranch.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckOrient
import SkewRibbonRecognition.Completion.LineDeckDichotomy

/-!
# Pure `PG` from the unfurled cutoff equation and the numerator block

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, negative and empty cases:
"By `ph:all-J`, `C_GG = 0`, separately in both fields."  One coarse orientation of the wave
equation, at a cutoff `a` whose current `J_a` is nonzero, kills the denominator block of the first
matrix; the numerator block is the one remaining input (the opposite own field).

* `landingGG_zero`: the denominator block of the first matrix vanishes.
* `landingPurePG_of_PP`: `LandingPurePG` from the vanishing of the numerator block.
* `landingBranchI_of_PP`: `LandingBranchI` from the numerator block alone.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData}

/-- **The denominator block of the first matrix vanishes** (`ph:all-J` and one coarse orientation
of the denominator wave equation). -/
theorem landingGG_zero {s t r v : ℕ} {B₀ C₀ : Fin (landingRows L).card → ℕ} {Q β τ : ℕ}
    (Hb : BaselineHyp L s t r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat)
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
  obtain ⟨hGG, -, -⟩ := unfurled_blocks (L := L) Hb hr a.toNat ha1 haM' (hden _ ha1 haM')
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
theorem landingPurePG_of_PP {s t r v : ℕ} {B₀ C₀ : Fin (landingRows L).card → ℕ} {Q β τ : ℕ}
    (Hb : BaselineHyp L s t r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat)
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
  ⟨hPP, landingGG_zero Hb hr hw σ hB hC d hk hden⟩

/-- **`LandingBranchI` from the numerator block alone.**  When some `K_a` is nonzero, the
vanishing of the numerator block of the first matrix is the only input beyond the proved
denominator block. -/
theorem landingBranchI_of_PP {s t r v : ℕ} {B₀ C₀ : Fin (landingRows L).card → ℕ} {Q β τ : ℕ}
    (Hb : BaselineHyp L s t r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat)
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
  fun hK => landingPurePG_of_PP Hb hr hw σ hB hC d hk hden (hopp hK)

end SkewRibbonRecognition.Comparison
