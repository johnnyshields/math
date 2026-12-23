-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBGGZeroO.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBGGZeroO.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBGGZeroO.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBUnfurledO
import SkewRibbonRecognition.Completion.LineDeckNoCur

/-!
# The denominator block of the opposite field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient` ("the opposite first-response
equation would have a nonzero `GG` entry"), for the opposite field `L.anti`.  Source:
`landingGG_zero_empty` (`Completion/LineDeckEmpty.lean`) and `landingGG_zero_first`
(`Completion/LineDeckNoCur.lean`), with the case-(a) phase pair `(s, t)` read as `(t, s)` and the
coarse pair `(V†, V'†)`.  The phase `v - t` is not used.

* `landingGG_zero_emptyBO`, `landingGG_zero_firstBO`: the denominator block of the first matrix
  vanishes.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

/-- **The denominator block of the first matrix vanishes** (`ph:all-J` and one coarse orientation
of the denominator wave equation). -/
theorem landingGG_zero_emptyBO {t s r v : ℕ} {B₀ C₀ : Fin (landingRows L).card → ℕ} {Q β τ : ℕ}
    (Hb : EmptyBaselineHypB L t s r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat)
    (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L s) (landingRows L).card c)
    (d : WholeData L t s L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L s) (landingRows L).card) L.M)
    (hk : FineKilling L t s L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L s) (landingRows L).card))
    (hden : ∀ a, 1 ≤ a → a ≤ L.M → ∀ g, DenWaveCurrentO L t s r v B₀ C₀ Q g a) :
    ∀ g g' : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L t s σ) (.inr g) (.inr g') = 0 := by
  classical
  have hBf : (fun b => (B₀ b : ℤ)) = listOf (landingRows L) (landingRows L).card := funext hB
  have hCf : (fun c => (C₀ c : ℤ)) = listOf (landingColsOrd L s) (landingRows L).card :=
    funext hC
  obtain ⟨-, -, hM0, hM0', hs0, hne0⟩ := oppPair_data L
  obtain ⟨a, ha2, haM0, hJ⟩ := exists_allJ_ne_zeroO L (hM0.trans hM0'.symm)
    (by rw [hM0]; exact_mod_cast L.span_ge) hs0 hne0 t
  have haM : a < (L.M : ℤ) := by rw [← hM0]; exact haM0
  have ha1 : 1 ≤ a.toNat := by omega
  have haM' : a.toNat ≤ L.M := by omega
  have haz : ((a.toNat : ℕ) : ℤ) = a := by omega
  obtain ⟨hGG, -, -⟩ := unfurled_blocks_emptyBO (L := L) Hb hr a.toNat ha1 haM' (hden _ ha1 haM')
    (by rw [hBf, hCf]; exact d) (by rw [hBf, hCf]; exact hk)
  intro g g'
  rw [hBf, hCf] at hGG
  have hmix : ¬ L.μ.case.IsMixed := d.hmix
  have := hGG g g'
  rw [haz] at this
  have h0 := (mul_eq_zero.mp this).resolve_left hJ
  unfold firstMatrix
  rw [outsideDer_eq, landingF₁_eq_wholeResp hmix hw t s σ]
  exact h0

/-- **The denominator block of the first matrix from the baseline data alone**, for the opposite
field. -/
theorem landingGG_zero_firstBO {t s r v Q β τ : ℕ}
    (Hb : EmptyBaselineHypB L t s r v (natRows L) (natCols L s) Q β τ)
    (σ : Fin (landingRows L).card) :
    ∀ g g' : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L t s σ) (.inr g) (.inr g') = 0 := by
  have hc := Hb.hc
  have hph := Hb.hph
  have hW := Hb.hW
  have nl := natListFactsB' hc hph hW
  have hr : r = L.μ.period.toNat := by
    have := Hb.hr
    omega
  obtain ⟨-, -, hM0, hM0', hs0, hne0⟩ := oppPair_data L
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_gradeO L (hM0.trans hM0'.symm)
    (by rw [hM0]; exact_mod_cast L.span_ge) hs0 hne0
  have hcur := landingWaveCurrents_of_firstBO Hb μ hfirst
  have d := wholeData_ordinary_landingBO Hb.o hc hph hW μ hμ hfirst hcur
  have hk := fineKilling_ordinary_landingBO Hb.o hc hph hW μ hμ hfirst hcur
  exact landingGG_zero_emptyBO Hb hr (Nat.zero_le _) σ nl.hB nl.hC d hk
    (fun a _ haM g => denWaveCurrent_of_emptyBO L Hb g a haM)

end SkewRibbonRecognition.Comparison
