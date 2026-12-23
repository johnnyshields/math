-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckOpposite.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckOpposite.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckOpposite.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckEmpty

/-!
# The numerator block from the opposite own field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, negative and empty cases:
"A surviving `PP` entry would give, at its two genuine coface outputs,
`G*'_{N_J+δ-i} = -(c/R_0) P'_j` and `G*'_{N_J+δ-j} = (c/R_0) P'_i`.  [...]  The opposite
first-response equation would have a nonzero `GG` entry, contradicting the already proved opposite
`C_GG = 0`."

The opposite own field is the chart of the half-turn landing `L.rotate`; `RotTransport` carries
its coordinate field to that of `L` by a ring homomorphism `φ`.

* `OppositeDuality`: the single named input.  Every numerator entry of the first matrix of `L`
  is, up to a nonzero factor, the `φ`-image of a denominator entry of the first matrix of
  `L.rotate`.
* `PP_zero_of_opposite`: the numerator block of `L` vanishes when the denominator block of
  `L.rotate` does.
* `landingBranchI_of_opposite_empty`: `LandingBranchI` at a landing from the denominator block
  of the half-turn landing, the duality, and the data of `landingBranchI_of_PP_empty`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData}

/-- **The duality between the numerator block of `L` and the denominator block of the opposite
landing.**  Each numerator entry of the first matrix of `L` at the phases `(s, t)` and the column
`σ` equals, up to a nonzero factor `κ` (the paper's `c / R_0`), the image under the coordinate
transport `φ` of a denominator entry of the first matrix of `L.rotate` at the column `σ'`. -/
def OppositeDuality (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card)
    (σ' : Fin (landingRows L.rotate).card)
    (φ : CoordField (LandingCoords L.rotate) →+* CoordField (LandingCoords L)) : Prop :=
  ∀ p p' : OutsideP L.μ.E L.μ.width, ∃ (g g' : OutsideG L.rotate.μ.E L.rotate.μ.width)
    (κ : CoordField (LandingCoords L)), κ ≠ 0 ∧
      φ (firstMatrix (landingPC L.rotate) (landingGC L.rotate) (landingF₁ L.rotate s t σ')
          (.inr g) (.inr g')) =
        κ * firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inl p')

/-- **The numerator block of `L` vanishes when the denominator block of the opposite landing
does.** -/
theorem PP_zero_of_opposite {s t : ℕ} {σ : Fin (landingRows L).card}
    {σ' : Fin (landingRows L.rotate).card}
    {φ : CoordField (LandingCoords L.rotate) →+* CoordField (LandingCoords L)}
    (hdual : OppositeDuality L s t σ σ' φ)
    (hGGrot : ∀ g g' : OutsideG L.rotate.μ.E L.rotate.μ.width,
      firstMatrix (landingPC L.rotate) (landingGC L.rotate) (landingF₁ L.rotate s t σ')
        (.inr g) (.inr g') = 0) :
    ∀ p p' : OutsideP L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inl p') = 0 := by
  intro p p'
  obtain ⟨g, g', κ, hκ, h⟩ := hdual p p'
  rw [hGGrot g g', map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hκ

/-- **`LandingBranchI` from the opposite own field.**  The denominator block of `L.rotate` is
`landingGG_zero_empty` applied to the half-turn landing with the data of `EmptyRotSameData`; here
it enters as `hGGrot`, because the native lists of `L` and `L.rotate` are indexed by different
finite types. -/
theorem landingBranchI_of_opposite_empty {s t r v : ℕ} {B₀ C₀ : Fin (landingRows L).card → ℕ}
    {Q β τ : ℕ} (Hb : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat)
    (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (hk : FineKilling L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card))
    (hden : ∀ a, 1 ≤ a → a ≤ L.M → ∀ g, DenWaveCurrent L s t r v B₀ C₀ Q g a)
    (σ' : Fin (landingRows L.rotate).card)
    (φ : CoordField (LandingCoords L.rotate) →+* CoordField (LandingCoords L))
    (hdual : OppositeDuality L s t σ σ' φ)
    (hGGrot : ∀ g g' : OutsideG L.rotate.μ.E L.rotate.μ.width,
      firstMatrix (landingPC L.rotate) (landingGC L.rotate) (landingF₁ L.rotate s t σ')
        (.inr g) (.inr g') = 0) :
    LandingBranchI L s t σ :=
  landingBranchI_of_PP_empty Hb hr hw σ hB hC d hk hden
    (fun _ => PP_zero_of_opposite hdual hGGrot)

end SkewRibbonRecognition.Comparison
