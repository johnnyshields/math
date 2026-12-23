-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckOppAnti.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckOppAnti.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckOppAnti.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckOppNr
import SkewRibbonRecognition.Completion.WholeAntitranspose
import SkewRibbonRecognition.Cofaces.Transpose

/-!
# The opposite own field is the antitranspose

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient` ("A surviving `PP` entry would
give ... the opposite first-response equation would have a nonzero `GG` entry") and
`ph:transpose` (`G† = I(P)`, `P† = I(G)`, `X† = (0, N_J] \ Y_J`, `Y† = [0, N_J) \ X_J`).

The numerator outside positions of `J` are the missing rows `i ∉ X_J`, and the denominator outside
positions are the present columns `j ∈ Y_J`.  On `(0, N)` the flags of the antitranspose are the
complements of the other flag (`SkewRibbonRecognition.betaX_antitranspose_iff`), so
`availableCols J† = availableRows J` and `availableRows J† = availableCols J` as sets of positions
(`availableCols_anti`, `availableRows_anti`).  The half-turn does not have this property: its
flags are `X_{J*} = N - Y_J`, so its denominator positions are `N - X_J`, a set of different
size (`scripts/check_opposite_duality.py`).  Hence the duality of the numerator block of `L` with
a denominator block holds, if at all, with `L.anti`, never with `L.rotate`.

* `OppositeDualityAnti`: the numerator block of `L` is, up to a nonzero factor and a coordinate
  homomorphism, the denominator block of `L.anti` at the same position.
* `landingBranchI_of_opposite_anti`: `LandingBranchI` from that duality and the vanishing of the
  denominator block of the antitranspose.  The latter is the paper's "already proved opposite
  `C_GG = 0`", the `GG` half of `ph:gradient` in the type-(b) field of `L.anti`; it is not proved
  here, since `landingGG_zero_first` is stated for a type-(a) finer.

`OppositeDuality` (`LineDeckOpposite`), `OppositeDualityAt` (`LineDeckOppNr`) and the
`landingBranchI_of_opposite_*` theorems stated over `L.rotate` are superseded by the statements
here: the half-turn does not pair the two blocks position by position.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData}

theorem isConnectedSkew_E (hW : L.μ.W.Nonempty) : IsConnectedSkew L.μ.E :=
  (show L.μ.IsLegalNonempty from ⟨L.legal, hW⟩).isConnectedSkew_E

/-- The denominator positions of the antitranspose are the numerator positions of `J`. -/
theorem availableCols_anti (hW : L.μ.W.Nonempty) :
    availableCols (L.anti hW).μ.E (L.anti hW).μ.width = availableRows L.μ.E L.μ.width := by
  have hJ := isConnectedSkew_E hW
  have hE : (L.anti hW).μ.E = antitranspose L.μ.E := rfl
  have hw : (L.anti hW).μ.width = L.μ.width := MarkedInner.width_anti L.μ
  rw [hE, hw]
  ext k
  simp only [availableCols, availableRows, Finset.mem_filter, Finset.mem_Ioo, span_antitranspose]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hk : 1 ≤ k := by omega
    exact ⟨⟨h1, h2⟩, fun hx => by
      have := (SkewRibbonRecognition.betaY_antitranspose_iff hJ hk h2).mp h3
      exact this hx⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hk : 1 ≤ k := by omega
    exact ⟨⟨h1, h2⟩, (SkewRibbonRecognition.betaY_antitranspose_iff hJ hk h2).mpr h3⟩

/-- The numerator positions of the antitranspose are the denominator positions of `J`. -/
theorem availableRows_anti (hW : L.μ.W.Nonempty) :
    availableRows (L.anti hW).μ.E (L.anti hW).μ.width = availableCols L.μ.E L.μ.width := by
  have hJ := isConnectedSkew_E hW
  have hE : (L.anti hW).μ.E = antitranspose L.μ.E := rfl
  have hw : (L.anti hW).μ.width = L.μ.width := MarkedInner.width_anti L.μ
  rw [hE, hw]
  ext k
  simp only [availableCols, availableRows, Finset.mem_filter, Finset.mem_Ioo, span_antitranspose]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hk : 1 ≤ k := by omega
    refine ⟨⟨h1, h2⟩, ?_⟩
    by_contra hy
    exact h3 ((SkewRibbonRecognition.betaX_antitranspose_iff hJ hk h2).mpr hy)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hk : 1 ≤ k := by omega
    exact ⟨⟨h1, h2⟩, fun hx => ((SkewRibbonRecognition.betaX_antitranspose_iff hJ hk h2).mp hx) h3⟩

/-- **The duality between the numerator block of `L` at `(s, t)` and the denominator block of the
antitranspose at its own phases `(s', t')`**, each entry at the same outside position, up to a
nonzero factor (the paper's `c / R_0`) and a ring homomorphism of the coordinate fields. -/
def OppositeDualityAnti (L : LandingData) (hW : L.μ.W.Nonempty) (s t s' t' : ℕ)
    (σ : Fin (landingRows L).card) (σ' : Fin (landingRows (L.anti hW)).card)
    (φ : CoordField (LandingCoords (L.anti hW)) →+* CoordField (LandingCoords L)) : Prop :=
  ∀ p p' : OutsideP L.μ.E L.μ.width, ∃ (g g' : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width)
    (κ : CoordField (LandingCoords L)), κ ≠ 0 ∧
      (g : ℤ) = p ∧ (g' : ℤ) = p' ∧
      φ (firstMatrix (landingPC (L.anti hW)) (landingGC (L.anti hW))
          (landingF₁ (L.anti hW) s' t' σ') (.inr g) (.inr g')) =
        κ * firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inl p')

/-- **`LandingBranchI` from the antitranspose.**  The denominator block of the antitranspose
(`hGG`, the opposite `C_GG = 0`) and the duality give the numerator block of `L`; the denominator
block is `landingGG_zero_first`. -/
theorem landingBranchI_of_opposite_anti {s t r v Q β τ s' t' : ℕ}
    (Hb : EmptyBaselineHyp L s t r v (natRows L) (natCols L t) Q β τ)
    (hW : L.μ.W.Nonempty)
    (σ : Fin (landingRows L).card) (σ' : Fin (landingRows (L.anti hW)).card)
    (φ : CoordField (LandingCoords (L.anti hW)) →+* CoordField (LandingCoords L))
    (hdual : OppositeDualityAnti L hW s t s' t' σ σ' φ)
    (hGG : ∀ g g' : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width,
      firstMatrix (landingPC (L.anti hW)) (landingGC (L.anti hW))
        (landingF₁ (L.anti hW) s' t' σ') (.inr g) (.inr g') = 0) :
    LandingBranchI L s t σ := by
  intro _
  refine landingPurePG_of_PP_empty_first Hb σ ?_
  intro p p'
  obtain ⟨g, g', κ, hκ, -, -, h⟩ := hdual p p'
  rw [hGG g g', map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hκ

end SkewRibbonRecognition.Comparison
