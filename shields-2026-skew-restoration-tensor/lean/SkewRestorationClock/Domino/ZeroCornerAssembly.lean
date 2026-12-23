/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ZeroCornerAssembly.lean (dependency closure of the cell admission)
import SkewRestorationClock.Domino.ZeroCornerTransverse
import SkewRestorationClock.Domino.ZeroCornerChart
import SkewRestorationClock.Domino.Common

/-!
# The open set of the spanning alternative

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `prop:spanning`).

`RibbonSplitIds` (the four identities `htr`, `hboth`, `hselfAll`, `hself` for the head split of the
actual boards) is split into

* `RibbonSwap`: the reference `A = B_{s₀}^+ - c E_0` agrees with `F_1^+` or `F_1^-` modulo
  `K E_0`, for an outer of span at least `3` (the identity `eq:transverse` at `(j, 1, j + 1)`
  needs `j + 1 < M`).  The agreement of `W = H U U'` of the source and the mate is
  `hW_of_schur_eq`;
* `RibbonSplitRest`: `lem:neighbors` for two nonzero deviations (`hboth`) and `eq:self` for the
  constant driver and for the drivers of `R_0` (`hselfAll`, `hself`), for every split matching
  the actual heads.

`htr` is proved from `RibbonSwap` (`htr_of_swap`).  `ribbonSelIncl_of_alternatives_swap`:
`RibbonSelIncl` from `RibbonSwap`, `RibbonSplitRest` and `RibbonNonspanningInputs`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries Matrix

/-- **The matching of the reference with a source head**, for an outer of span at least `3`. -/
def RibbonSwap : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → IsRibbon χ.D →
    ∀ {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells →
    ∀ (PH : Profile (r + 1)), PF.schur = PH.schur → 0 < χ.ω.width →
    ∀ hm : Prof.span PH = Prof.span PF, ∀ s₀ : ℕ, 1 ≤ s₀ → s₀ < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (s₀ * p) (s₀ * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) ≠ 0 → 3 ≤ span χ.D →
    let L := hm ▸ Prof.properPaddedInverse PH
    let LF := Prof.properPaddedInverse PF
    let m := Prof.span PF
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let Bp : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField :=
      fun j => blk (projOp m L jtSeries) (j * p) (j * p) (χ.ω.width + 1)
    let Fp : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField :=
      fun j => blk (projOp m LF jtSeries) (j * p) (j * p) (χ.ω.width + 1)
    let Fm : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField :=
      fun j => blk (projOp m (antiT LF) jtSeries) (j * p) (j * p) (χ.ω.width + 1)
    ((∃ c : LambdaField, Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 χ.ω.width W =
        Fp 1 + c • E0 χ.ω.width W) ∨
      (∃ c : LambdaField, Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 χ.ω.width W =
        Fm 1 + c • E0 χ.ω.width W))

/-- **`lem:neighbors` for two nonzero deviations and `eq:self`** for every split matching the actual
heads. -/
def RibbonSplitRest : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → IsRibbon χ.D →
    ∀ {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells →
    ∀ (PH : Profile (r + 1)), PF.schur = PH.schur → 0 < χ.ω.width →
    ∀ hm : Prof.span PH = Prof.span PF, ∀ s₀ : ℕ, 1 ≤ s₀ → s₀ < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (s₀ * p) (s₀ * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) ≠ 0 →
    let L := hm ▸ Prof.properPaddedInverse PH
    let m := Prof.span PF
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let Bp : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField :=
      fun j => blk (projOp m L jtSeries) (j * p) (j * p) (χ.ω.width + 1)
    let Bm : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField :=
      fun j => blk (projOp m (antiT L) jtSeries) (j * p) (j * p) (χ.ω.width + 1)
    ∀ S : HeadSplit χ.ω.width W (span χ.D),
      S.A = Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 χ.ω.width W →
      (∀ j, 1 ≤ j → j < span χ.D → S.Bp j = Bp j ∧ S.Bm j = Bm j) →
      (∀ j, 1 ≤ j → j + 1 < span χ.D → S.X 1 ≠ 0 → S.X (j + 1) ≠ 0 → S.X (j + 1) = S.X 1) ∧
      (∀ x : LambdaField⟦X⟧, SelfId S x 1) ∧
      (∀ u : LambdaField⟦X⟧, rhoRow χ.ω.width W ⬝ᵥ coeffVec χ.ω.width u = 0 →
        ∀ i, 1 ≤ i → i < span χ.D → SelfId S u i)

/-- **The four identities of the descent from the matching of the reference and the rest.** -/
theorem ribbonSplitIds_of_swap (hs : RibbonSwap) (hr : RibbonSplitRest) : RibbonSplitIds := by
  intro F χ p hχ hF hD r PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor L m W Bp Bm S hSA hSB
  obtain ⟨hwin, hp1, hspanP, h1, h2, hsrcIncl⟩ := chart_span_data hχ hF hD PF v hFeq
  obtain ⟨hm', hWs⟩ := hW_of_schur_eq PF PH hS
  have hWag : ∀ n ≤ χ.ω.width,
      coeff n (jtSeries * unitU m (Prof.properPaddedInverse PF) jtSeries *
        unitU m (antiT (Prof.properPaddedInverse PF)) jtSeries) = coeff n W := by
    intro n hn
    have := hWs n (by omega)
    simp only [W, L, m]
    simpa [mul_assoc] using this
  obtain ⟨hboth, hselfAll, hself⟩ := hr F χ p hχ hF hD PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor
    S hSA hSB
  refine ⟨fun u hu j hj1 hjM => ?_, hboth, hselfAll, hself⟩
  have hsw := hs F χ p hχ hF hD PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor (by omega)
  exact htr_of_swap PF PH hS hp1 hspanP h1 h2 hm hwpos hwin hsrcIncl (s₀ := s₀) hWag hsw S hSA
    hSB u hu j hj1 hjM

/-- **`RibbonSelIncl` from the matching of the reference, the rest of the identities and the
nonspanning inputs.** -/
theorem ribbonSelIncl_of_alternatives_swap (hs : RibbonSwap) (hr : RibbonSplitRest)
    (hin : RibbonNonspanningInputs) : RibbonSelIncl :=
  ribbonSelIncl_of_alternatives_splitIds (ribbonSplitIds_of_swap hs hr) hin

end SkewRestorationClock.Domino
