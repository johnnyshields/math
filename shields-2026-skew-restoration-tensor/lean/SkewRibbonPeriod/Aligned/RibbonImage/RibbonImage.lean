-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/RibbonImage/RibbonImage.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewRibbonPeriod/Aligned/RibbonImage/RibbonImage.lean
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/RibbonImage/RibbonImage.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/RibbonImage/RibbonImage.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.RibbonImage.Composite
import SkewGluing.AntitransposeMixed

/-!
# Ribbon image projection

Formalizes `shields-2026-skew-ribbon-period.tex`, "Aligned reconstruction before minimality"
(`app:aligned`, `lem:ribbon-image`).

An *empty marked ribbon* is a legal empty mark `η` whose inner `E` is a ribbon; its span is
`q = |E|`.  The *composition image* of `η` is the image of the algebra map
`Φ_η = compositionMap η`, with `Φ_η(h_j) = s_{Row_j ∘_η E}`.  The canonical function of a ribbon
`T` is `(-1)^(rows T - 1)` times its coarsening polynomial `ribQ (ribbonCuts T) |T|`
(`cellSchur_ribbon`), and the ribbon obtained by retaining the cuts of `G` at multiples of `q` and
dividing those positions by `q` has cut set `dividedCuts q G` and `|G| / q` cells.

`ribbon_image`: if the whole function of a ribbon `G` equals `Φ_η(P)`, then `q ∣ |G|` and `P` is
the canonical function of the divided ribbon up to the explicit sign
`(-1)^(rows G - 1 + |dividedCuts|) ε^(|G|/q)`, `ε = (-1)^(rows E - 1)`, the canonical phase of the
no-internal-cut term of a row probe.  The proof sets every raw generator of index not a multiple of
`q` to zero (`coarseSpec`): each row probe then reduces to `ε^j h_{jq}`, the surviving
coarsenings of `G` are those of the divided ribbon, and the induced substitution is injective.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing SkewMarkedFactor Finset MvPolynomial

/-- An actual empty marked ribbon. -/
def IsEmptyMarkedRibbon (η : MarkedInner) : Prop :=
  η.IsLegal ∧ η.IsEmptyMark ∧ GaugeExample.IsRibbon η.E

/-- The canonical phase of a row probe of an empty marked ribbon. -/
def ribbonPhase (η : MarkedInner) : ℚ := (-1) ^ (numRows η.E - 1)

/-- The cuts of the ribbon obtained by retaining the cuts of `T` at multiples of `q` and dividing
those positions by `q`. -/
noncomputable def dividedCuts (q : ℕ) (T : Diagram) : Finset ℕ :=
  ((ribbonCuts T).filter (q ∣ ·)).image (· / q)

theorem ribQ_empty (N : ℕ) : ribQ ∅ N = complete (N : ℤ) := by
  unfold ribQ
  have : (Ioo 0 N).filter (· ∈ (∅ : Finset ℕ)) = ∅ := by
    ext x; simp
  rw [this]
  simp [ribMon_empty]

theorem negOne_pow_eq_C (k : ℕ) : (-1 : CompleteRing) ^ k = C ((-1 : ℚ) ^ k) := by
  simp

/-- **The coarse specialization of the fine row map is the twist.** -/
theorem coarseSpec_fineRow {η : MarkedInner} (h : IsEmptyMarkedRibbon η) (j : ℕ+) :
    coarseSpec η.E.card (compositionMap η (X j)) = scaleTwist (ribbonPhase η) (X j) := by
  obtain ⟨hη, hemp, hrib⟩ := h
  have hj : 1 ≤ (j : ℕ) := j.pos
  have hq : 0 < η.E.card := by
    have := emptyMark_period hemp hrib
    have h2 := hη.period_pos
    omega
  rw [compositionMap_X]
  unfold modifiedGen
  have hW : normalizerRow η = 1 := by
    unfold normalizerRow
    rw [hemp.1, cellSchur_empty]
  rw [hW, one_pow, one_mul, rowComposite_eq_rowCells,
    cellSchur_ribbon (rowComposite_isRibbon hη hemp hrib hj),
    rowComposite_card hη hemp hrib hj]
  have hrows := rowComposite_numRows hemp hrib hj
  have hrE : 1 ≤ numRows η.E := by
    unfold numRows
    exact Finset.card_pos.mpr (hrib.1.2.1.image _)
  have hexp : numRows (η.compose (rowCells 0 (j : ℤ))) - 1 = (j : ℕ) * (numRows η.E - 1) := by
    have : ((numRows (η.compose (rowCells 0 (j : ℤ))) : ℕ) : ℤ) =
        ((j * (numRows η.E - 1) + 1 : ℕ) : ℤ) := by
      rw [hrows]; push_cast; rw [Nat.cast_sub hrE]; push_cast; ring
    have h2 := Nat.cast_injective this
    omega
  rw [hexp, negOne_pow_eq_C, map_mul, coarseSpec_ribQ hq]
  have hdvd : η.E.card ∣ (j : ℕ) * η.E.card := dvd_mul_left _ _
  simp only [hdvd, ite_true]
  rw [Nat.mul_div_cancel _ hq]
  have hfilt : ((ribbonCuts (η.compose (rowCells 0 (j : ℤ)))).filter (η.E.card ∣ ·)) = ∅ := by
    apply Finset.filter_false_of_mem
    intro k hk hk'
    obtain ⟨m, rfl⟩ := hk'
    have hk2 := (mem_ribbonCuts.mp hk).1
    rw [rowComposite_card hη hemp hrib hj] at hk2
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at hk2
      · exact h
    have hmj : m < j := by
      by_contra hc
      push Not at hc
      have := Nat.mul_le_mul_right η.E.card hc
      rw [mul_comm] at hk2 this
      nlinarith [hk2.2]
    exact rowComposite_noCut hη hemp hrib hj hm0 hmj (by
      rw [mul_comm]; exact hk)
  rw [hfilt, Finset.image_empty, ribQ_empty]
  have hcomp : complete (((j : ℕ) : ℤ)) = X j := complete_nat j
  rw [hcomp]
  have hC : coarseSpec η.E.card (C ((-1 : ℚ) ^ ((j : ℕ) * (numRows η.E - 1)))) =
      C ((-1 : ℚ) ^ ((j : ℕ) * (numRows η.E - 1))) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rw [hC, scaleTwist, aeval_X, ribbonPhase, ← pow_mul, mul_comm (j : ℕ)]

/-- **`lem:ribbon-image`.**  For an actual empty marked ribbon `η` of span `q`, if the whole
function of an actual ribbon `G` lies in the composition image of `η`, so that
`s_G = Φ_η(P)`, then `q` divides the area of `G` and the coarse polynomial `P` is the canonical
function of the ribbon obtained by retaining the cuts of `G` at multiples of `q` and dividing those
positions by `q`, with the explicit phase `(-1)^(rows G - 1) ε^(-|G|/q)`. -/
theorem ribbon_image {η : MarkedInner} (h : IsEmptyMarkedRibbon η) {G : Diagram}
    (hG : GaugeExample.IsRibbon G) {P : CompleteRing}
    (hP : compositionMap η P = cellSchur G) :
    η.E.card ∣ G.card ∧
      P = C ((-1 : ℚ) ^ (numRows G - 1) * (ribbonPhase η)⁻¹ ^ (G.card / η.E.card)) *
        ribQ (dividedCuts η.E.card G) (G.card / η.E.card) := by
  obtain ⟨hη, hemp, hrib⟩ := h
  have hq : 0 < η.E.card := by
    have := emptyMark_period hemp hrib
    have h2 := hη.period_pos
    omega
  have hε : ribbonPhase η ≠ 0 := by unfold ribbonPhase; simp
  have hN : 1 ≤ G.card := Finset.card_pos.mpr hG.1.2.1
  have hP' : compositionMap η P = C ((-1 : ℚ) ^ (numRows G - 1)) * ribQ (ribbonCuts G) G.card := by
    rw [hP, cellSchur_ribbon hG, negOne_pow_eq_C]
  exact ribbon_image_core hq hε (compositionMap η)
    (fun j => coarseSpec_fineRow ⟨hη, hemp, hrib⟩ j) (ribbonCuts G) hN (by simp) hP'

/-- The antitranspose of a ribbon is a ribbon. -/
theorem isRibbon_antitranspose {G : Diagram} (hG : GaugeExample.IsRibbon G) :
    GaugeExample.IsRibbon (antitranspose G) := by
  refine isRibbon_of_card_eq_span (isConnectedSkew_antitranspose hG.1) ?_
  rw [card_antitranspose, span_antitranspose]
  exact IsRibbon.card_eq_span hG

/-- The vertical edge reading is the gauge `ι ∘ Φ_η`. -/
theorem compositionMap_anti {η : MarkedInner} (hemp : η.IsEmptyMark) :
    compositionMap η.anti = schurInvolution.comp (compositionMap η) := by
  apply MvPolynomial.algHom_ext
  intro j
  have hW : η.anti.W = ∅ := by simp [MarkedInner.anti, hemp.1, antitranspose]
  have hN : normalizerRow η.anti = 1 := by
    unfold normalizerRow; rw [hW, cellSchur_empty]
  have hN' : normalizerRow η = 1 := by
    unfold normalizerRow; rw [hemp.1, cellSchur_empty]
  have hc : (η.case.IsMixed → η.W ⊆ η.E ∧ η.upper ⊆ η.E ∧ IsSkew (rowCells 0 ((j : ℕ) : ℤ))) := by
    intro hm
    have := hemp.2.2
    simp [AttachCase.IsMixed, this] at hm
  have hrow : rowComposite η.anti j = antitranspose (rowComposite η j) := by
    rw [rowComposite_eq_rowCells, rowComposite_eq_rowCells,
      ← MarkedInner.antitranspose_compose_all (isConnectedSkew_rowCells (by have := j.pos; omega)).2.1 hc]
  simp only [compositionMap_X, AlgHom.comp_apply, modifiedGen, hN, hN', one_pow, one_mul, hrow,
    cellSchur_antitranspose]

/-- **`lem:ribbon-image`, vertical edge reading.**  For the vertical reading of an empty marked
ribbon, the gauge is undone on the ribbon: the coarse polynomial is the canonical function of the
divided ribbon obtained from the antitranspose of `G`. -/
theorem ribbon_image_vertical {η : MarkedInner} (h : IsEmptyMarkedRibbon η) {G : Diagram}
    (hG : GaugeExample.IsRibbon G) {P : CompleteRing}
    (hP : compositionMap η.anti P = cellSchur G) :
    η.E.card ∣ G.card ∧
      P = C ((-1 : ℚ) ^ (numRows (antitranspose G) - 1) *
          (ribbonPhase η)⁻¹ ^ (G.card / η.E.card)) *
        ribQ (dividedCuts η.E.card (antitranspose G)) (G.card / η.E.card) := by
  have hP' : compositionMap η P = cellSchur (antitranspose G) := by
    rw [compositionMap_anti h.2.1, AlgHom.comp_apply] at hP
    rw [cellSchur_antitranspose, ← hP]
    exact (schurInvolution_involutive _).symm
  have := ribbon_image h (isRibbon_antitranspose hG) hP'
  rwa [card_antitranspose] at this

end SkewRibbonPeriod
