/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SelInclAssembly.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Domino.SelInclCases
import SkewRestorationClock.Operators.Tied2Cases
import SkewRestorationClock.Operators.HeadsStrictLower
import SkewRestorationClock.Operators.HeadsSplitCorners
import SkewRestorationClock.Operators.Tied2NeighborsA

/-!
# The chart-level assembly of `RibbonSelIncl` from the alternatives

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`prop:ribbon-outer`, `sec:heads`).

* `spanning_lower_delta`: the abstract spanning alternative with its true conclusion, every
  deviation `X_i`, `i ≤ M`, strictly lower triangular, from the identities `eq:self` (for every
  driver of `R_0`), `eq:transverse` (for every driver of `R_0` at `(j, 1, j + 1)`), `lem:neighbors`
  (`hboth`) and the vanishing of the deviation at an internal head with a nonzero corner.  The
  `δ_s` term replaces the centralizer statement (`hnb_of_neighbors_delta`).
* `RibbonSelInclWidthZero`, `RibbonSelInclSpanning`, `RibbonNonspanningInputs`: the three residual
  statements.  The first is `RibbonSelIncl` at width `0`; the second is `RibbonSelIncl` at positive
  width when some internal head of the mate has a nonzero corner in a read; the third is the
  pair of inputs `hU`, `hUnit` of `ribbonSelIncl_of_cases` at the head `1`, on the boards of the
  chart, when no internal head of the mate spans.
* `ribbonSelIncl_of_alternatives`: `RibbonSelIncl` from the three.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

section Spanning

variable {K : Type*} [Field K] {w : ℕ}

/-- **The spanning alternative: every deviation is strictly lower triangular.** -/
theorem spanning_lower_delta [CharZero K] [IsFormallyReal K] {W : K⟦X⟧} {M : ℕ}
    (hW : constantCoeff W ≠ 0) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Bp Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (μ : ℕ → K)
    (hstar : ∀ i, 1 ≤ i → i < M → Bp (M - i) = adj (gram w W) (Bm i))
    (hpair : ∀ i, 1 ≤ i → i < M → Bp i + Bm i = A + adj (gram w W) A + μ i • E0 w W) :
    ∃ S : HeadSplit w W M, S.A = A ∧
      (∀ i, 1 ≤ i → i < M → S.Bp i = Bp i ∧ S.Bm i = Bm i) ∧
      (∀ i, S.X i = S.Bp i - A - (corner (S.Bp i - A) / constantCoeff W) • E0 w W) ∧
      ((∀ i, 1 ≤ i → i < M →
          (corner (Bp i - A) ≠ 0 ∨ corner (Bm i - adj (gram w W) A) ≠ 0) →
          Bp i - A - (corner (Bp i - A) / constantCoeff W) • E0 w W = 0) →
        (∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → ∀ j, 1 ≤ j → j + 1 < M →
          Transverse S u j 1 (j + 1)) →
        (∀ j, 1 ≤ j → j + 1 < M → S.X 1 ≠ 0 → S.X (j + 1) ≠ 0 → S.X (j + 1) = S.X 1) →
        (∀ x : K⟦X⟧, SelfId S x 1) →
        (∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → ∀ i, 1 ≤ i → i < M → SelfId S u i) →
        ∀ i, i ≤ M → ∀ a b : Fin (w + 1), a ≤ b → S.X i a b = 0) := by
  obtain ⟨S, hA, hB, hXdef, h0, hM, hr, hstS, hout⟩ := internalSplit2 hW M A Bp Bm μ hstar hpair
  refine ⟨S, hA, hB, hXdef, ?_⟩
  intro hX htr hboth hselfAll hself
  have hXc : ∀ i, (S.lamP i ≠ 0 ∨ S.lamM i ≠ 0) → S.X i = 0 := by
    intro i hi
    by_cases hint : 1 ≤ i ∧ i < M
    · have hBpi := (hB i hint.1 hint.2).1
      have hBmi := (hB i hint.1 hint.2).2
      have hBeq : S.B = adj (gram w W) A := by unfold HeadSplit.B; rw [hA]
      have hP := lamP_mul S i
      have hQ := lamM_mul S i
      rw [hBpi, hA] at hP
      rw [hBmi, hBeq] at hQ
      have hc : (corner (Bp i - A) ≠ 0 ∨ corner (Bm i - adj (gram w W) A) ≠ 0) := by
        rcases hi with h | h
        · left; rw [← hP]; exact mul_ne_zero h hW
        · right; rw [← hQ]; exact mul_ne_zero h hW
      rw [hXdef i, hBpi]
      exact hX i hint.1 hint.2 hc
    · obtain ⟨e1, e2⟩ := hout i hint
      exfalso
      have hP := lamP_mul S i
      have hQ := lamM_mul S i
      have hBeq : S.B = adj (gram w W) A := by unfold HeadSplit.B; rw [hA]
      rw [e1, hA, sub_self] at hP
      rw [e2, hBeq, sub_self] at hQ
      have c0 : corner (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) = 0 := rfl
      rw [c0] at hP hQ
      rcases hi with h | h
      · exact h (by simpa [hW] using hP)
      · exact h (by simpa [hW] using hQ)
  have hδ := delta_refl_of_star hW S hstS
  exact spanning_strict_lower hW S h0 hM (fun h => by simpa using hr 1 h) hselfAll hself htr
    (fun u hu => hnb_of_neighbors_delta hW S hXc (corner_D_zero hW S) hr hδ
      (fun j hj1 hjM u' hu' => htr u' hu' j hj1 hjM) hboth u hu)

end Spanning

/-- The two inclusions of `RibbonSelIncl` at the internal heads of a mate `PH`: the plus reading at
the windows `j p` and the turned reading at the windows `(M' + 1 - j) p`. -/
def SelInclConcl {r : ℕ} (PH : Profile (r + 1)) (w p M' : ℕ)
    (hw0 : 0 + (w + 1) ≤ Prof.span PH + 1) : Prop :=
  (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : j * p + (w + 1) ≤ Prof.span PH + 1,
      Incl w (j * p) hw0 hws (Finset.univ.image (Prof.properCol PH))
        (Finset.univ.image (Prof.properRow PH))) ∧
    (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : (M' + 1 - j) * p + (w + 1) ≤ Prof.span PH + 1,
      Incl w ((M' + 1 - j) * p) hw0 hws
        ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
        ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding))

/-- **No internal head of the mate spans**: the corners of the principal blocks at the internal
heads vanish in both readings. -/
def NoSpanMate {r : ℕ} (PF PH : Profile (r + 1)) (hm : Prof.span PH = Prof.span PF) (p w M : ℕ) :
    Prop :=
  ∀ t, 1 ≤ t → t < M →
    blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0 ∧
    blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0

/-- **`RibbonSelIncl` at width `0`.** -/
def RibbonSelInclWidthZero : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → IsRibbon χ.D →
    ∀ {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells →
    ∀ (PH : Profile (r + 1)), PF.schur = PH.schur → ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1, χ.ω.width = 0 →
      SelInclConcl PH χ.ω.width p M' hw0

/-- **`RibbonSelIncl` at positive width when some internal head of the mate spans** (a nonzero
corner at an internal head in one of the two readings). -/
def RibbonSelInclSpanning : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → IsRibbon χ.D →
    ∀ {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells →
    ∀ (PH : Profile (r + 1)), PF.schur = PH.schur → ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1, 0 < χ.ω.width →
    ∀ hm : Prof.span PH = Prof.span PF, ¬ NoSpanMate PF PH hm p χ.ω.width (span χ.D) →
      SelInclConcl PH χ.ω.width p M' hw0

/-- **The inputs of the nonspanning case split at the head `1`**: the owner of the terminal copy
and the other colors of the span `d` of a signature occurring once (`UniqueEndInputs`), and the
owner of the terminal unit (`UnitInputs`), on the boards of the mate or of its half-turn according
to the read of the source that carries the signature. -/
def RibbonNonspanningInputs : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → IsRibbon χ.D →
    ∀ {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells →
    ∀ (PH : Profile (r + 1)), PF.schur = PH.schur → 0 < χ.ω.width →
    ∀ hm : Prof.span PH = Prof.span PF, NoSpanMate PF PH hm p χ.ω.width (span χ.D) →
    ∀ {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
      (_ : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
      (_ : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH
        IH) (eF : CF ≃ IF) (eH : CH ≃ IH),
    (∀ (s : Lambda) (d : ℕ), Prime s → 0 < d → d ≤ χ.ω.width → ColorSpan s d →
      (∀ d', d < d' → d' ≤ χ.ω.width →
        ¬ ReadSig (Prof.properPaddedInverse PF) (1 * p) d' ∧
          ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (1 * p) d') →
      (∀ j, 1 ≤ j → j < span χ.D →
        startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1) →
      (1 * p ∉ startsColor eF s → UniqueEndInputs eH s p χ.ω.width (span χ.D) d) ∧
      (1 * p ∈ startsColor eF s → ∀ R : RotBoards PF PH hm,
        UniqueEndInputs R.eH s p χ.ω.width (span χ.D) d)) ∧
    ((1 * p ∉ startsColor eF 1 → UnitInputs eH χ.ω.width) ∧
      (1 * p ∈ startsColor eF 1 → ∀ R : RotBoards PF PH hm, UnitInputs R.eH χ.ω.width))

/-- **`RibbonSelIncl` from the alternatives.**  Width `0`; positive width with a spanning internal
head of the mate; positive width with no spanning internal head, where the case split at the head
`1` (all internal heads of the source are one neutral choice) gives the inclusions at every internal
window from `RibbonNonspanningInputs`. -/
theorem ribbonSelIncl_of_alternatives (h0 : RibbonSelInclWidthZero) (hsp : RibbonSelInclSpanning)
    (hin : RibbonNonspanningInputs) : RibbonSelIncl := by
  classical
  intro F χ p hχ hF hD r PF v hFeq PH hS M' hM' hw0
  by_cases hw : χ.ω.width = 0
  · exact h0 F χ p hχ hF hD PF v hFeq PH hS hM' hw0 hw
  have hwpos : 0 < χ.ω.width := Nat.pos_of_ne_zero hw
  have hm : Prof.span PH = Prof.span PF := by
    have hsp' : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
      span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
        (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    have h1 := Prof.span_cells (P := PF)
    have h2 := Prof.span_cells (P := PH)
    unfold Prof.span
    omega
  by_cases hns : NoSpanMate PF PH hm p χ.ω.width (span χ.D)
  swap
  · exact hsp F χ p hχ hF hD PF v hFeq PH hS hM' hw0 hwpos hm hns
  obtain ⟨-, -, hM2, -, -⟩ := chart_loss_data hχ hF PF PH v hFeq hS hm
  obtain ⟨CF, IF, CH, IH, hF0, hH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF0)
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH0)
  obtain ⟨hU, hUnit⟩ := hin F χ p hχ hF hD PF v hFeq PH hS hwpos hm hns hF0 hH0 eF eH
  exact ribbonSelIncl_of_cases hχ hF hD PF PH v hFeq hS hm hwpos hM' hw0 hns hF0 hH0 eF eH heF
    (padded_col_le_row hF0 eF heF) heH (padded_col_le_row hH0 eH heH) (t := 1) le_rfl (by omega)
    hU hUnit

end SkewRestorationClock.Domino
