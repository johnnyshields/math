/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeHeadLineChart.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeHeadNeutralAssembly
import SkewRestorationClock.Grid.LineOfAction
import SkewRestorationClock.Grid.PaddedCount
import SkewRestorationClock.Grid.EndCutsLt

/-!
# `FreeHeadLineInputs` from the cuts of the free square, the action and the positive rows

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch`: a free head is one of the two
neutral choices.  `FreeHeadActionRows` lists what remains of `FreeHeadLineInputs` for a chart source after the
general results of this development: the two cuts of the free square (`FreeHeadCuts`), the action of the head on
`R_0` equal to that of a native neutral projection (the output of `lem:free-action`) and the native positive
output rows of the head.  Everything else in `FreeHeadLineInputs` is proved here: the end cuts at `w + 1` and
`M p` (`chart_source_end_cuts_of_lt`), the counts of the initial cap (`initialCap_counts_of_padded`), the
identification of the end boards with the cap table (`headLists_zero_flags`, `headLists_last_flags`), the inclusions
of `lem:include` and the terminal agreements (`nativeLineData_of_chart_cuts_rows`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Compensation
  PowerSeries Matrix

/-- **The residual input of the line condition at a free head of a chart source**: the two cuts of the free
square, the action of the head on `R_0` and its native positive output rows, for the explicit end boards. -/
def FreeHeadActionRows : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ j, 1 ≤ j → j < span χ.D →
        (∀ a l, LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
        ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
          Prof.span PH = span χ.D * p + χ.ω.width →
          ∀ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C →
            headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width 0 = slotHead cs s t R C 0 1 →
            headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width (span χ.D) =
              slotHead cs s t R C 1 0 →
            (IsCut (Prof.properPaddedInverse PH) (j * p) ∧
              IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1))) ∧
            ∀ L₀ : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField,
              IsPaddedInverse (mulMat χ.ω.width jtSeries) L₀
                (Finset.univ.filter fun c : Fin (χ.ω.width + 1) =>
                  (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
                (Finset.univ.filter fun r : Fin (χ.ω.width + 1) =>
                  (r : ℕ) ∈ (slotHead cs s t R C 0 0).1) →
              (∀ x, rhoRow χ.ω.width (jtSeries *
                  unitU χ.ω.width (Operators.blk (Prof.properPaddedInverse PH) 0 0 (χ.ω.width + 1))
                    jtSeries *
                  unitU χ.ω.width (antiT (Operators.blk (Prof.properPaddedInverse PH)
                    (span χ.D * p) (span χ.D * p) (χ.ω.width + 1))) jtSeries) ⬝ᵥ x = 0 →
                projOpOf (Operators.blk (Prof.properPaddedInverse PH) (j * p) (j * p)
                    (χ.ω.width + 1)) jtSeries
                  (unitU χ.ω.width (Operators.blk (Prof.properPaddedInverse PH) 0 0
                    (χ.ω.width + 1)) jtSeries) *ᵥ x =
                projOpOf L₀ jtSeries
                  (unitU χ.ω.width (Operators.blk (Prof.properPaddedInverse PH) 0 0
                    (χ.ω.width + 1)) jtSeries) *ᵥ x) ∧
              (∀ i : Fin (χ.ω.width + 1), i ≠ 0 → ∀ k,
                projOpOf (Operators.blk (Prof.properPaddedInverse PH) (j * p) (j * p)
                    (χ.ω.width + 1)) jtSeries
                  (unitU χ.ω.width (Operators.blk (Prof.properPaddedInverse PH) 0 0
                    (χ.ω.width + 1)) jtSeries) i k =
                projOpOf L₀ jtSeries
                  (unitU χ.ω.width (Operators.blk (Prof.properPaddedInverse PH) 0 0
                    (χ.ω.width + 1)) jtSeries) i k)

/-- **`FreeHeadLineInputs` from `FreeHeadActionRows`.** -/
theorem freeHeadLineInputs_of_action_rows (hAR : FreeHeadActionRows) : FreeHeadLineInputs := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hfree r PH v hHv hspP cs s t R C hb hI hT b1 b2 b3 b4
  obtain ⟨hcuts, hrest⟩ := hAR n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hfree PH v hHv hspP cs s t R C
    hb hI hT
  obtain ⟨m, P₁, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : P₁.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = P₁.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq P₁ PH hS'
  obtain rfl : m = r := by omega
  have hch : χ.IsChartOf P₁.cells := by
    obtain ⟨t', ht⟩ := hF
    refine ⟨-u + t', ?_⟩
    rw [eq_translate_symm hu, ht, SkewGluing.translate_translate]
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hspP₁ : Prof.span P₁ = span χ.D * p + χ.ω.width := by
    have : span P₁.cells = span F := by rw [hu, SkewGluing.span_translate]
    exact (Prof.span_cells (P := P₁)).symm.trans (this.trans hspF)
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  obtain ⟨⟨e1, -⟩, -, -, ⟨e4, -⟩⟩ := chart_source_end_cuts_of_lt (M' := M') (P₁ := P₁) (P₂ := PH) hS' hχ.1 hch hχ.2
    rfl hp2 (by omega) hwp (by rw [← hM']; exact (Prof.span_cells (P := P₁)).trans hspP₁)
  rw [← hM'] at e4
  have hpos : 0 < span χ.D * p := Nat.mul_pos (by omega) (by omega)
  -- the initial block
  have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
  have hlt : χ.ω.width < Prof.span PH := by omega
  have hA := isPaddedInverse_blk (Prof.isPaddedInverse_properPaddedInverse PH) hw0 (Cell.isCut_zero _)
    (by simpa using e1)
  have hz := headLists_zero_flags PH (p := p) hw0 hlt
  rw [hI] at hz
  obtain ⟨cI, fI⟩ := initialCap_counts_of_padded hA (zero_notMem_winSel_cols PH hw0)
  refine ⟨hcuts.1, hcuts.2, by rw [hz]; exact cI, fun x => by rw [hz]; exact fI x, ?_⟩
  exact nativeLineData_of_chart_cuts_rows PH hb hspP.symm hpos e1 e4 hI hT
    (fun L₀ h₀ => (hrest L₀ h₀).1) (fun L₀ h₀ => (hrest L₀ h₀).2)

/-- **`FreeHeadIsNative` from `prop:admission` and `FreeHeadActionRows`.** -/
theorem freeHeadIsNative_of_action_rows (hadm : PropAdmission) (hAR : FreeHeadActionRows) :
    FreeHeadIsNative :=
  freeHeadIsNative_of_line_inputs hadm (freeHeadLineInputs_of_action_rows hAR)

end SkewRestorationClock.Grid
