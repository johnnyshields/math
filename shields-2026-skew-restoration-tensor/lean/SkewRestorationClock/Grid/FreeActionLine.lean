/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionLine.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.CapIdentChart
import SkewRestorationClock.Ribbon.WindowLists

/-!
# A free head on the native line has the head lists of a neutral choice

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, then `eq:flags`: "any actual cut projection on the affine line between these two choices is
one of them, by a differing indicator after undoing the gauges").

`headLists_native_of_line`: for the proper board of a profile `PH` of span `M p + w`, a free head `j` with the two
cuts of its square, two padded inverses `L₀`, `L₁` of `mulMat w jtSeries` (the neutral choices) with different flags
whose lists are the neutral lists `Z₀`, `Z₁` of a cap table, gauges `Gl`, `Gr` with inverses, and the line condition
(the projection of the head and that of `L₁` differ from that of `L₀` by multiples of one matrix `E`, the second by a
nonzero one), the head lists of the closed words at `j` are `Z₀` or `Z₁`.  The line condition is the output of
`lem:free-action`.

`FreeHeadIsNative_of_mark`: `FreeHeadIsNative` for a chart source from `PropAdmission`, the cap table of the mark
(`capIdentification_of_mark`), and the neutral property of the head at every cap table with the caps of the mate.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Compensation PowerSeries

theorem headLists_native_of_line {r p w M j : ℕ} (PH : Profile (r + 1)) (hp : 0 < p) (hj1 : 1 ≤ j)
    (hjM : j < M) (hsp : Prof.span PH = M * p + w)
    (hws : j * p + (w + 1) ≤ Prof.span PH + 1)
    (c1 : IsCut (Prof.properPaddedInverse PH) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)))
    {L₀ L₁ Gl Gr Gl' Gr' E : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {C₀ I₀ C₁ I₁ : Finset (Fin (w + 1))}
    (h₀ : IsPaddedInverse (mulMat w jtSeries) L₀ C₀ I₀)
    (h₁ : IsPaddedInverse (mulMat w jtSeries) L₁ C₁ I₁) (hne : C₀ ≠ C₁ ∨ I₀ ≠ I₁)
    (hGl : Gl' * Gl = 1) (hGr : Gr * Gr' = 1) {d e : LambdaField} (hd : d ≠ 0)
    (h10 : Gl * L₁ * Gr - Gl * L₀ * Gr = d • E)
    (hh0 : Gl * Operators.blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) * Gr -
      Gl * L₀ * Gr = e • E)
    (Z₀ Z₁ : Finset ℕ × Finset ℕ)
    (hZ₀ : (I₀.map Fin.valEmbedding, C₀.map Fin.valEmbedding) = Z₀)
    (hZ₁ : (I₁.map Fin.valEmbedding, C₁.map Fin.valEmbedding) = Z₁) :
    headLists (wordX PH.cells) (wordY PH.cells) p w j = Z₀ ∨
      headLists (wordX PH.cells) (wordY PH.cells) p w j = Z₁ := by
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := PH)
  have hblk := isPaddedInverse_blk hH hws c1 c2
  have hlt : j * p + w < Prof.span PH := by
    have : j * p < M * p := Nat.mul_lt_mul_of_pos_right hjM hp
    omega
  have hpos : 0 < j * p := Nat.mul_pos (by omega) hp
  have hr := winSel_rows_map PH hws hlt
  have hc := winSel_cols_map PH hws hpos
  have hfl := headFlags_native_of_line hGl hGr hblk h₀ h₁ hne hd h10 hh0
  have e1 : headLists (wordX PH.cells) (wordY PH.cells) p w j =
      ((winSel (j * p) w hws (Finset.univ.image (Prof.properRow PH))).map Fin.valEmbedding,
        (winSel (j * p) w hws (Finset.univ.image (Prof.properCol PH))).map Fin.valEmbedding) := by
    rw [hr, hc]
  have hs1 : winSel (j * p) w hws (Finset.univ.image (Prof.properRow PH)) =
      Finset.univ.filter fun x => winEmb (j * p) w hws x ∈ Finset.univ.image (Prof.properRow PH) := rfl
  have hs2 : winSel (j * p) w hws (Finset.univ.image (Prof.properCol PH)) =
      Finset.univ.filter fun x => winEmb (j * p) w hws x ∈ Finset.univ.image (Prof.properCol PH) := rfl
  rw [e1]
  rcases hfl with ⟨hC, hI⟩ | ⟨hC, hI⟩
  · left; rw [← hZ₀]; unfold winSel at *; rw [hI, hC]
  · right; rw [← hZ₁]; unfold winSel at *; rw [hI, hC]

/-- **The head at a free head is a neutral choice of every cap table with the end lists of the mate.** -/
def FreeHeadNeutral : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ j, 1 ≤ j → j < span χ.D →
        (∀ a l, LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
        ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
          ∀ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C →
            headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width 0 = slotHead cs s t R C 0 1 →
            headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width (span χ.D) =
              slotHead cs s t R C 1 0 →
            (headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width j = slotHead cs s t R C 0 0 ∨
              headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width j = slotHead cs s t R C 1 1)

/-- **`FreeHeadIsNative` from `prop:admission` and the neutral property of the head**: the cap table of the
end heads comes from the mark (`capIdentification_of_mark`). -/
theorem freeHeadIsNative_of_neutral (hadm : PropAdmission) (hN : FreeHeadNeutral) :
    FreeHeadIsNative := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hfree r PH v hHv
  obtain ⟨m, P₁, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : P₁.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = P₁.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq P₁ PH hS'
  obtain rfl : m = r := by omega
  have hch : χ.IsChartOf P₁.cells := by
    obtain ⟨t, ht⟩ := hF
    refine ⟨-u + t, ?_⟩
    rw [eq_translate_symm hu, ht, SkewGluing.translate_translate]
  have hcard : P₁.cells.card = n := by rw [← hn, hu, card_translate]
  obtain ⟨hIH, ωK, hωK, hperK, hKspan, hKwin⟩ :=
    privateCalibrationInputs_of_induction hS' hχ.1 hch hχ.2 rfl hD (hcard ▸ ih)
      (fun hcells A B h0 hl S k hk1 hk2 => by
        rcases Nat.eq_zero_or_pos χ.ω.width with h0w | hpos
        · refine admitsLegalMark_of_width_zero h0w (connected_cellOf S hk1 hk2) ?_
          have e : span (S.cellOf k) = B - A := by
            obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
            rw [S.span_cellOf (i + 1) hk2, if_neg (by omega)]
          rw [e]; exact hcells A B h0 hl
        · exact hadm F χ p hχ hF hD hpos m P₁ PH u hu hS'.symm hcells A B h0 hl S k hk1 hk2)
  obtain ⟨hspF, -, hM2, hp2, -⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hspP₁ : Prof.span P₁ = span χ.D * p + χ.ω.width := by
    have : span P₁.cells = span F := by rw [hu, SkewGluing.span_translate]
    exact (Prof.span_cells (P := P₁)).symm.trans (this.trans hspF)
  have hspP : Prof.span PH = span χ.D * p + χ.ω.width :=
    (span_eq_of_schur_eq' PH P₁ hS'.symm).trans hspP₁
  obtain ⟨cs, s, t, R, C, hb, hI, hT⟩ := capIdentification_of_mark (M := span χ.D) hωK hperK
    hKspan hp2 PH.isConnectedSkew_cells
    ((Prof.span_cells (P := PH)).trans hspP) (by omega) hKwin
  exact ⟨cs, s, t, R, C, hb, hI, hT, hN n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hfree PH v hHv cs s t R C hb hI hT⟩

end SkewRestorationClock.Grid
