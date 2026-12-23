/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeHeadNeutralAssembly.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.NativeDiff
import SkewRestorationClock.Grid.FreeActionLine
import SkewRestorationClock.Grid.CapIdentChart

/-!
# A free head is native: the assembly

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`) and the proof of `thm:pitch` ("On a free head the preceding argument gives one of the two neutral
choices").

`headNeutral_of_inputs`: at a free head `j` of the proper board of a profile `PH` of span `M p + w` with the two
cuts of its square, the cap table `(cs, s, t, R, C)` of the end heads and the initial cap of the window `0`
(`|cols| = |rows| + 1`, `rows(x) + 1 ≤ cols(x)`), the head lists at `j` are `slotHead … 0 0` or `slotHead … 1 1`,
from one explicit list of inputs (`NativeLineData`): for the two neutral padded inverses `L₀`, `L₁` (which exist,
`exists_native_padded`) a gauge `U`, an initial head `I` and a terminal head `T` with

* the two `InitialCap`s (the neutrals agree with `I` off the first row),
* the two terminal agreements (`T x = P_{L_i} x` on `R_0 = ker ρ_W`),
* the output of `lem:free-action` for the head: its gauged projection differs from `P_{L₀}` by a multiple of `E_0`.

The proof is `native_projection_diff` (the two neutrals differ by a nonzero multiple of `E_0`) followed by
`headLists_native_of_line` (the line step of `eq:flags`).  `freeHeadNeutral_of_data` states `FreeHeadNeutral` from
this data at every free head.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Compensation
  PowerSeries Matrix

theorem map_filter_val {w : ℕ} (S : Finset ℕ) (hS : ∀ s ∈ S, s < w + 1) :
    (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ S).map Fin.valEmbedding = S := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hx; exact ⟨⟨x, hS x hx⟩, hx, rfl⟩

/-- The two neutral lists of a base differ. -/
theorem neutral_lists_ne {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hb : IsBase cs s t R C) :
    slotHead cs s t R C 0 0 ≠ slotHead cs s t R C 1 1 := by
  cases cs with
  | a =>
    obtain ⟨hs, ht⟩ := hb
    obtain ⟨-, h00, h11, -⟩ := capTable_HH (s := s) (t := t) hs ht
    rw [h00, h11]; intro h
    have := congrArg (fun z => s ∈ z.1) h
    simp [hs] at this
  | b =>
    obtain ⟨ht, hs⟩ := hb
    obtain ⟨-, h00, h11, -⟩ := capTable_VV (s := s) (t := t) ht hs
    rw [h00, h11]; intro h
    have := congrArg (fun z => t ∈ z.1) h
    simp [ht] at this
  | c =>
    obtain ⟨hs, ht⟩ := hb
    obtain ⟨-, h00, h11, -⟩ := capTable_HV (s := s) (t := t) (C := C) hs ht
    rw [h00, h11]; intro h
    have := congrArg (fun z => t ∈ z.1) h
    simp [ht] at this
  | d =>
    obtain ⟨ht, hs⟩ := hb
    obtain ⟨-, h00, h11, -⟩ := capTable_VH (s := s) (t := t) (R := R) ht hs
    rw [h00, h11]; intro h
    have := congrArg (fun z => s ∈ z.2) h
    simp [hs] at this

/-- **The data of `lem:free-action` at a free head**: for the neutral padded inverses `L₀`, `L₁`, the gauge `U`,
the initial head `I` and the terminal head `T`. -/
def NativeLineData {r p w : ℕ} (PH : Profile (r + 1)) (j : ℕ) (W U : LambdaField⟦X⟧)
    (I T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (Z₀ Z₁ : Finset ℕ × Finset ℕ) : Prop :=
  ∀ L₀ L₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
    IsPaddedInverse (mulMat w jtSeries) L₀
      (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ Z₀.2)
      (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ Z₀.1) →
    IsPaddedInverse (mulMat w jtSeries) L₁
      (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ Z₁.2)
      (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ Z₁.1) →
    InitialCap I (projOpOf L₀ jtSeries U) ∧ InitialCap I (projOpOf L₁ jtSeries U) ∧
    (∀ x, rhoRow w W ⬝ᵥ x = 0 → T *ᵥ x = projOpOf L₀ jtSeries U *ᵥ x) ∧
    (∀ x, rhoRow w W ⬝ᵥ x = 0 → T *ᵥ x = projOpOf L₁ jtSeries U *ᵥ x) ∧
    ∃ e : LambdaField, projOpOf (Operators.blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1))
      jtSeries U - projOpOf L₀ jtSeries U = e • E0 w W

theorem headNeutral_of_inputs {r p w M j : ℕ} (PH : Profile (r + 1)) (hp : 0 < p) (hj1 : 1 ≤ j)
    (hjM : j < M) (hsp : Prof.span PH = M * p + w) (hws : j * p + (w + 1) ≤ Prof.span PH + 1)
    (c1 : IsCut (Prof.properPaddedInverse PH) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hb : IsBase cs s t R C)
    (hR : ∀ r ∈ R, r < w + 1) (hC : ∀ c ∈ C, c < w + 1) (hs : s < w + 1) (ht : t < w + 1)
    (hcI : (slotHead cs s t R C 0 1).2.card = (slotHead cs s t R C 0 1).1.card + 1)
    (hfI : ∀ x, prefixCount (slotHead cs s t R C 0 1).1 x + 1 ≤ prefixCount (slotHead cs s t R C 0 1).2 x)
    {W U : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (hU : constantCoeff U ≠ 0)
    (hHU : constantCoeff (jtSeries * U) ≠ 0)
    {I T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hdata : NativeLineData (p := p) PH j W U I T (slotHead cs s t R C 0 0) (slotHead cs s t R C 1 1)) :
    headLists (wordX PH.cells) (wordY PH.cells) p w j = slotHead cs s t R C 0 0 ∨
      headLists (wordX PH.cells) (wordY PH.cells) p w j = slotHead cs s t R C 1 1 := by
  obtain ⟨⟨L₀, h₀⟩, ⟨L₁, h₁⟩⟩ := exists_native_padded hb hR hC hs ht hcI hfI
  obtain ⟨c₀, c₁, t₀, t₁, e, he⟩ := hdata L₀ L₁ h₀ h₁
  obtain ⟨b0r, b0c⟩ := slotHead_lt (cs := cs) (x := 0) (y := 0) hR hC hs ht
  obtain ⟨b1r, b1c⟩ := slotHead_lt (cs := cs) (x := 1) (y := 1) hR hC hs ht
  have hne : (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2) ≠
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 1 1).2) ∨
      (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1) ≠
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 1 1).1) := by
    by_contra hcon
    push_neg at hcon
    apply neutral_lists_ne hb
    have a1 := congrArg (fun S => S.map Fin.valEmbedding) hcon.1
    have a2 := congrArg (fun S => S.map Fin.valEmbedding) hcon.2
    simp only [map_filter_val _ b0c, map_filter_val _ b1c, map_filter_val _ b0r,
      map_filter_val _ b1r] at a1 a2
    exact Prod.ext a2 a1
  obtain ⟨d, hd, hdiff⟩ := native_projection_diff hW hU hHU h₀ h₁ hne I T c₀ c₁ t₀ t₁
  refine headLists_native_of_line PH hp hj1 hjM hsp hws c1 c2 (L₀ := L₀) (L₁ := L₁)
    (Gl := mulMat w U⁻¹) (Gr := mulMat w (jtSeries * U)) (Gl' := mulMat w U)
    (Gr' := mulMat w (jtSeries * U)⁻¹) (E := E0 w W) (d := d) (e := e) h₀ h₁ hne ?_ ?_ hd ?_ ?_ _ _ ?_ ?_
  · rw [← mulMat_mul, PowerSeries.mul_inv_cancel U hU, mulMat_one]
  · rw [← mulMat_mul, PowerSeries.mul_inv_cancel _ hHU, mulMat_one]
  · exact hdiff
  · exact he
  · rw [map_filter_val _ b0c, map_filter_val _ b0r]
  · rw [map_filter_val _ b1c, map_filter_val _ b1r]

/-- **The explicit list of inputs behind a native free head of a chart source.**  For a free head `j` of the mate `PH`
(of span `M p + w`) and a cap table of its end heads with bounded lists: the two cuts of the free square, the
cardinality and prefix facts of the initial cap, and a series `W` (`constantCoeff ≠ 0`), a gauge `U`, an initial head
`I` and a terminal head `T` with `NativeLineData`. -/
def FreeHeadLineInputs : Prop :=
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
            s < χ.ω.width + 1 → t < χ.ω.width + 1 → (∀ r ∈ R, r < χ.ω.width + 1) →
            (∀ c ∈ C, c < χ.ω.width + 1) →
            IsCut (Prof.properPaddedInverse PH) (j * p) ∧
            IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) ∧
            (slotHead cs s t R C 0 1).2.card = (slotHead cs s t R C 0 1).1.card + 1 ∧
            (∀ x, prefixCount (slotHead cs s t R C 0 1).1 x + 1 ≤
              prefixCount (slotHead cs s t R C 0 1).2 x) ∧
            ∃ (W U : LambdaField⟦X⟧) (I T : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
              LambdaField), constantCoeff W ≠ 0 ∧ constantCoeff U ≠ 0 ∧
              constantCoeff (jtSeries * U) ≠ 0 ∧
              NativeLineData (p := p) PH j W U I T (slotHead cs s t R C 0 0) (slotHead cs s t R C 1 1)

/-- **`FreeHeadIsNative` from `prop:admission` and the explicit list `FreeHeadLineInputs`.** -/
theorem freeHeadIsNative_of_line_inputs (hadm : PropAdmission) (hL : FreeHeadLineInputs) :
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
  obtain ⟨cs, s, t, R, C, hb, hI, hT, b1, b2, b3, b4⟩ := capIdentification_of_mark_bdd
    (M := span χ.D) hωK hperK hKspan hp2 PH.isConnectedSkew_cells
    ((Prof.span_cells (P := PH)).trans hspP) (by omega) hKwin
  obtain ⟨c1, c2, hcI, hfI, W, U, I, T, hW, hU, hHU, hdata⟩ :=
    hL n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hfree PH v hHv hspP cs s t R C hb hI hT b1 b2 b3 b4
  refine ⟨cs, s, t, R, C, hb, hI, hT, ?_⟩
  exact headNeutral_of_inputs PH (by omega) hj1 hjM hspP
    (by have : j * p ≤ span χ.D * p := Nat.mul_le_mul_right p hjM.le
        omega) c1 c2 hb b3 b4 b1 b2 hcI hfI hW hU hHU hdata

end SkewRestorationClock.Grid
