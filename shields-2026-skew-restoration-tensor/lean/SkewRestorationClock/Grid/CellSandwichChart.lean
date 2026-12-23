/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CellSandwichChart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.NonribbonPrivateInduction
import SkewRestorationClock.Domino.CellSandwichNoncell

/-!
# The sandwich of the cell components from a legal mark with the windows of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`) and the proof of `thm:pitch`: "every full head support contains the terminal support of `K`
and is contained in its initial support".

`cellSandwich_of_mark`: a legal mark `ω` of pitch `p` whose inner has span `p + w` and the end windows of `H`
gives `CellSandwich E H p w` for every `E`: a connected `Y` of span `p + w` with the windows of `H` is a translate
of `ω.E`, and the inner of a legal mark has its terminal support inside its initial one.

`PropAdmission`: `prop:admission` at positive width (every large component of the mate a cell: its cells admit a
legal mark).  `cellSandwichInputInd_of_propAdmission`: `CellSandwichInput`, with the induction hypothesis, from
`PropAdmission`: at width zero the mark is the horizontal empty mark; otherwise the mark of a chart of an
occurrence (case of a longer component) or `PropAdmission` (all components cells).
`nonribbon_headLayoutP_of_inputs_ind`: `NonribbonHeadLayoutP` from that and `FreeHeadsBetweenInput`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Cell PowerSeries

/-- **The sandwich of a cell from a legal mark with the windows of the mate.** -/
theorem cellSandwich_of_mark {ω : MarkedInner} {H : Diagram} {p w : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hspE : span ω.E = p + w) (hp2 : 2 ≤ p) (hwin : WindowsAgree p ω.E H)
    (E : Diagram) : CellSandwich E H p w := by
  intro Y hY hsY hAY _
  have hwid : ω.width = w := by
    have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hp, hspE] at h
    exact_mod_cast (by omega : (ω.width : ℤ) = w)
  have hE : IsConnectedSkew ω.E := hω.1.1
  have hw : w < p := hwid ▸ (Strip.width_lt_of_legal hω hp)
  obtain ⟨δ, hδ⟩ := eq_translate_of_windowsAgree hE hY hw hspE (by omega) hwin hAY
  obtain ⟨-, -, hT⟩ := Cell.terminalInInitial_of_legal hω hp hwid hp2
  rw [hδ]
  exact Ribbon.ySandwich_of_admission (terminalInInitial_translate hE hspE δ hT)

/-- **`prop:admission` at positive width**: when every large component of a Schur mate of the source of a
nonribbon chart of width `w > 0` has span `p + w`, its cells admit a legal mark of pitch `p` and width `w`. -/
def PropAdmission : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
    ¬ IsRibbon χ.D → 0 < χ.ω.width →
    ∀ (m : ℕ) (P₁ P₂ : Profile (m + 1)) (u : ℤ × ℤ),
      F = translate u P₁.cells → P₂.schur = P₁.schur →
      (∀ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        B - A = p + χ.ω.width) →
      ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        ∀ (S : Setting p χ.ω.width (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
          k ≤ S.O₂.r → AdmitsLegalMark p χ.ω.width (S.cellOf k)

/-- `PropAdmission` is `CellOnlyAdmission` without the restriction `w + 2 ≤ p`. -/
theorem cellOnlyAdmission_of_propAdmission (h : PropAdmission) : CellOnlyAdmission :=
  fun F χ p hχ hF hD hpos _ m P₁ P₂ u hu hS hcells A B h0 hl S k hk1 hk2 =>
    h F χ p hχ hF hD hpos m P₁ P₂ u hu hS hcells A B h0 hl S k hk1 hk2

/-- **`CellSandwichInput`, with the induction hypothesis in the premise.** -/
def CellSandwichInputInd : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F →
        ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
          CellSandwich χ.ω.E PH.cells p χ.ω.width

/-- **`FreeHeadsBetweenInput`, with the induction hypothesis in the premise.** -/
def FreeHeadsBetweenInputInd : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ j, 1 ≤ j → j < span χ.D →
        (∀ a l, LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
        ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
          ∀ (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
            (hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1)
            (hbm : span χ.D * p + χ.ω.width = Prof.span PH),
            Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
              (Finset.univ.image (Prof.properRow PH)) (j * p) (span χ.D * p) χ.ω.width hbm hw0 hws

/-- **`CellSandwichInput` from the induction and `prop:admission`.** -/
theorem cellSandwichInputInd_of_propAdmission (hadm : PropAdmission) : CellSandwichInputInd := by
  intro n ih F χ p hχ hF hn hD H hH hS r PH v hHv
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
  obtain ⟨-, -, -, hp2, -⟩ := hχ.span_data hF
  obtain ⟨-, ω, hω, hper, hspan, hwin⟩ :=
    privateCalibrationInputs_of_induction hS' hχ.1 hch hχ.2 rfl hD (hcard ▸ ih)
      (fun hcells A B h0 hl S k hk1 hk2 => by
        rcases Nat.eq_zero_or_pos χ.ω.width with h0w | hpos
        · refine admitsLegalMark_of_width_zero h0w (connected_cellOf S hk1 hk2) ?_
          have e : span (S.cellOf k) = B - A := by
            obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
            rw [S.span_cellOf (i + 1) hk2, if_neg (by omega)]
          rw [e]; exact hcells A B h0 hl
        · exact hadm F χ p hχ hF hD hpos m P₁ PH u hu hS'.symm hcells A B h0 hl S k hk1 hk2)
  exact cellSandwich_of_mark hω hper hspan hp2 hwin χ.ω.E

/-- **`NonribbonHeadLayoutP` from the sandwich of the cells (with the induction hypothesis) and
`FirstHeadBetween` at the free heads.** -/
theorem nonribbon_headLayoutP_of_inputs_ind (hC : CellSandwichInputInd)
    (hB : FreeHeadsBetweenInputInd) :
    NonribbonHeadLayoutP := by
  intro n ih F χ p hχ hF hn hD H hH hS
  refine ⟨fun a l => LargeMateComp H p χ.ω.width a l, ?_,
    fun j hj1 hjM hfree {r} PH v hHeq hw0 hws hbm =>
      hB n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hfree PH v hHeq hw0 hws hbm⟩
  intro a l hl j haj hjl
  obtain ⟨r, PH, v, hHeq, A, B, h0, hlarge, hAa, hBb⟩ := hl
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  obtain ⟨m, PF, u, hFeq⟩ := hFc.exists_profile
  have hrows : m = r + 1 := by
    have h1 : numRows F = m + 1 := by rw [hFeq]; exact numRows_translate_cells PF u
    have h2 : numRows H = r + 1 + 1 := by rw [hHeq]; exact numRows_translate_cells PH v
    have := numRows_eq_of_cellSchur_eq hH hFc hS
    omega
  subst hrows
  have hSch : PF.schur = PH.schur := by
    have h1 : cellSchur F = PF.schur := by rw [hFeq, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur H = PH.schur := by rw [hHeq, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2, hS]
  obtain ⟨t, ht⟩ := hF
  have hPF : PF.cells = translate (-u + t) χ.parent := by
    rw [eq_translate_symm hFeq, ht, translate_translate_eq]
  obtain ⟨a', l', hl1, hA', hB', hcov⟩ := covered_of_mate_component hχ rfl hPF hSch
    (hC n ih F χ p hχ ⟨t, ht⟩ hn hD H hH hS PH v hHeq) h0 hlarge
  have hpp : 0 < p := by
    obtain ⟨-, -, -, hp2, -⟩ := hχ.span_data ⟨t, ht⟩
    omega
  have haa : a = a' := Nat.eq_of_mul_eq_mul_right hpp (by rw [← hAa, hA'])
  have hll : l = l' := by
    have : (a + l) * p = (a' + l') * p := by
      have := hBb.symm.trans hB'
      omega
    have := Nat.eq_of_mul_eq_mul_right hpp this
    omega
  subst haa; subst hll
  have hcard : χ.parent.card = n := by
    rw [← hn, ht, card_translate]
  have := coveredHeadAtP_translate PH.isConnectedSkew_cells v (hcov j haj hjl)
  rw [hcard] at this
  rwa [← hHeq] at this

/-- **`NonribbonHeadLayoutP` from `prop:admission` and `FirstHeadBetween` at the free heads.** -/
theorem nonribbon_headLayoutP_of_propAdmission (hadm : PropAdmission)
    (hB : FreeHeadsBetweenInputInd) :
    NonribbonHeadLayoutP :=
  nonribbon_headLayoutP_of_inputs_ind (cellSandwichInputInd_of_propAdmission hadm) hB

end SkewRestorationClock.Grid
