/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionA1Rot.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionTermChart3
import SkewRestorationClock.Grid.FreeActionCapTie
import SkewRestorationClock.Grid.FreeActionA1Layout
import SkewRestorationClock.Grid.FreeActionGridQ
import SkewRestorationClock.Grid.FreeActionMarkChoice
import SkewRestorationClock.Grid.FreeActionStripReg
import SkewRestorationClock.Grid.CapIdentChart
import SkewRestorationClock.Domino.RotateStrip
import SkewRestorationClock.Strip.RowOuter

/-!
# `lem:free-action` at the head `a = 1`, `t ≥ 2`: the chart source and any Schur mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = 1`).

`lem_free_action_a1_rot`: as `lem_free_action_a1` with the half-turned mark; for a proper legal chart source `χ` of pitch `p` and width `w` over a connected
outer of span `M`, any Schur mate `P₂`, a positive component `[A, B]` of the mate with
`B - A ≥ 2 p + w` (`t ≥ 2`), the induction hypothesis `hIH`, the windows of the mark of the chart
against the mate, and the head `1` not covered by a large component of the mate, there are an end
`EL` over the mark of the chart and the slot data of the cap table such that for every padded inverse
`L₀` of the first neutral list and every `x ∈ ker ρ`, the principal head block at `p` of the mate's
projection acts on `x` as the native projection `P_{L₀}`.  No other input: the ends, the strip data
and the regularity facts are constructed (`exists_endData_row` over a row of span `M + t + 1`,
`normalBorder_loc_chart_source`, `a1_layout`, `stripGammaReg_strip`, `gridded_G_comp`,
`hY_of_endData`, `capIdentification_of_mark_bdd`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip SkewRestorationClock.Cell PowerSeries Matrix

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 8000000

theorem lem_free_action_a1_rot_tied {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ht2 : 2 * p + w ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hKwin : WindowsAgree p χ.ω.rotate.E P₂.cells)
    (hrot : WindowsAgree p χ.ω.E P₂.rotate.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ 1 ∧ 1 ≤ a₀ + l)) :
    ∃ EL : EndData p 1, EL.ω = χ.ω ∧
      ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R₀ C₀ : Finset ℕ), CapTie P₂ p w M cs s₀ t₀ R₀ C₀ ∧
        ∀ (L₀ : Matrix (Fin (EL.ω.width + 1)) (Fin (EL.ω.width + 1)) LambdaField)
          (_ : IsPaddedInverse (mulMat EL.ω.width jtSeries) L₀
            (Finset.univ.filter fun c : Fin (EL.ω.width + 1) =>
              (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
            (Finset.univ.filter fun r : Fin (EL.ω.width + 1) =>
              (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)),
        ∀ x, rhoRow EL.ω.width (endGram P₂ EL.ω.width M p) ⬝ᵥ x = 0 →
          projOpOf (Operators.blk (Prof.properPaddedInverse P₂) (1 * p) (1 * p)
              (EL.ω.width + 1))
            jtSeries (unitU EL.ω.width (endBoardInit P₂ EL.ω.width) jtSeries) *ᵥ x =
          projOpOf L₀ jtSeries
            (unitU EL.ω.width (endBoardInit P₂ EL.ω.width) jtSeries) *ᵥ x := by
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hlegK : χ.ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hperK : χ.ω.rotate.period = (p : ℤ) := (MarkedInner.period_rotate _).trans hωp
  have hKspan : span χ.ω.rotate.E = p + w := by
    have hspE : (span χ.ω.rotate.E : ℤ) = χ.ω.rotate.period + χ.ω.rotate.width := hlegK.1.span_eq
    rw [hperK, MarkedInner.width_rotate, hwid] at hspE
    exact_mod_cast hspE
  have hp0 : 0 < p := by omega
  -- the border and layout data
  obtain ⟨S, i, DL, DR, hi, hDL, hDR, hLs, hRs, AK, t, hAK, hst, ht1, hspAK, hspL, hspR,
    ⟨D₀, u₀, hD₀, hsD₀, hcellsQ⟩, -, -, hle, hsm, hP, hYc, hL, hR⟩ :=
    normalBorder_loc_chart_source (a := 1) hS hχ hch hper hwid hspD h0 hl hIH hlegK hperK hKspan hKwin
      (Or.inl rfl) hfree
  obtain ⟨hspan, -, hcut1, hcut2, c1, cH, -, c, r', hfe, hc, hcS, hr, hpS, hlt⟩ :=
    a1_layout hS hχ hch hper hwid hspD h0 hl ht2 hIH hlegK hperK hKspan hKwin hfree
  have ht2' : 2 ≤ t := by
    have : 2 * p ≤ t * p := by omega
    exact Nat.le_of_mul_le_mul_right this hp0
  have hf := S.hf
  have hSf := S.top_mem
  have hSv : (((B - A : ℕ).toPNat' : ℕ+) : ℕ) = B - A := PNat.toPNat'_coe (by omega)
  -- the row outer and the end data
  set N : ℕ := M + t + 1 with hN
  have hNpos : 0 < N := by omega
  have hRc := rowOuter_connected N hNpos
  have hspN := span_rowOuter N hNpos
  have hrowN : ∀ i, 1 ≤ i → i ≤ N → wordY (rowOuter N hNpos) i = 0 :=
    fun i h1 _ => wordY_rowOuter N hNpos i h1
  have hlegR : χ.ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hperR : χ.ω.rotate.period = (p : ℤ) := (MarkedInner.period_rotate _).trans hωp
  have hRrc : IsConnectedSkew (rotate (rowOuter N hNpos)) := SkewGluing.isConnectedSkew_rotate hRc
  have hsprN : span (rotate (rowOuter N hNpos)) = N := by rw [SkewGluing.span_rotate]; exact hspN
  have hrowNr := wordY_rotate_row hRc hspN hrowN
  have hDLs : 1 < span DL ∧ span DL < N := by rcases hspL with h | h <;> rw [h] <;> omega
  have hDRs : 1 < span DR ∧ span DR < N := by rcases hspR with h | h <;> rw [h] <;> omega
  obtain ⟨EL, hELω, hELA, hELR, hELN⟩ := exists_endData_row (p := p) (a := 1) (N := N)
    hω hωp (by omega) hDL hRc hspN hrowN hDLs.2 le_rfl hDLs.1
  obtain ⟨ER, hERω', hERA, hERR', hERN⟩ := exists_endData_row (p := p) (a := 1) (N := N)
    hlegR hperR (by omega) (SkewGluing.isConnectedSkew_rotate hDR) hRrc hsprN hrowNr
    (by rw [SkewGluing.span_rotate]; exact hDRs.2) le_rfl
    (by rw [SkewGluing.span_rotate]; exact hDRs.1)
  obtain ⟨EY, hEYω, hEYA, hEYR, hEYN⟩ := exists_endData_row (p := p) (a := 1) (N := N)
    hω hωp (by omega) (SkewGluing.isConnectedSkew_rotate hAK) hRc hspN hrowN
    (by rw [SkewGluing.span_rotate, hspAK]; omega) le_rfl
    (by rw [SkewGluing.span_rotate, hspAK]; omega)
  have hw2 : EL.ω.width = w := by rw [hELω]; exact hwid
  refine ⟨EL, hELω, ?_⟩
  have hw2c : (childω (Sum.inl EL : EndData p 1 ⊕ TermData (compProfile h0).schur p 1)).width = w :=
    hw2
  have hspP : Prof.span P₂ = M * p + EL.ω.width := by rw [hspan, hw2]
  have hspH : SkewGluing.span P₂.cells = M * p + w := by
    have h1 : SkewGluing.span P₂.cells = Prof.span P₂ := Prof.span_cells
    rw [h1, hspan]
  obtain ⟨cs, s₀, t₀, R₀, C₀, hbase, hI, hT, hcs, hct, hcR, hcC⟩ := capIdentification_of_mark_bdd (ω := χ.ω.rotate)
    (H := P₂.cells) (p := p) (w := w) (M := M) hlegK hperK hKspan hp2 P₂.isConnectedSkew_cells hspH
    (by omega) hKwin
  refine ⟨cs, s₀, t₀, R₀, C₀, ⟨hbase, hI, hT, hcs, hct, hcR, hcC⟩, ?_⟩
  intro L₀ h₀
  have hd : 1 * p + EL.ω.width = 1 * p + w := by rw [hw2]
  -- the board of the prime and its coarse data
  have hQS : (((B - A : ℕ).toPNat' : ℕ+) : ℕ) = SkewGluing.span (compProfile h0).cells := by
    have h1 : SkewGluing.span (compProfile h0).cells = Prof.span (compProfile h0) := Prof.span_cells
    rw [h1, span_compProfile, hSv]
  obtain ⟨EQ, hEQω, hEQA, hEQR, hEQN⟩ := exists_endData_row (p := p) (a := 1) (N := N)
    hlegR hperR (by omega) hD₀ hRrc hsprN hrowNr (by omega) le_rfl (by omega)
  obtain ⟨Lc', hLc'⟩ := Grid.EndData.exists_turn_inverse EQ
  have hMEQ : EQ.M = t := by rw [← EQ.hspA, hEQA]; exact hsD₀
  have hnQ : (B - A) - 1 * p + 1 ≤ EQ.M * p := by
    rw [hMEQ, hst]
    have h1 : p ≤ t * p := Nat.le_mul_of_pos_left p (by omega)
    omega
  have hgQ := gridded_G_comp EQ Lc' hLc' (compProfile h0) (v := u₀)
    (by rw [hEQω, hEQA]; exact hcellsQ) (n := (B - A) - 1 * p + 1) hnQ
  have eQ : gammaPair (EQ.ω.compose EQ.R) = gammaPair (EL.ω.compose EL.R) := by
    rw [hEQω, hEQR, hELω, hELR]; exact gammaPair_rotate_compose hω hRc
  rw [eQ] at hgQ
  have hgridQ : GriddedBelow p ((((B - A : ℕ).toPNat' : ℕ+) : ℕ) - 1 * p + 1)
      (gOf (Prof.span (compProfile h0)) jtSeries (Prof.properPaddedInverse (compProfile h0)) *
        (gammaPair (EL.ω.compose EL.R))⁻¹) := by
    rw [hSv]; exact hgQ
  -- the strip data of the end
  have hspL' : Prof.span (cellProfile (EL.ω.compose EL.R)).2 ≤ N * p + w := by
    rw [strip_span EL.hω EL.hp EL.hR, hELR, hspN, hw2]
  have hspY' : Prof.span (cellProfile (EY.ω.compose EY.R)).2 ≤ N * p + w := by
    rw [strip_span EY.hω EY.hp EY.hR, hEYR, hspN, hEYω, hwid]
  have hwK : EY.ω.width = EL.ω.width := by rw [hEYω, hELω]
  have hmark : (EY.ω = EL.ω ∧ EY.R = EL.R) ∨ (EY.ω = EL.ω.rotate ∧ EY.R = rotate EL.R) :=
    Or.inl ⟨by rw [hEYω, hELω], by rw [hEYR, hELR]⟩
  have hERω : ER.ω = EL.ω.rotate := by rw [hERω', hELω]
  have hERR : ER.R = rotate EL.R := by rw [hERR', hELR]
  have hgrid : GriddedBelow p (EL.ω.width + 1)
      (gammaPair (EY.ω.compose EY.R) * (gammaPair (EL.ω.compose EL.R))⁻¹) :=
    gammaPair_ratio_one (by omega) EL.hω EL.hR hmark
  have hreg := stripGammaReg_strip hf hfe hc hcS hr (l := 1) (a := 1) (m := N * p + w) EL.hω EL.hp
    EL.hf2 EL.hR EL.hspR EL.hRrow (by rw [hSv]; omega)
  have hLocU : LocSeries (compProfile h0).schur (1 * p + EL.ω.width)
      (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) := by rw [hd]; exact hP
  have hLocE : LocSeries (compProfile h0).schur (1 * p + EL.ω.width) (diagU (EY.ω.compose EY.A)) := by
    rw [hd, hEYω, hEYA]; rw [MarkedInner.rotate_rotate] at hYc; exact hYc
  have hLocL : LocSeries (compProfile h0).schur (1 * p + EL.ω.width) (diagU (EL.ω.compose EL.A)) := by
    rw [hd, hELω, hELA]; exact hL
  have hLocR : LocSeries (compProfile h0).schur (1 * p + EL.ω.width) (diagU (ER.ω.compose ER.A)) := by
    rw [hd, hERω', hERA]; exact hR
  have hWinRot : WindowsAgree p EL.ω.E P₂.rotate.cells := by rw [hELω]; exact hrot
  have hWinRotY : WindowsAgree p EY.ω.E P₂.rotate.cells := by rw [hEYω]; exact hrot
  have hspProt : Prof.span P₂.rotate = M * p + EL.ω.width := by rw [Domino.span_rotate_eq, hspP]
  have hspProtY : Prof.span P₂.rotate = M * p + EY.ω.width := by rw [hwK]; exact hspProt
  have hM1 : 1 ≤ M := by omega
  have hSN : B - A ≤ N * p + w := by
    rw [hst]
    have := Nat.mul_le_mul_right p (show t ≤ N by omega)
    omega
  have hMp : 0 < M * p := Nat.mul_pos (by omega) hp0
  exact actionR0_of_chart_free_head_tm3 (p := p) (a := 1) (l := 1) (mv := N * p + w) (M := M)
    (P := P₂) hf hfe hc hcS hr hSf
    (by
      rw [hspan]
      have h1 : M * p ≤ N * p := Nat.mul_le_mul_right p (by omega)
      omega)
    (Sum.inl EL) (Sum.inl EY) (Sum.inl ER)
    (by rw [childOf_n]; exact hwK) hERω hERR
    (by show ER.ω.width = EL.ω.width; rw [hERω, MarkedInner.width_rotate])
    (by
      rw [hw2c, hspan]
      have h1 : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
      omega)
    (by rw [hSv]; omega) (by omega)
    (hloc_of_signals_tm hf (Sum.inl EL) (Sum.inl EY) (Sum.inl ER) hLocU hLocE hLocL hLocR)
    (Or.inr ⟨lowEnds_of_windowsAgree EL.hω EL.hp EL.hf2 P₂.rotate (K := M) hM1 hspProt hWinRot EL.hA,
      lowEnds_of_windowsAgree EL.hω EL.hp EL.hf2 P₂.rotate (K := M) hM1 hspProt hWinRot
        (SkewGluing.isConnectedSkew_rotate ER.hA),
      lowEnds_of_windowsAgree EY.hω EY.hp EY.hf2 P₂.rotate (K := M) hM1 hspProtY hWinRotY EY.hA⟩)
    (ωK := χ.ω.rotate) (AK := AK) (DR := DR) (hEYω.trans (MarkedInner.rotate_rotate _).symm) hEYA hERA hKwin
    (by
      show SmallSeries _ (1 * p + EL.ω.width) (_ * diagU (χ.ω.rotate.rotate.compose (rotate AK)) -
        diagU (EL.ω.compose EL.A) * diagU (EL.ω.rotate.compose (rotate DR)))
      rw [hd, hELω, hELA]; exact hsm)
    le_rfl (by show 1 ≤ span EL.R; rw [hELR, hspN]; omega) (by rw [hSv]; omega) hreg
    (by rw [hSv]; exact hSN)
    (by
      show p ∣ (((B - A : ℕ).toPNat' : ℕ+) : ℕ) - 1 * p - EL.ω.width
      rw [hSv, hw2, hst]
      refine ⟨t - 1, ?_⟩
      rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_one]
      have : p * t = t * p := Nat.mul_comm _ _
      omega)
    (by rw [hSv, hw2c]; omega)
    (compProfile h0) rfl hQS hgridQ hgrid
    (fun x _ hx D _ hvar => hY_of_endData hf EL EY ER hERω hERR hwK hmark hspL' hspY' (lamVec x) hx hvar)
    hbase hspP.symm hMp (by rw [hw2c]; exact hcut1) hcut2 c1
    (by rw [hw2c]; exact cH) (by rw [hw2c]; exact hI) (by rw [hw2c]; exact hT) L₀ h₀

/-- `lem_free_action_a1_rot` without the cap-table tie. -/
theorem lem_free_action_a1_rot {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ht2 : 2 * p + w ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hKwin : WindowsAgree p χ.ω.rotate.E P₂.cells)
    (hrot : WindowsAgree p χ.ω.E P₂.rotate.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ 1 ∧ 1 ≤ a₀ + l)) :
    ∃ EL : EndData p 1, EL.ω = χ.ω ∧
      ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R₀ C₀ : Finset ℕ), IsBase cs s₀ t₀ R₀ C₀ ∧
        ∀ (L₀ : Matrix (Fin (EL.ω.width + 1)) (Fin (EL.ω.width + 1)) LambdaField)
          (_ : IsPaddedInverse (mulMat EL.ω.width jtSeries) L₀
            (Finset.univ.filter fun c : Fin (EL.ω.width + 1) =>
              (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
            (Finset.univ.filter fun r : Fin (EL.ω.width + 1) =>
              (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)),
        ∀ x, rhoRow EL.ω.width (endGram P₂ EL.ω.width M p) ⬝ᵥ x = 0 →
          projOpOf (Operators.blk (Prof.properPaddedInverse P₂) (1 * p) (1 * p)
              (EL.ω.width + 1))
            jtSeries (unitU EL.ω.width (endBoardInit P₂ EL.ω.width) jtSeries) *ᵥ x =
          projOpOf L₀ jtSeries
            (unitU EL.ω.width (endBoardInit P₂ EL.ω.width) jtSeries) *ᵥ x := by
  obtain ⟨EL, h1, cs, s₀, t₀, R₀, C₀, hc, ha⟩ := lem_free_action_a1_rot_tied hS hχ hch hper hwid hspD h0 hl ht2 hIH hKwin hrot hfree
  exact ⟨EL, h1, cs, s₀, t₀, R₀, C₀, hc.1, ha⟩

end SkewRestorationClock.Grid
