/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionAtRot.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionAtEnds
import SkewRestorationClock.Grid.FreeActionCapTie
import SkewRestorationClock.Grid.FreeActionTermReg
import SkewRestorationClock.Grid.FreeActionA1
import SkewRestorationClock.Grid.FreeCutsCalibrated
import SkewRestorationClock.Grid.EndCutsLt

/-!
# `lem:free-action` at the head `a = t ≥ 2`: the chart source and any Schur mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t`).

`lem_free_action_at_rot`: as `lem_free_action_at` with the half-turned mark (the windows of `χ.ω.rotate` against the mate and of `χ.ω` against the half-turn of the mate); the data of `lem_free_action_a1` with `a p + w = B - A` in place of `a = 1`
(`2 ≤ a`).  The incident child and the occurrence-type source ends have span `a`, so they are
terminal data (`exists_end_row_of_case`, the terminal monic by `termKappa_small` and `schur_dvd_occ_composite`); the parent ends
stay `EndData` (`M > a`).  No named input remains.

The regularity of the terminal factors is `reg_terminalFactor` (along the local derivation of a
`Direction`), the Schur divisibility is `schur_dvd_occ_composite`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip SkewRestorationClock.Cell PowerSeries Matrix

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 8000000

theorem lem_free_action_at_rot_tied {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a * p + w = B - A) (ha2 : 2 ≤ a)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hKwin : WindowsAgree p χ.ω.rotate.E P₂.cells)
    (hrot : WindowsAgree p χ.ω.E P₂.rotate.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) :
    ∃ EL EY ER : EndData p a ⊕ TermData (compProfile h0).schur p a,
      EndKind EL ∧ EndKind EY ∧ EndKind ER ∧ childω EL = χ.ω ∧ childω ER = χ.ω.rotate ∧
      childω EY = χ.ω ∧
      ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R₀ C₀ : Finset ℕ), CapTie P₂ p w M cs s₀ t₀ R₀ C₀ ∧
        ∀ (L₀ : Matrix (Fin ((childω EL).width + 1)) (Fin ((childω EL).width + 1)) LambdaField)
          (_ : IsPaddedInverse (mulMat (childω EL).width jtSeries) L₀
            (Finset.univ.filter fun c : Fin ((childω EL).width + 1) =>
              (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
            (Finset.univ.filter fun r : Fin ((childω EL).width + 1) =>
              (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)),
        ∀ x, rhoRow (childω EL).width (endGram P₂ (childω EL).width M p) ⬝ᵥ x = 0 →
          projOpOf (Operators.blk (Prof.properPaddedInverse P₂) (a * p) (a * p)
              ((childω EL).width + 1))
            jtSeries (unitU (childω EL).width (endBoardInit P₂ (childω EL).width) jtSeries) *ᵥ x =
          projOpOf L₀ jtSeries
            (unitU (childω EL).width (endBoardInit P₂ (childω EL).width) jtSeries) *ᵥ x := by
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
  -- the border data
  obtain ⟨S, i, DL, DR, hi, hDL, hDR, hLs, hRs, AK, t, hAK, hst, ht1, hspAK, hspL, hspR,
    ⟨D₀, u₀, hD₀, hsD₀, hcellsQ⟩, ⟨a₀, ha₀, ha₀M⟩, ⟨uK, hocc₂⟩, hle, hsm, hP, hYc, hL, hR⟩ :=
    normalBorder_loc_chart_source (a := a) hS hχ hch hper hwid hspD h0 hl hIH hlegK hperK hKspan hKwin
      (Or.inr ha) hfree
  have hta : t = a := by
    have : t * p = a * p := by omega
    exact Nat.eq_of_mul_eq_mul_right hp0 this
  subst hta
  have haM : t ≤ M := by omega
  -- the layout at the head `t`
  have hspP₂ : Prof.span P₂ = M * p + w := by
    have hspP₁ : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
    exact (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans hspP₁
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨⟨e1, -⟩, -, -, ⟨e4, -⟩⟩ := chart_source_end_cuts_of_lt (M' := M') hS hχ hch hper
    hwid hp2 (by omega) hwp hspF
  have hfc := freeHeadCuts_chart_source hS hχ hch hper hwid hspD ⟨A, B, h0, hl⟩ hIH hlegK hperK hKspan
    hKwin
  have hnc : ¬ (∃ a₀ l, LargeComp P₂ p w a₀ l ∧ a₀ ≤ t ∧ t ≤ a₀ + l) := by
    rintro ⟨a₁, l, h1, h2, h3⟩
    exact hfree a₁ l h1 ⟨h2, h3⟩
  obtain ⟨c1, cH⟩ := hfc t haM hnc
  have hcut2 : IsCut (Prof.properPaddedInverse P₂) ((M' + 1) * p) := e4
  have hcut1 : IsCut (Prof.properPaddedInverse P₂) (w + 1) := e1
  obtain ⟨c, r', hfe, hc, hcS, hr, hpS, -⟩ : ∃ c r' : Lambda,
      (compProfile h0).schur = c * MvPolynomial.X (B - A).toPNat' + r' ∧ c ≠ 0 ∧
        (B - A).toPNat' ∉ c.vars ∧ (B - A).toPNat' ∉ r'.vars ∧ p ≤ B - A ∧ p + w < B - A := by
    obtain ⟨c, r', hfe, hc, hcS, hr⟩ := prime_form_of_profileOcc S.O₂ S.hs S.hd
    exact ⟨c, r', hfe, hc, hcS, hr, hl, by nlinarith⟩
  have hf := S.hf
  have hSv : (((B - A : ℕ).toPNat' : ℕ+) : ℕ) = B - A := PNat.toPNat'_coe (by omega)
  have hlargeM : t < M' + 1 := by omega
  -- the row outer
  set N : ℕ := M' + 1 + t + 1 with hN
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
  -- the three ends
  have hdivL : t < span DL ∨ (t = span DL ∧
      (compProfile h0).schur ∣ (cellProfile (χ.ω.compose DL)).2.schur) := by
    rcases hLs with ⟨-, hD⟩ | ⟨k, hk, -, u, hu⟩
    · left; rw [hD, hspD]; exact hlargeM
    · right
      have := span_outer_of_occ S.O₁ hk hω hωp hwid hDL hu
      refine ⟨?_, schur_dvd_occ_composite S.O₁ hk hu⟩
      have h2 : span DL * p = t * p := by omega
      exact (Nat.eq_of_mul_eq_mul_right hp0 h2).symm
  have hdivR : t < span (rotate DR) ∨ (t = span (rotate DR) ∧
      (compProfile h0).schur ∣ (cellProfile (χ.ω.rotate.compose (rotate DR))).2.schur) := by
    rw [SkewGluing.span_rotate]
    rcases hRs with ⟨-, hD⟩ | ⟨k, hk, -, u, hu⟩
    · left; rw [hD, hspD]; exact hlargeM
    · right
      have := span_outer_of_occ S.O₁ hk hω hωp hwid hDR hu
      refine ⟨?_, dvd_schur_rotate_compose hω hDR (schur_dvd_occ_composite S.O₁ hk hu)⟩
      have h2 : span DR * p = t * p := by omega
      exact (Nat.eq_of_mul_eq_mul_right hp0 h2).symm
  have hdivY : t < span (rotate AK) ∨ (t = span (rotate AK) ∧
      (compProfile h0).schur ∣ (cellProfile (χ.ω.compose (rotate AK))).2.schur) := by
    rw [SkewGluing.span_rotate, hspAK]
    refine Or.inr ⟨rfl, ?_⟩
    have := dvd_schur_rotate_compose hlegK hAK (schur_dvd_occ_composite S.O₂ S.O₂.r_pos hocc₂)
    rwa [MarkedInner.rotate_rotate] at this
  have hDLN : span DL < N := by rcases hspL with h | h <;> rw [h] <;> omega
  have hDRN : span (rotate DR) < N := by
    rw [SkewGluing.span_rotate]; rcases hspR with h | h <;> rw [h] <;> omega
  have hAKN : span (rotate AK) < N := by rw [SkewGluing.span_rotate, hspAK]; omega
  obtain ⟨EL, hkL, hELω, hELA, hELR⟩ := exists_end_row_of_case (a := t) (N := N)
    (S := (B - A : ℕ).toPNat') hω hωp (by omega) hDL hRc hspN hrowN hDLN ha2 hf hfe hc hcS hr
    (by rw [hSv, hwid]; exact ha.symm) hdivL
  obtain ⟨ER, hkR, hERω0, hERA, hERR0⟩ := exists_end_row_of_case (a := t) (N := N)
    (S := (B - A : ℕ).toPNat') hlegR hperR (by omega) (SkewGluing.isConnectedSkew_rotate hDR) hRrc
    hsprN hrowNr hDRN ha2 hf hfe hc hcS hr
    (by rw [hSv, MarkedInner.width_rotate, hwid]; exact ha.symm) hdivR
  obtain ⟨EY, hkY, hEYω, hEYA, hEYR⟩ := exists_end_row_of_case (a := t) (N := N)
    (S := (B - A : ℕ).toPNat') hω hωp (by omega) (SkewGluing.isConnectedSkew_rotate hAK) hRc
    hspN hrowN hAKN ha2 hf hfe hc hcS hr (by rw [hSv, hwid]; exact ha.symm) hdivY
  have hw2 : (childω EL).width = w := by rw [hELω]; exact hwid
  refine ⟨EL, EY, ER, hkL.kind, hkY.kind, hkR.kind, hELω, hERω0, hEYω, ?_⟩
  obtain ⟨sL, tL, NL, hωL, hpL, hf2L, hphL, hAL, hRL, hspL', hRrowL, ha1L, haNL⟩ := childStrip EL
  obtain ⟨sY, tY, NY, hωY, hpY, hf2Y, hphY, hAY, hRY, hspY', hRrowY, ha1Y, haNY⟩ := childStrip EY
  obtain ⟨sR, tR, NR, hωR, hpR, hf2R, hphR, hAR, hRR, hspR', hRrowR, ha1R, haNR⟩ := childStrip ER
  have hERω : childω ER = (childω EL).rotate := by rw [hERω0, hELω]
  have hERR : childR ER = rotate (childR EL) := by rw [hERR0, hELR]
  have hwK : (childω EY).width = (childω EL).width := by rw [hEYω, hELω]
  have hRw : (childω ER).width = (childω EL).width := by rw [hERω, MarkedInner.width_rotate]
  have hmark : (childω EY = childω EL ∧ childR EY = childR EL) ∨
      (childω EY = (childω EL).rotate ∧ childR EY = rotate (childR EL)) :=
    Or.inl ⟨by rw [hEYω, hELω], by rw [hEYR, hELR]⟩
  have hgridY : GriddedBelow p (span (childR EY) * p + (childω EY).width + 1)
      (gammaPair ((childω EY).compose (childR EY)) *
        (gammaPair ((childω EL).compose (childR EL)))⁻¹) :=
    gammaPair_ratio_one (by omega) hωL hRL hmark
  have hgrid : GriddedBelow p ((childω EL).width + 1)
      (gammaPair ((childω EY).compose (childR EY)) *
        (gammaPair ((childω EL).compose (childR EL)))⁻¹) :=
    gammaPair_ratio_one (by omega) hωL hRL hmark
  have hmL : span (childR EL) * p + (childω EL).width ≤ N * p + w := by
    rw [hELR, hspN, hw2]
  have hmY : span (childR EY) * p + (childω EY).width ≤ N * p + w := by
    rw [hEYR, hspN, hwK, hw2]
  have hmR : span (childR ER) * p + (childω ER).width ≤ N * p + w := by
    rw [hERR0, hsprN, hRw, hw2]
  have hspP : Prof.span P₂ = (M' + 1) * p + (childω EL).width := by rw [hspP₂, hw2]
  have hspH : SkewGluing.span P₂.cells = (M' + 1) * p + w := by
    have h1 : SkewGluing.span P₂.cells = Prof.span P₂ := Prof.span_cells
    rw [h1, hspP₂]
  obtain ⟨cs, s₀, t₀, R₀, C₀, hbase, hI, hT, hcs, hct, hcR, hcC⟩ := capIdentification_of_mark_bdd (ω := χ.ω.rotate)
    (H := P₂.cells) (p := p) (w := w) (M := M' + 1) hlegK hperK hKspan hp2 P₂.isConnectedSkew_cells hspH
    (by omega) hKwin
  refine ⟨cs, s₀, t₀, R₀, C₀, ⟨hbase, hI, hT, hcs, hct, hcR, hcC⟩, ?_⟩
  intro L₀ h₀
  have hd : t * p + (childω EL).width = t * p + w := by rw [hw2]
  -- the board of the prime and its coarse data
  have hQS : (((B - A : ℕ).toPNat' : ℕ+) : ℕ) = SkewGluing.span (compProfile h0).cells := by
    have h1 : SkewGluing.span (compProfile h0).cells = Prof.span (compProfile h0) := Prof.span_cells
    rw [h1, span_compProfile, hSv]
  obtain ⟨EQ, hEQω, hEQA, hEQR, hEQN⟩ := exists_endData_row (p := p) (a := 1) (N := N)
    hlegR hperR (by omega) hD₀ hRrc hsprN hrowNr (by omega) le_rfl (by omega)
  obtain ⟨Lc', hLc'⟩ := Grid.EndData.exists_turn_inverse EQ
  have hMEQ : EQ.M = t := by rw [← EQ.hspA, hEQA]; exact hsD₀
  have hnQ : (B - A) - t * p + 1 ≤ EQ.M * p := by
    rw [hMEQ]
    have h1 : p ≤ t * p := Nat.le_mul_of_pos_left p (by omega)
    have h2 : B - A - t * p = w := by rw [← ha]; exact Nat.add_sub_cancel_left _ _
    rw [h2]
    exact (Nat.succ_le_of_lt hwp).trans h1
  have hgQ := gridded_G_comp EQ Lc' hLc' (compProfile h0) (v := u₀)
    (by rw [hEQω, hEQA]; exact hcellsQ) (n := (B - A) - t * p + 1) hnQ
  have eQ : gammaPair (EQ.ω.compose EQ.R) = gammaPair ((childω EL).compose (childR EL)) := by
    rw [hEQω, hEQR, hELω, hELR]; exact gammaPair_rotate_compose hω hRc
  rw [eQ] at hgQ
  have hgridQ : GriddedBelow p ((((B - A : ℕ).toPNat' : ℕ+) : ℕ) - t * p + 1)
      (gOf (Prof.span (compProfile h0)) jtSeries (Prof.properPaddedInverse (compProfile h0)) *
        (gammaPair ((childω EL).compose (childR EL)))⁻¹) := by
    rw [hSv]; exact hgQ
  have hreg := stripGammaReg_strip hf hfe hc hcS hr (l := 1) (a := t) (m := N * p + w) hωL hpL
    hf2L hRL hspL' hRrowL (by rw [hSv]; omega)
  have hSN : B - A ≤ N * p + w := by
    rw [← ha]
    have := Nat.mul_le_mul_right p (show t ≤ N by omega)
    omega
  have hM1 : 1 ≤ M' + 1 := by omega
  have hLocU : LocSeries (compProfile h0).schur (t * p + (childω EL).width)
      (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) := by rw [hd]; exact hP
  have hLocE : LocSeries (compProfile h0).schur (t * p + (childω EL).width)
      (diagU ((childω EY).compose (childA EY))) := by
    rw [hd, hEYω, hEYA]; rw [MarkedInner.rotate_rotate] at hYc; exact hYc
  have hLocL : LocSeries (compProfile h0).schur (t * p + (childω EL).width)
      (diagU ((childω EL).compose (childA EL))) := by
    rw [hd, hELω, hELA]; exact hL
  have hLocR : LocSeries (compProfile h0).schur (t * p + (childω EL).width)
      (diagU ((childω ER).compose (childA ER))) := by
    rw [hd, hERω0, hERA]; exact hR
  have hWinRot : WindowsAgree p (childω EL).E P₂.rotate.cells := by rw [hELω]; exact hrot
  have hWinRotY : WindowsAgree p (childω EY).E P₂.rotate.cells := by rw [hEYω]; exact hrot
  have hspProt : Prof.span P₂.rotate = (M' + 1) * p + (childω EL).width := by
    rw [Domino.span_rotate_eq, hspP]
  have hspProtY : Prof.span P₂.rotate = (M' + 1) * p + (childω EY).width := by
    rw [hwK]; exact hspProt
  have hK3 : ∀ (K : EndData p t ⊕ TermData (compProfile h0).schur p t)
      (T : TermDataStrip (compProfile h0).schur p t), K = Sum.inr T.toTermData →
      (K = EL ∨ K = EY ∨ K = ER) → T.M = t ∧ T.ω.width = w := by
    intro K T hKT hKc
    have hA : t = span (childA K) ∧ (childω K).width = w := by
      rcases hKc with rfl | rfl | rfl
      · exact ⟨by rw [hELA]; exact hkL.span_eq T hKT, hw2⟩
      · exact ⟨by rw [hEYA]; exact hkY.span_eq T hKT, by rw [hEYω]; exact hwid⟩
      · exact ⟨by rw [hERA]; exact hkR.span_eq T hKT, by
          rw [hERω0, MarkedInner.width_rotate, hwid]⟩
    have e1 : childA K = T.A := by rw [hKT]; rfl
    have e2 : childω K = T.ω := by rw [hKT]; rfl
    refine ⟨?_, ?_⟩
    · rw [← T.hspA, ← e1]; exact hA.1.symm
    · rw [← e2]; exact hA.2
  have hRegs : ∀ (K : EndData p t ⊕ TermData (compProfile h0).schur p t)
      (T : TermDataStrip (compProfile h0).schur p t), K = Sum.inr T.toTermData →
      (K = EL ∨ K = EY ∨ K = ER) →
      ∀ x : Fin ((childω EL).width + 1) → Lambda, (∀ i, (B - A : ℕ).toPNat' ∉ (x i).vars) →
      rhoRow (childω EL).width
        (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
          unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField, LocDer (compProfile h0).schur D →
        IsVariation D (N * p + w) jtSeries
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
            (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
              unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (childω EL).width t p (lamVec x)) →
        ∀ n, Reg (compProfile h0).schur
          (coeff n (terminalFactor T.ω p T.M T.A T.R T.l T.c D)) := by
    intro K T hKT hKc x hx hρ D hloc hv n
    obtain ⟨hM, hwT⟩ := hK3 K T hKT hKc
    exact reg_terminalFactor hf hfe hc hcS hr T (by rw [hM, hwT, hSv]; exact ha.symm)
      (by rw [hM]; exact ha2) hloc n
  exact actionR0_of_chart_free_head_tm3 (p := p) (a := t) (l := 1) (mv := N * p + w) (M := M' + 1)
    (P := P₂) hf hfe hc hcS hr S.top_mem
    (by
      rw [hspP₂]
      have h1 : (M' + 1) * p ≤ N * p := Nat.mul_le_mul_right p (by omega)
      omega)
    EL EY ER (by rw [childOf_n]; exact hwK) hERω hERR hRw
    (by
      rw [hw2, hspP₂]
      have h1 : t * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p haM
      omega)
    (by rw [hSv, ← ha]; exact Nat.le_add_right _ _) haM
    (hloc_of_signals_tm hf EL EY ER hLocU hLocE hLocL hLocR)
    (Or.inr ⟨lowEnds_of_windowsAgree hωL hpL hf2L P₂.rotate (K := M' + 1) hM1 hspProt hWinRot hAL,
      lowEnds_of_windowsAgree hωL hpL hf2L P₂.rotate (K := M' + 1) hM1 hspProt hWinRot
        (SkewGluing.isConnectedSkew_rotate hAR),
      lowEnds_of_windowsAgree hωY hpY hf2Y P₂.rotate (K := M' + 1) hM1 hspProtY hWinRotY hAY⟩)
    (ωK := χ.ω.rotate) (AK := AK) (DR := DR) (hEYω.trans (MarkedInner.rotate_rotate _).symm) hEYA hERA hKwin
    (by
      change SmallSeries _ (t * p + (childω EL).width) (_ * diagU (χ.ω.rotate.rotate.compose (rotate AK)) -
        diagU ((childω EL).compose (childA EL)) * diagU ((childω EL).rotate.compose (rotate DR)))
      rw [hd, hELω, hELA]; exact hsm)
    le_rfl (by rw [hELR, hspN]; omega) (by rw [hSv, one_mul]; exact hl) hreg
    (by rw [hSv]; exact hSN)
    (by rw [hSv, hw2]; exact ⟨0, by rw [← ha]; simp⟩)
    (by rw [hSv, hw2]; exact ha.le)
    (compProfile h0) rfl hQS hgridQ hgrid
    (hY_of_kinds_lam (S := (B - A : ℕ).toPNat') (m := N * p + w) hf EL EY ER hkL.kind hkY.kind hkR.kind hERω hERR
      hwK hRw hgridY hmL hmY hmR hRegs)
    hbase hspP.symm (Nat.mul_pos (by omega) hp0) (by rw [hw2]; exact hcut1) hcut2 c1
    (by rw [hw2]; exact cH) (by rw [hw2]; exact hI) (by rw [hw2]; exact hT) L₀ h₀

/-- `lem_free_action_at_rot` without the cap-table tie. -/
theorem lem_free_action_at_rot {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a * p + w = B - A) (ha2 : 2 ≤ a)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hKwin : WindowsAgree p χ.ω.rotate.E P₂.cells)
    (hrot : WindowsAgree p χ.ω.E P₂.rotate.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) :
    ∃ EL EY ER : EndData p a ⊕ TermData (compProfile h0).schur p a,
      EndKind EL ∧ EndKind EY ∧ EndKind ER ∧ childω EL = χ.ω ∧ childω ER = χ.ω.rotate ∧
      childω EY = χ.ω ∧
      ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R₀ C₀ : Finset ℕ), IsBase cs s₀ t₀ R₀ C₀ ∧
        ∀ (L₀ : Matrix (Fin ((childω EL).width + 1)) (Fin ((childω EL).width + 1)) LambdaField)
          (_ : IsPaddedInverse (mulMat (childω EL).width jtSeries) L₀
            (Finset.univ.filter fun c : Fin ((childω EL).width + 1) =>
              (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
            (Finset.univ.filter fun r : Fin ((childω EL).width + 1) =>
              (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)),
        ∀ x, rhoRow (childω EL).width (endGram P₂ (childω EL).width M p) ⬝ᵥ x = 0 →
          projOpOf (Operators.blk (Prof.properPaddedInverse P₂) (a * p) (a * p)
              ((childω EL).width + 1))
            jtSeries (unitU (childω EL).width (endBoardInit P₂ (childω EL).width) jtSeries) *ᵥ x =
          projOpOf L₀ jtSeries
            (unitU (childω EL).width (endBoardInit P₂ (childω EL).width) jtSeries) *ᵥ x := by
  obtain ⟨EL, EY, ER, h1, h2, h3, h4, h5, h6, cs, s₀, t₀, R₀, C₀, hc, ha⟩ := lem_free_action_at_rot_tied hS hχ hch hper hwid hspD h0 hl ha ha2 hIH hKwin hrot hfree
  exact ⟨EL, EY, ER, h1, h2, h3, h4, h5, h6, cs, s₀, t₀, R₀, C₀, hc.1, ha⟩

end SkewRestorationClock.Grid
