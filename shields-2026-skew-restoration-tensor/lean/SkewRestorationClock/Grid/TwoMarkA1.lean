/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkA1.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkAction3
import SkewRestorationClock.Grid.FreeActionLocChart
import SkewRestorationClock.Grid.FreeActionCapTie
import SkewRestorationClock.Grid.FreeActionA1Layout
import SkewRestorationClock.Grid.FreeActionStripReg
import SkewRestorationClock.Grid.CapIdentChart
import SkewRestorationClock.Grid.EndCutsLt
import SkewRestorationClock.Grid.FreeActionTied
import SkewRestorationClock.Strip.RowOuter
import SkewRestorationClock.Windows.BordersWinOccGrid
import SkewRestorationClock.Domino.ChartLargeHeights

/-!
# Two-mark `lem:free-action` at the head `a = 1`, `t ≥ 2`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(\Cref{lem:free-action}, `a = 1`), using an independent legal mark `ωK` on the mate
(`WindowsAgree p ωK.E P₂.cells`) instead of `MateMarkChoice`.

`lem_free_action_a1_K_tied` and `lem_free_action_a1_K` generalize `lem_free_action_a1` / `_rot` to
any legal mark `ωK` of pitch `p` and width `w` whose inner agrees with the end windows of `P₂`.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip SkewRestorationClock.Cell PowerSeries Matrix

set_option maxHeartbeats 800000

/-- Helper: \eqref{eq:strict-product} gridding below `t * p` for `a = 1`, `t ≥ 1`. -/
private theorem a1_twoMark_grids {r p w t N : ℕ} {P₁ P₂ : Profile (r + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hp0 : 0 < p) (hp2 : 2 ≤ p)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B)
    (hst : B - A = t * p + w) (ht1 : 1 ≤ t)
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p)
    {R D₀ : Diagram} (hRc : IsConnectedSkew R) (hspN : span R = N) (htN : t < N)
    (hrowN : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hD₀ : IsConnectedSkew D₀) (hsD₀ : span D₀ = t) {u₀ : ℤ × ℤ}
    (hcellsQ : (compProfile h0).cells = translate u₀ (ωK.compose D₀))
    (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) :
    GriddedBelow p (t * p)
        (gammaPair (ωK.rotate.compose (rotate R)) * (gammaPair (χ.ω.compose R))⁻¹) ∧
      GriddedBelow p (t * p)
        (gOf (Prof.span (compProfile h0)) jtSeries (Prof.properPaddedInverse (compProfile h0)) *
          (gammaPair (χ.ω.compose R))⁻¹) := by
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨u₁, hu₁⟩ := hch
  have hLH₁ := chart_largeHeights ⟨hχ, hper⟩ hu₁
  obtain ⟨DZ, hDZ, hsZ, uZ, huZ⟩ := exists_composite_occ P₁ S.O₁ hω hωp hp2 hχ.1 hu₁ hLH₁ ht1
    (by rw [hwid]; exact hst) S.O₁.r_pos
  have hcpDY : cellProfile (ωK.compose D₀) = ⟨_, compProfile h0⟩ :=
    cellProfile_of_eq_translate (eq_translate_symm hcellsQ)
  have hcpDZ : cellProfile (χ.ω.compose DZ) = ⟨_, compProfile (S.O₁.flags.comp 0 S.O₁.r_pos)⟩ :=
    cellProfile_of_eq_translate (eq_translate_symm huZ)
  have hsm_sp : Prof.span (cellProfile (ωK.compose D₀)).2 = B - A := by
    have := congrArg (fun x : (n : ℕ) × Profile n => Prof.span x.2) hcpDY
    exact this.trans (span_compProfile h0)
  have hss_sp : Prof.span (cellProfile (χ.ω.compose DZ)).2 = B - A := by
    have := congrArg (fun x : (n : ℕ) × Profile n => Prof.span x.2) hcpDZ
    refine this.trans ?_
    rw [span_compProfile, S.O₁.e_eq 0 S.O₁.r_pos]
    omega
  have hocc1 : ∃ ε : ℤˣ, (cellProfile (χ.ω.compose DZ)).2.schur =
      ((ε : ℤ) : Lambda) * (compProfile h0).schur := by
    obtain ⟨ε, he⟩ := Windows.compProfile_schur_occ S.O₁ S.O₁.r_pos
    exact ⟨ε, (congrArg (fun x : (n : ℕ) × Profile n => x.2.schur) hcpDZ).trans he⟩
  have hocc2 : ∃ ε : ℤˣ, (cellProfile (ωK.compose D₀)).2.schur =
      ((ε : ℤ) : Lambda) * (compProfile h0).schur :=
    ⟨1, by
      have := congrArg (fun x : (n : ℕ) × Profile n => x.2.schur) hcpDY
      simp only [Units.val_one, Int.cast_one, one_mul]
      exact this⟩
  have htp_pos : 0 < t * p := Nat.mul_pos ht1 hp0
  have hBA_pos : 0 < B - A := by rw [hst]; omega
  exact twoMark_gammaRatio_and_gOf hp0.ne' hp2 hω hωK hper
    hperK hRc hD₀ hDZ hspN hsD₀ hsZ htN hrowN (by rw [hst]; omega) hBA_pos
    hsm_sp hss_sp hocc1 hocc2 (compProfile h0) (span_compProfile h0) rfl

/-- Helper: `actionR0` assembly for `a = 1`, `t ≥ 2` taking `EndData` directly. -/
private theorem a1_twoMark_core {r p w M t N : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) (hp0 : 0 < p) (hwp : w < p)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B)
    {c r' : Lambda} (hf : Prime (compProfile h0).schur)
    (hfe : (compProfile h0).schur = c * MvPolynomial.X (B - A).toPNat' + r')
    (hc : c ≠ 0) (hcS : (B - A).toPNat' ∉ c.vars) (hr : (B - A).toPNat' ∉ r'.vars)
    (hSf : (B - A).toPNat' ∈ (compProfile h0).schur.vars)
    (hst : B - A = t * p + w) (ht1 : 1 ≤ t) (htN : t ≤ N) (hMN : M ≤ N) (hM1 : 1 ≤ M)
    (EL EY ER : EndData p 1)
    {ωL ωK : MarkedInner} {DL DR AK R : Diagram}
    (hELω : EL.ω = ωL) (hELA : EL.A = DL) (hELR : EL.R = R)
    (hERω : ER.ω = EL.ω.rotate) (hERR : ER.R = rotate EL.R)
    (hERA : ER.A = rotate DR)
    (hEYω : EY.ω = ωK.rotate) (hEYA : EY.A = rotate AK) (hEYR : EY.R = rotate R)
    (hEYM : EY.M = t)
    (hw2 : EL.ω.width = w) (hwK : EY.ω.width = EL.ω.width)
    (hwR : ER.ω.width = EL.ω.width)
    (hspN : span R = N) (hELN : EL.N = N) (hEYN : EY.N = N) (hERN : ER.N = N)
    (hwinL : WindowsAgree p EL.ω.E P₁.cells) (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hsm : SmallSeries (compProfile h0).schur (1 * p + w)
      (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
          diagU (ωK.rotate.compose (rotate AK)) -
        diagU (ωL.compose DL) * diagU (ωL.rotate.compose (rotate DR))))
    (hP : LocSeries (compProfile h0).schur (1 * p + w)
      (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries))
    (hYc : LocSeries (compProfile h0).schur (1 * p + w) (diagU (ωK.rotate.compose (rotate AK))))
    (hL : LocSeries (compProfile h0).schur (1 * p + w) (diagU (ωL.compose DL)))
    (hR : LocSeries (compProfile h0).schur (1 * p + w) (diagU (ωL.rotate.compose (rotate DR))))
    (hgrid_tp : GriddedBelow p (t * p)
      (gammaPair (ωK.rotate.compose (rotate R)) * (gammaPair (ωL.compose R))⁻¹))
    (hgridQ_tp : GriddedBelow p (t * p)
      (gOf (Prof.span (compProfile h0)) jtSeries (Prof.properPaddedInverse (compProfile h0)) *
        (gammaPair (ωL.compose R))⁻¹))
    {cs : AttachCase} {s₀ t₀ : ℕ} {R₀ C₀ : Finset ℕ}
    (htie : CapTie P₂ p w M cs s₀ t₀ R₀ C₀)
    (hspanP₁ : Prof.span P₁ = M * p + w) (hspanP₂ : Prof.span P₂ = M * p + w)
    (hcut₁1 : IsCut (Prof.properPaddedInverse P₁) (w + 1))
    (hcut₁2 : IsCut (Prof.properPaddedInverse P₁) (M * p))
    (hcut₂1 : IsCut (Prof.properPaddedInverse P₂) (w + 1))
    (hcut₂2 : IsCut (Prof.properPaddedInverse P₂) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse P₂) (1 * p))
    (cH : IsCut (Prof.properPaddedInverse P₂) (1 * p + (w + 1))) :
    FreeHeadActionTied P₂ p M 1 w := by
  refine FreeHeadActionTied.congr_width hw2 ⟨cs, s₀, t₀, R₀, C₀, htie, fun L₀ h₀ => ?_⟩
  have hp_le : p ≤ t * p := Nat.le_mul_of_pos_left p ht1
  have hBA_pos : 0 < B - A := by rw [hst]; omega
  have hSv : (((B - A : ℕ).toPNat' : ℕ+) : ℕ) = B - A := PNat.toPNat'_coe hBA_pos
  have hd : 1 * p + EL.ω.width = 1 * p + w := by rw [hw2]
  have hQS : (((B - A : ℕ).toPNat' : ℕ+) : ℕ) = SkewGluing.span (compProfile h0).cells := by
    have h1 : SkewGluing.span (compProfile h0).cells = Prof.span (compProfile h0) := Prof.span_cells
    rw [h1, span_compProfile, hSv]
  have hgridQ : GriddedBelow p ((((B - A : ℕ).toPNat' : ℕ+) : ℕ) - 1 * p + 1)
      (gOf (Prof.span (compProfile h0)) jtSeries (Prof.properPaddedInverse (compProfile h0)) *
        (gammaPair (EL.ω.compose EL.R))⁻¹) := by
    rw [hELω, hELR, hSv, hst]
    exact hgridQ_tp.mono (by omega)
  have hwL : ωL.width = w := by rw [← hELω, hw2]
  have hgrid : GriddedBelow p (EL.ω.width + 1)
      (gammaPair (EY.ω.compose EY.R) * (gammaPair (EL.ω.compose EL.R))⁻¹) := by
    rw [hEYω, hEYR, hELω, hELR, hwL]
    exact hgrid_tp.mono (by omega)
  have hp_BA : p ≤ B - A := by rw [hst]; omega
  have hreg := stripGammaReg_strip hf hfe hc hcS hr (l := 1) (a := 1) (m := N * p + w)
    EL.hω EL.hp EL.hf2 EL.hR EL.hspR EL.hRrow (by rw [hSv]; exact hp_BA)
  let EL_se := endData_toStripEnd_le hf EL
  let EY_se := endData_toStripEnd_le hf EY
  let ER_se := endData_toStripEnd_le hf ER
  have hLocU : LocSeries (compProfile h0).schur (1 * p + EL.ω.width)
      (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) := by rw [hd]; exact hP
  have hLocE : LocSeries (compProfile h0).schur (1 * p + EL.ω.width) EY_se.C.U := by
    change LocSeries _ _ (diagU (EY.ω.compose EY.A))
    rw [hd, hEYω, hEYA]; exact hYc
  have hLocL : LocSeries (compProfile h0).schur (1 * p + EL.ω.width) EL_se.C.U := by
    change LocSeries _ _ (diagU (EL.ω.compose EL.A))
    rw [hd, hELω, hELA]; exact hL
  have hLocR : LocSeries (compProfile h0).schur (1 * p + EL.ω.width) ER_se.C.U := by
    change LocSeries _ _ (diagU (ER.ω.compose ER.A))
    rw [hd, hERω, hELω, hERA]; exact hR
  have hSN : B - A ≤ N * p + w := by
    rw [hst]
    have := Nat.mul_le_mul_right p htN
    omega
  have hMp : 0 < M * p := Nat.mul_pos hM1 hp0
  have hMV : Prof.span P₂ ≤ N * p + w := by
    rw [hspanP₂]
    have := Nat.mul_le_mul_right p hMN
    omega
  have hwP₂ : 1 * p + (EL.ω.width + 1) ≤ Prof.span P₂ + 1 := by
    rw [hw2, hspanP₂]
    have := Nat.mul_le_mul_right p hM1
    omega
  have hspL' : Prof.span (cellProfile (EL.ω.compose EL.R)).2 ≤ N * p + w := by
    rw [strip_span EL.hω EL.hp EL.hR, EL.hspR, hELN, hw2]
  have hspY' : Prof.span (cellProfile (EY.ω.compose EY.R)).2 ≤ N * p + w := by
    rw [strip_span EY.hω EY.hp EY.hR, EY.hspR, hEYN, hwK, hw2]
  have hspR' : Prof.span (cellProfile (ER.ω.compose ER.R)).2 ≤ N * p + w := by
    rw [strip_span ER.hω ER.hp ER.hR, ER.hspR, hERN, hwR, hw2]
  have hΓ0 : constantCoeff (gammaPair (EL.ω.compose EL.R)) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  have hone : gammaPair (EL.ω.compose EL.R) * (gammaPair (EL.ω.compose EL.R))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hΓ0
  have hΓR : gammaPair (ER.ω.compose ER.R) = gammaPair (EL.ω.compose EL.R) := by
    rw [hERω, hERR, MarkedInner.rotate_compose EL.hR.2.1 EL.ω,
      gammaPair_rotate (EL.hω.isConnectedSkew_compose EL.hR)]
  have hY_all : ∀ x : Fin (EL.ω.width + 1) → Lambda,
      (∀ i, (B - A).toPNat' ∉ (x i).vars) →
      rhoRow EL.ω.width
        (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
          unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) ⬝ᵥ
        lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        Direction (compProfile h0).schur (N * p + w) (1 * p) (lamVec x) D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
              unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            EL.ω.width 1 p (lamVec x)) →
        EL_se.C.Dir D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
              unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            EL.ω.width 1 p (lamVec x)) ∧
        EY_se.C.Dir D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
              unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            EL.ω.width 1 p (lamVec x)) ∧
        ER_se.C.Dir D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
              unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            EL.ω.width 1 p (lamVec x)) := by
    intro x _ hx D hdir
    have hvar := hdir.2.2.1
    refine ⟨endDir_child_le hf EL EL.ω EL.R (lamVec x) hx rfl
        (by rw [hone]; exact griddedBelow_one') (isVariation_mono hvar hspL'),
      endDir_child_le hf EY EL.ω EL.R (lamVec x) hx hwK
        (by rw [hEYM, hEYω, hEYR, hELω, hELR]; exact hgrid_tp)
        (isVariation_mono hvar hspY'),
      endDir_child_le hf ER EL.ω EL.R (lamVec x) hx hwR
        (by rw [hΓR, hone]; exact griddedBelow_one') (isVariation_mono hvar hspR')⟩
  have hw2_se : EL_se.ω.width = w := hw2
  have hd_se : 1 * p + EL_se.ω.width = 1 * p + w := hd
  have hELω_se : EL_se.ω = ωL := hELω
  have hELA_se : EL_se.A = DL := hELA
  have hELR_se : EL_se.R = R := hELR
  exact actionR0_of_chart_free_head_twoMark (p := p) (a := 1) (l := 1) (mv := N * p + w)
    (M := M) P₁ P₂ hS hf hfe hc hcS hr hSf hMV EL_se EY_se ER_se
    (by change EY.ω.width = EL.ω.width; exact hwK) hERω hERR hwR
    (ωK := ωK) (AK := AK) (DR := DR) hEYω hEYA hERA hwP₂
    (by rw [hSv, one_mul]; exact hp_BA) hM1 ⟨hLocU, hLocE, hLocL, hLocR⟩ hwinL hKwin
    (by rw [hd_se, hELω_se, hELA_se]; exact hsm)
    le_rfl (by rw [hELR_se, hspN]; omega) (by rw [hSv, one_mul]; exact hp_BA)
    hreg (by rw [hSv]; exact hSN)
    (by
      rw [hSv, hw2_se, hst]
      refine ⟨t - 1, ?_⟩
      rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_one]
      have : p * t = t * p := Nat.mul_comm _ _
      omega)
    (by rw [hSv, hw2_se, hst]; omega)
    (compProfile h0) rfl hQS hgridQ hgrid hY_all htie.1
    (by rw [hw2_se]; exact hspanP₁.symm) (by rw [hw2_se]; exact hspanP₂.symm) hMp
    (by rw [hw2_se]; exact hcut₁1) hcut₁2 (by rw [hw2_se]; exact hcut₂1) hcut₂2
    c1 (by rw [hw2_se]; exact cH) (by rw [hw2_se]; exact htie.2.1)
    (by rw [hw2_se]; exact htie.2.2.1) L₀ h₀

set_option maxHeartbeats 2500000 in
/-- **Two-mark `lem:free-action` at `a = 1`, `t ≥ 2`, with the cap-table tie.** -/
theorem lem_free_action_a1_K_tied {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ht2 : 2 * p + w ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (ωK : MarkedInner) (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hwK : ωK.width = w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ 1 ∧ 1 ≤ a₀ + l)) :
    FreeHeadActionTied P₂ p M 1 w := by
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hKspan : span ωK.E = p + w := by
    have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
    rw [hperK, hwK] at hspE
    exact_mod_cast hspE
  have hp0 : 0 < p := by omega
  have hperKi : ωK.period = (p : ℤ) := hperK
  obtain ⟨S, i, DL, DR, hi, hDL, hDR, hLs, hRs, AK, t, hAK, hst, ht1, hspAK, hspL, hspR,
    ⟨D₀, u₀, hD₀, hsD₀, hcellsQ⟩, -, -, hle, hsm, hP, hYc, hL, hR⟩ :=
    normalBorder_loc_chart_source (a := 1) hS hχ hch hper hwid hspD h0 hl hIH hωK hperKi hKspan
      hKwin (Or.inl rfl) hfree
  obtain ⟨hspanP₂, -, hcut₂1, hcut₂2, c1, cH, -, c, r', hfe, hc, hcS, hr, hpS, hlt⟩ :=
    a1_layout hS hχ hch hper hwid hspD h0 hl ht2 hIH hωK hperKi hKspan hKwin hfree
  have ht2' : 2 ≤ t := by
    have : 2 * p ≤ t * p := by omega
    exact Nat.le_of_mul_le_mul_right this hp0
  have hf := S.hf
  have hSf := S.top_mem
  obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hspP₁ : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  obtain ⟨⟨hcut₁1, -⟩, -, -, ⟨hcut₁2, -⟩⟩ := chart_source_end_cuts_of_lt (M' := M') (P₁ := P₁)
    (P₂ := P₁) rfl hχ hch hper hwid hp2 (by omega) hwp (by rw [← hM']; exact hspF)
  rw [← hM'] at hcut₁2
  obtain ⟨u₁, hu₁⟩ := hch
  have hwinL : WindowsAgree p χ.ω.E P₁.cells := (windowsAgree_composite_inner hω hχ.1 hωp hu₁).symm
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = M + t + 1 := ⟨M + t + 1, rfl⟩
  have hNpos : 0 < N := by omega
  obtain ⟨R, hRdef⟩ : ∃ R : Diagram, R = rowOuter N hNpos := ⟨rowOuter N hNpos, rfl⟩
  have hRc : IsConnectedSkew R := by rw [hRdef]; exact rowOuter_connected N hNpos
  have hspN : span R = N := by rw [hRdef]; exact span_rowOuter N hNpos
  have hrowN : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0 := by
    rw [hRdef]; exact fun i h1 _ => wordY_rowOuter N hNpos i h1
  have hlegR : χ.ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hperR : χ.ω.rotate.period = (p : ℤ) := (MarkedInner.period_rotate _).trans hωp
  have hRrc : IsConnectedSkew (rotate R) := SkewGluing.isConnectedSkew_rotate hRc
  have hsprN : span (rotate R) = N := by rw [SkewGluing.span_rotate]; exact hspN
  have hrowNr := wordY_rotate_row hRc hspN hrowN
  have hωKr : ωK.rotate.IsLegal := MarkedInner.isLegal_rotate hωK
  have hperKr : ωK.rotate.period = (p : ℤ) := (MarkedInner.period_rotate _).trans hperKi
  have hDLs : 1 < span DL ∧ span DL < N := by rcases hspL with h | h <;> rw [h] <;> omega
  have hDRs : 1 < span DR ∧ span DR < N := by rcases hspR with h | h <;> rw [h] <;> omega
  obtain ⟨EL, hELω, hELA, hELR, hELN⟩ := exists_endData_row (p := p) (a := 1) (N := N)
    hω hωp (by omega) hDL hRc hspN hrowN hDLs.2 le_rfl hDLs.1
  obtain ⟨ER, hERω', hERA, hERR', hERN⟩ := exists_endData_row (p := p) (a := 1) (N := N)
    hlegR hperR (by omega) (SkewGluing.isConnectedSkew_rotate hDR) hRrc hsprN hrowNr
    (by rw [SkewGluing.span_rotate]; exact hDRs.2) le_rfl
    (by rw [SkewGluing.span_rotate]; exact hDRs.1)
  obtain ⟨EY, hEYω, hEYA, hEYR, hEYN⟩ := exists_endData_row (p := p) (a := 1) (N := N)
    hωKr hperKr (by omega) (SkewGluing.isConnectedSkew_rotate hAK) hRrc hsprN hrowNr
    (by rw [SkewGluing.span_rotate, hspAK]; omega) le_rfl
    (by rw [SkewGluing.span_rotate, hspAK]; omega)
  have hw2 : EL.ω.width = w := by rw [hELω]; exact hwid
  have hwK' : EY.ω.width = EL.ω.width := by
    rw [hEYω, MarkedInner.width_rotate, hwK, hw2]
  have hERω : ER.ω = EL.ω.rotate := by rw [hERω', hELω]
  have hERR : ER.R = rotate EL.R := by rw [hERR', hELR]
  have hwR : ER.ω.width = EL.ω.width := by rw [hERω, MarkedInner.width_rotate]
  obtain ⟨hgrid_tp, hgridQ_tp⟩ := a1_twoMark_grids hχ ⟨u₁, hu₁⟩ hper hwid hp0 hp2 h0 hst ht1
    hωK hperK hRc hspN (by omega) hrowN hD₀ hsD₀ hcellsQ S
  have hEYM : EY.M = t := by rw [← EY.hspA, hEYA, SkewGluing.span_rotate, hspAK]
  have hspH : SkewGluing.span P₂.cells = M * p + w :=
    (Prof.span_cells (P := P₂)).trans hspanP₂
  obtain ⟨cs, s₀, t₀, R₀, C₀, hbase, hI, hT, hcs, hct, hcR, hcC⟩ :=
    capIdentification_of_mark_bdd (ω := ωK) (H := P₂.cells) (p := p) (w := w) (M := M)
      hωK hperKi hKspan hp2 P₂.isConnectedSkew_cells hspH (by omega) hKwin
  have htie : CapTie P₂ p w M cs s₀ t₀ R₀ C₀ := ⟨hbase, hI, hT, hcs, hct, hcR, hcC⟩
  have hwinL_EL : WindowsAgree p EL.ω.E P₁.cells := by rw [hELω]; exact hwinL
  exact a1_twoMark_core (r := r) (p := p) (w := w) (M := M) (t := t) (N := N)
    (P₁ := P₁) (P₂ := P₂) hS hp0 hwp h0 hf hfe hc hcS hr hSf hst ht1 (by omega) (by omega)
    (by omega) EL EY ER (ωL := χ.ω) (ωK := ωK) (DL := DL) (DR := DR) (AK := AK)
    (R := R) hELω hELA hELR hERω hERR hERA hEYω hEYA hEYR hEYM hw2 hwK' hwR
    hspN hELN hEYN hERN hwinL_EL hKwin hsm hP hYc hL hR hgrid_tp hgridQ_tp htie hspP₁ hspanP₂
    hcut₁1 hcut₁2 hcut₂1 hcut₂2 c1 cH

/-- Two-mark `lem_free_action_a1_K` without the cap-table tie. -/
theorem lem_free_action_a1_K {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ht2 : 2 * p + w ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (ωK : MarkedInner) (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hwK : ωK.width = w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ 1 ∧ 1 ≤ a₀ + l)) :
    ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R₀ C₀ : Finset ℕ), IsBase cs s₀ t₀ R₀ C₀ ∧
      ∀ (L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
        (_ : IsPaddedInverse (mulMat w jtSeries) L₀
          (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
          (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)),
      ∀ x, rhoRow w (endGram P₂ w M p) ⬝ᵥ x = 0 →
        projOpOf (Operators.blk (Prof.properPaddedInverse P₂) (1 * p) (1 * p) (w + 1))
          jtSeries (unitU w (endBoardInit P₂ w) jtSeries) *ᵥ x =
        projOpOf L₀ jtSeries (unitU w (endBoardInit P₂ w) jtSeries) *ᵥ x := by
  obtain ⟨cs, s₀, t₀, R₀, C₀, hc, h⟩ :=
    lem_free_action_a1_K_tied hS hχ hch hper hwid hspD h0 hl ht2 hIH ωK hωK hperK hwK hKwin hfree
  exact ⟨cs, s₀, t₀, R₀, C₀, hc.1, h⟩

end SkewRestorationClock.Grid
