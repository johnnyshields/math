/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkAt.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkAction3
import SkewRestorationClock.Grid.FreeActionLocChart
import SkewRestorationClock.Grid.FreeActionAtEnds
import SkewRestorationClock.Grid.FreeActionCapTie
import SkewRestorationClock.Grid.FreeActionTermReg
import SkewRestorationClock.Grid.FreeActionTermDir
import SkewRestorationClock.Grid.FreeCutsCalibrated
import SkewRestorationClock.Grid.EndCutsLt
import SkewRestorationClock.Grid.CapIdentChart
import SkewRestorationClock.Grid.FreeActionTied
import SkewRestorationClock.Strip.RowOuter
import SkewRestorationClock.Windows.BordersWinOccGrid
import SkewRestorationClock.Domino.ChartLargeHeights

/-!
# Two-mark `lem:free-action` at the head `a = t ≥ 2`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(\Cref{lem:free-action}, `a = t ≥ 2`), using an independent legal mark `ωK` on the mate
(`WindowsAgree p ωK.E P₂.cells`) instead of `MateMarkChoice`.

`lem_free_action_at_K_tied` and `lem_free_action_at_K` generalize `lem_free_action_at` / `_rot` to
any legal mark `ωK` of pitch `p` and width `w` whose inner agrees with the end windows of `P₂`.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip SkewRestorationClock.Cell PowerSeries Matrix

set_option maxHeartbeats 800000

/-- Helper: \eqref{eq:strict-product} gridding below `t * p` for `a = t ≥ 2`. -/
private theorem at_twoMark_grids {r p w t N : ℕ} {P₁ P₂ : Profile (r + 1)}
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

/-- Helper: `actionR0` assembly for `a = t ≥ 2` taking `EL`, `TY`, `ER` directly. -/
private theorem at_twoMark_core {r p w M' t N : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) (hp0 : 0 < p) (hwp : w < p)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B)
    {c r' : Lambda} (hf : Prime (compProfile h0).schur)
    (hfe : (compProfile h0).schur = c * MvPolynomial.X (B - A).toPNat' + r')
    (hc : c ≠ 0) (hcS : (B - A).toPNat' ∉ c.vars) (hr : (B - A).toPNat' ∉ r'.vars)
    (hSf : (B - A).toPNat' ∈ (compProfile h0).schur.vars)
    (ha : t * p + w = B - A) (ht1 : 1 ≤ t) (ht2 : 2 ≤ t) (htN : t ≤ N) (htM : t ≤ M' + 1)
    (hMN : M' + 1 ≤ N)
    (EL ER : EndData p t ⊕ TermData (compProfile h0).schur p t)
    (hkL : EndKind EL) (hkR : EndKind ER)
    (TY : TermDataStrip (compProfile h0).schur p t)
    {ωL ωK : MarkedInner} {DL DR AK R : Diagram}
    (hELω : childω EL = ωL) (hELA : childA EL = DL) (hELR : childR EL = R)
    (hERω : childω ER = (childω EL).rotate) (hERR : childR ER = rotate (childR EL))
    (hERA : childA ER = rotate DR)
    (hTYω : TY.ω = ωK.rotate) (hTYA : TY.A = rotate AK) (hTYR : TY.R = rotate R)
    (hTYM : TY.M = t) (hTYw : TY.ω.width = w)
    (hregK : ∀ (K : EndData p t ⊕ TermData (compProfile h0).schur p t)
      (T : TermDataStrip (compProfile h0).schur p t), K = Sum.inr T.toTermData →
      (K = EL ∨ K = ER) → T.M = t ∧ T.ω.width = w)
    (hw2 : (childω EL).width = w) (hwK : TY.ω.width = (childω EL).width)
    (hwR : (childω ER).width = (childω EL).width)
    (hspN : span R = N) (hspRL : span (childR EL) = N) (hspRR : span (childR ER) = N)
    (hRrowL : ∀ i, 1 ≤ i → i ≤ N → wordY (childR EL) i = 0)
    (hwinL : WindowsAgree p (childω EL).E P₁.cells) (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hsm : SmallSeries (compProfile h0).schur (t * p + w)
      (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
          diagU (ωK.rotate.compose (rotate AK)) -
        diagU (ωL.compose DL) * diagU (ωL.rotate.compose (rotate DR))))
    (hP : LocSeries (compProfile h0).schur (t * p + w)
      (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries))
    (hYc : LocSeries (compProfile h0).schur (t * p + w) (diagU (ωK.rotate.compose (rotate AK))))
    (hL : LocSeries (compProfile h0).schur (t * p + w) (diagU (ωL.compose DL)))
    (hR : LocSeries (compProfile h0).schur (t * p + w) (diagU (ωL.rotate.compose (rotate DR))))
    (hgrid_tp : GriddedBelow p (t * p)
      (gammaPair (ωK.rotate.compose (rotate R)) * (gammaPair (ωL.compose R))⁻¹))
    (hgridQ_tp : GriddedBelow p (t * p)
      (gOf (Prof.span (compProfile h0)) jtSeries (Prof.properPaddedInverse (compProfile h0)) *
        (gammaPair (ωL.compose R))⁻¹))
    {cs : AttachCase} {s₀ t₀ : ℕ} {R₀ C₀ : Finset ℕ}
    (htie : CapTie P₂ p w (M' + 1) cs s₀ t₀ R₀ C₀)
    (hspanP₁ : Prof.span P₁ = (M' + 1) * p + w) (hspanP₂ : Prof.span P₂ = (M' + 1) * p + w)
    (hcut₁1 : IsCut (Prof.properPaddedInverse P₁) (w + 1))
    (hcut₁2 : IsCut (Prof.properPaddedInverse P₁) ((M' + 1) * p))
    (hcut₂1 : IsCut (Prof.properPaddedInverse P₂) (w + 1))
    (hcut₂2 : IsCut (Prof.properPaddedInverse P₂) ((M' + 1) * p))
    (c1 : IsCut (Prof.properPaddedInverse P₂) (t * p))
    (cH : IsCut (Prof.properPaddedInverse P₂) (t * p + (w + 1))) :
    FreeHeadActionTied P₂ p (M' + 1) t w := by
  refine FreeHeadActionTied.congr_width hw2 ⟨cs, s₀, t₀, R₀, C₀, htie, fun L₀ h₀ => ?_⟩
  have hp_le : p ≤ t * p := Nat.le_mul_of_pos_left p ht1
  have hBA_pos : 0 < B - A := by rw [← ha]; omega
  have hSv : (((B - A : ℕ).toPNat' : ℕ+) : ℕ) = B - A := PNat.toPNat'_coe hBA_pos
  have hd : t * p + (childω EL).width = t * p + w := by rw [hw2]
  have hQS : (((B - A : ℕ).toPNat' : ℕ+) : ℕ) = SkewGluing.span (compProfile h0).cells := by
    have h1 : SkewGluing.span (compProfile h0).cells = Prof.span (compProfile h0) := Prof.span_cells
    rw [h1, span_compProfile, hSv]
  have hgridQ : GriddedBelow p ((((B - A : ℕ).toPNat' : ℕ+) : ℕ) - t * p + 1)
      (gOf (Prof.span (compProfile h0)) jtSeries (Prof.properPaddedInverse (compProfile h0)) *
        (gammaPair ((childω EL).compose (childR EL)))⁻¹) := by
    rw [hELω, hELR, hSv, ← ha]
    exact hgridQ_tp.mono (by omega)
  have hwL : ωL.width = w := by rw [← hELω, hw2]
  have hgrid : GriddedBelow p ((childω EL).width + 1)
      (gammaPair (TY.ω.compose TY.R) * (gammaPair ((childω EL).compose (childR EL)))⁻¹) := by
    rw [hTYω, hTYR, hELω, hELR, hwL]
    exact hgrid_tp.mono (by omega)
  obtain ⟨sL, tL, NL, hωL, hpL, hf2L, hphL, hAL, hRL, hspL', hRrowL', ha1L, haNL⟩ := childStrip EL
  have hp_BA : p ≤ B - A := by rw [← ha]; omega
  have hreg := stripGammaReg_strip hf hfe hc hcS hr (l := 1) (a := t) (m := N * p + w)
    hωL hpL hf2L hRL hspRL hRrowL (by rw [hSv]; exact hp_BA)
  let EL_se := StripEnd.ofChild hf EL
  let EY_se := StripEnd.ofChild hf (Sum.inr TY.toTermData)
  let ER_se := StripEnd.ofChild hf ER
  have hLocU : LocSeries (compProfile h0).schur (t * p + EL_se.ω.width)
      (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) := by
    change LocSeries _ (t * p + (childω EL).width) _; rw [hd]; exact hP
  have hLocE : LocSeries (compProfile h0).schur (t * p + EL_se.ω.width) EY_se.C.U := by
    rw [EY_se.hU, StripEnd.ofChild_ω, StripEnd.ofChild_A]
    change LocSeries _ (t * p + (childω EL).width) (diagU (TY.ω.compose TY.A))
    rw [hd, hTYω, hTYA]; exact hYc
  have hLocL : LocSeries (compProfile h0).schur (t * p + EL_se.ω.width) EL_se.C.U := by
    rw [EL_se.hU, StripEnd.ofChild_ω, StripEnd.ofChild_A]
    change LocSeries _ (t * p + (childω EL).width) (diagU ((childω EL).compose (childA EL)))
    rw [hd, hELω, hELA]; exact hL
  have hLocR : LocSeries (compProfile h0).schur (t * p + EL_se.ω.width) ER_se.C.U := by
    rw [ER_se.hU, StripEnd.ofChild_ω, StripEnd.ofChild_A]
    change LocSeries _ (t * p + (childω EL).width) (diagU ((childω ER).compose (childA ER)))
    rw [hd, hERω, hELω, hERA]; exact hR
  have hSN : B - A ≤ N * p + w := by
    rw [← ha]
    have := Nat.mul_le_mul_right p htN
    omega
  have hMp : 0 < (M' + 1) * p := Nat.mul_pos (by omega) hp0
  have hMV : Prof.span P₂ ≤ N * p + w := by
    rw [hspanP₂]
    have := Nat.mul_le_mul_right p hMN
    omega
  have hwP₂ : t * p + ((childω EL).width + 1) ≤ Prof.span P₂ + 1 := by
    rw [hw2, hspanP₂]
    have := Nat.mul_le_mul_right p htM
    omega
  have hmL : span (childR EL) * p + (childω EL).width ≤ N * p + w := by rw [hspRL, hw2]
  have hmY : TY.N * p + TY.ω.width ≤ N * p + w := by
    rw [← TY.hspR, hTYR, SkewGluing.span_rotate, hspN, hTYw]
  have hmR : span (childR ER) * p + (childω ER).width ≤ N * p + w := by rw [hspRR, hwR, hw2]
  have hΓ0 : constantCoeff (gammaPair ((childω EL).compose (childR EL))) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  have hone : gammaPair ((childω EL).compose (childR EL)) *
      (gammaPair ((childω EL).compose (childR EL)))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hΓ0
  have hΓR : gammaPair ((childω ER).compose (childR ER)) =
      gammaPair ((childω EL).compose (childR EL)) := by
    rw [hERω, hERR, MarkedInner.rotate_compose hRL.2.1 (childω EL),
      gammaPair_rotate (hωL.isConnectedSkew_compose hRL)]
  have hY_all : ∀ x : Fin ((childω EL).width + 1) → Lambda,
      (∀ i, (B - A).toPNat' ∉ (x i).vars) →
      rhoRow (childω EL).width
        (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
          unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) ⬝ᵥ
        lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        Direction (compProfile h0).schur (N * p + w) (t * p) (lamVec x) D
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
            (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
              unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (childω EL).width t p (lamVec x)) →
        EL_se.C.Dir D
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
            (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
              unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (childω EL).width t p (lamVec x)) ∧
        EY_se.C.Dir D
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
            (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
              unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (childω EL).width t p (lamVec x)) ∧
        ER_se.C.Dir D
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
            (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
              unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (childω EL).width t p (lamVec x)) := by
    intro x _ hx D hdir
    have hlocD := hdir.1
    have hv := hdir.2.2.1
    refine ⟨dir_of_kind hf EL hkL (childω EL) (childR EL) (fun y => y = lamVec x) rfl
        (by rw [hone]; exact griddedBelow_one') hmL
        (fun T hT y _ _ _ hlocD' _ n => by
          obtain ⟨hM, hwT⟩ := hregK EL T hT (Or.inl rfl)
          exact reg_terminalFactor hf hfe hc hcS hr T (by rw [hM, hwT, hSv]; exact ha.symm)
            (by rw [hM]; exact ht2) hlocD' n)
        (lamVec x) rfl hx D hlocD hv,
      hY_inr_gen_le hf TY (childω EL) (childR EL) hwK (fun y => y = lamVec x) hmY
        (by rw [hTYM, hTYω, hTYR, hELω, hELR]; exact hgrid_tp)
        (fun y _ _ D' hlocD' _ n =>
          reg_terminalFactor hf hfe hc hcS hr TY (by rw [hTYM, hTYw, hSv]; exact ha.symm)
            (by rw [hTYM]; exact ht2) hlocD' n)
        (lamVec x) rfl hx D hlocD hv,
      dir_of_kind hf ER hkR (childω EL) (childR EL) (fun y => y = lamVec x) hwR
        (by rw [hΓR, hone]; exact griddedBelow_one') hmR
        (fun T hT y _ _ _ hlocD' _ n => by
          obtain ⟨hM, hwT⟩ := hregK ER T hT (Or.inr rfl)
          exact reg_terminalFactor hf hfe hc hcS hr T (by rw [hM, hwT, hSv]; exact ha.symm)
            (by rw [hM]; exact ht2) hlocD' n)
        (lamVec x) rfl hx D hlocD hv⟩
  have hw2_se : EL_se.ω.width = w := hw2
  have hd_se : t * p + EL_se.ω.width = t * p + w := hd
  have hELω_se : EL_se.ω = ωL := hELω
  have hELA_se : EL_se.A = DL := hELA
  have hELR_se : EL_se.R = R := hELR
  exact actionR0_of_chart_free_head_twoMark (p := p) (a := t) (l := 1) (mv := N * p + w)
    (M := M' + 1) P₁ P₂ hS hf hfe hc hcS hr hSf hMV EL_se EY_se ER_se
    (by change (childOf hf (Sum.inr TY.toTermData)).n = (childω EL).width
        rw [childOf_n]; exact hwK)
    hERω hERR hwR (ωK := ωK) (AK := AK) (DR := DR) hTYω hTYA hERA hwP₂
    (by rw [hSv, ← ha]; exact Nat.le_add_right _ _) htM ⟨hLocU, hLocE, hLocL, hLocR⟩ hwinL hKwin
    (by rw [hd_se, hELω_se, hELA_se]; exact hsm)
    le_rfl (by rw [hELR_se, hspN]; omega)
    (by rw [hSv, one_mul]; exact hp_BA) hreg (by rw [hSv]; exact hSN)
    (by rw [hSv, hw2_se]; exact ⟨0, by rw [← ha]; simp⟩)
    (by rw [hSv, hw2_se, ← ha])
    (compProfile h0) rfl hQS hgridQ hgrid hY_all htie.1
    (by rw [hw2_se]; exact hspanP₁.symm)
    (by rw [hw2_se]; exact hspanP₂.symm)
    hMp (by rw [hw2_se]; exact hcut₁1) hcut₁2
    (by rw [hw2_se]; exact hcut₂1) hcut₂2
    c1 (by rw [hw2_se]; exact cH)
    (by rw [hw2_se]; exact htie.2.1)
    (by rw [hw2_se]; exact htie.2.2.1) L₀ h₀

set_option maxHeartbeats 2500000 in
/-- **Two-mark `lem:free-action` at `a = t ≥ 2`, with the cap-table tie.** -/
theorem lem_free_action_at_K_tied {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a * p + w = B - A) (ha2 : 2 ≤ a)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (ωK : MarkedInner) (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hwK : ωK.width = w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) :
    FreeHeadActionTied P₂ p M a w := by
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
    ⟨D₀, u₀, hD₀, hsD₀, hcellsQ⟩, ⟨a₀, ha₀, ha₀M⟩, ⟨uK, hocc₂⟩, hle, hsm, hP, hYc, hL, hR⟩ :=
    normalBorder_loc_chart_source (a := a) hS hχ hch hper hwid hspD h0 hl hIH hωK hperKi hKspan
      hKwin (Or.inr ha) hfree
  have hta : t = a := by
    have : t * p = a * p := by omega
    exact Nat.eq_of_mul_eq_mul_right hp0 this
  subst hta
  have haM : t ≤ M := by omega
  have hspP₁ : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hspP₂ : Prof.span P₂ = M * p + w :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans hspP₁
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨⟨hcut₁1, -⟩, -, -, ⟨hcut₁2, -⟩⟩ := chart_source_end_cuts_of_lt (M' := M') (P₁ := P₁)
    (P₂ := P₁) rfl hχ hch hper hwid hp2 (by omega) hwp hspF
  obtain ⟨⟨hcut₂1, -⟩, -, -, ⟨hcut₂2, -⟩⟩ := chart_source_end_cuts_of_lt (M' := M') hS hχ hch hper
    hwid hp2 (by omega) hwp hspF
  have hfc := freeHeadCuts_chart_source hS hχ hch hper hwid hspD ⟨A, B, h0, hl⟩ hIH hωK hperKi
    hKspan hKwin
  have hnc : ¬ (∃ a₀ l, LargeComp P₂ p w a₀ l ∧ a₀ ≤ t ∧ t ≤ a₀ + l) := by
    rintro ⟨a₁, l, h1, h2, h3⟩
    exact hfree a₁ l h1 ⟨h2, h3⟩
  obtain ⟨c1, cH⟩ := hfc t haM hnc
  obtain ⟨c, r', hfe, hc, hcS, hr, hpS, -⟩ : ∃ c r' : Lambda,
      (compProfile h0).schur = c * MvPolynomial.X (B - A).toPNat' + r' ∧ c ≠ 0 ∧
        (B - A).toPNat' ∉ c.vars ∧ (B - A).toPNat' ∉ r'.vars ∧ p ≤ B - A ∧ p + w < B - A := by
    obtain ⟨c, r', hfe, hc, hcS, hr⟩ := prime_form_of_profileOcc S.O₂ S.hs S.hd
    exact ⟨c, r', hfe, hc, hcS, hr, hl, by nlinarith⟩
  have hf := S.hf
  have hSv : (((B - A : ℕ).toPNat' : ℕ+) : ℕ) = B - A := PNat.toPNat'_coe (by omega)
  have hlargeM : t < M' + 1 := by omega
  obtain ⟨u₁, hu₁⟩ := hch
  have hwinL : WindowsAgree p χ.ω.E P₁.cells := (windowsAgree_composite_inner hω hχ.1 hωp hu₁).symm
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = M' + 1 + t + 1 := ⟨M' + 1 + t + 1, rfl⟩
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
      (compProfile h0).schur ∣ (cellProfile (ωK.rotate.compose (rotate AK))).2.schur) := by
    rw [SkewGluing.span_rotate, hspAK]
    exact Or.inr ⟨rfl, dvd_schur_rotate_compose hωK hAK (schur_dvd_occ_composite S.O₂ S.O₂.r_pos hocc₂)⟩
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
    (S := (B - A : ℕ).toPNat') hωKr hperKr (by omega) (SkewGluing.isConnectedSkew_rotate hAK) hRrc
    hsprN hrowNr hAKN ha2 hf hfe hc hcS hr
    (by rw [hSv, MarkedInner.width_rotate, hwK]; exact ha.symm) hdivY
  obtain ⟨TY, hTYeq, -⟩ : ∃ T : TermDataStrip (compProfile h0).schur p t,
      EY = Sum.inr T.toTermData ∧ t = span (rotate AK) := by
    rcases hkY with ⟨E', -, hlt⟩ | hT
    · rw [SkewGluing.span_rotate, hspAK] at hlt; omega
    · exact hT
  have hTYω : TY.ω = ωK.rotate := by
    have : childω EY = TY.ω := by rw [hTYeq]; rfl
    rw [← this]; exact hEYω
  have hTYA : TY.A = rotate AK := by
    have : childA EY = TY.A := by rw [hTYeq]; rfl
    rw [← this]; exact hEYA
  have hTYR : TY.R = rotate R := by
    have : childR EY = TY.R := by rw [hTYeq]; rfl
    rw [← this]; exact hEYR
  have hTYM : TY.M = t := by rw [← TY.hspA, hTYA, SkewGluing.span_rotate, hspAK]
  have hTYw : TY.ω.width = w := by rw [hTYω, MarkedInner.width_rotate, hwK]
  have hw2 : (childω EL).width = w := by rw [hELω]; exact hwid
  have hERω : childω ER = (childω EL).rotate := by rw [hERω0, hELω]
  have hERR : childR ER = rotate (childR EL) := by rw [hERR0, hELR]
  have hwK' : TY.ω.width = (childω EL).width := by rw [hTYw, hw2]
  have hRw : (childω ER).width = (childω EL).width := by rw [hERω, MarkedInner.width_rotate]
  have hspRL : span (childR EL) = N := by rw [hELR, hspN]
  have hspRR : span (childR ER) = N := by rw [hERR0, hsprN]
  have hRrowL' : ∀ i, 1 ≤ i → i ≤ N → wordY (childR EL) i = 0 := by
    rw [hELR]; exact hrowN
  obtain ⟨hgrid_tp, hgridQ_tp⟩ := at_twoMark_grids hχ ⟨u₁, hu₁⟩ hper hwid hp0 hp2 h0 hst ht1
    hωK hperK hRc hspN (by omega) hrowN hD₀ hsD₀ hcellsQ S
  have hspH : SkewGluing.span P₂.cells = (M' + 1) * p + w :=
    (Prof.span_cells (P := P₂)).trans hspP₂
  obtain ⟨cs, s₀, t₀, R₀, C₀, hbase, hI, hT, hcs, hct, hcR, hcC⟩ :=
    capIdentification_of_mark_bdd (ω := ωK) (H := P₂.cells) (p := p) (w := w) (M := M' + 1)
      hωK hperKi hKspan hp2 P₂.isConnectedSkew_cells hspH (by omega) hKwin
  have htie : CapTie P₂ p w (M' + 1) cs s₀ t₀ R₀ C₀ := ⟨hbase, hI, hT, hcs, hct, hcR, hcC⟩
  have hregK : ∀ (K : EndData p t ⊕ TermData (compProfile h0).schur p t)
      (T : TermDataStrip (compProfile h0).schur p t), K = Sum.inr T.toTermData →
      (K = EL ∨ K = ER) → T.M = t ∧ T.ω.width = w := by
    intro K T hKT hKc
    have hA : t = span (childA K) ∧ (childω K).width = w := by
      rcases hKc with rfl | rfl
      · exact ⟨by rw [hELA]; exact hkL.span_eq T hKT, hw2⟩
      · exact ⟨by rw [hERA]; exact hkR.span_eq T hKT, by
          rw [hERω0, MarkedInner.width_rotate, hwid]⟩
    have e1 : childA K = T.A := by rw [hKT]; rfl
    have e2 : childω K = T.ω := by rw [hKT]; rfl
    exact ⟨by rw [← T.hspA, ← e1]; exact hA.1.symm, by rw [← e2]; exact hA.2⟩
  have hwinL_EL : WindowsAgree p (childω EL).E P₁.cells := by rw [hELω]; exact hwinL
  exact at_twoMark_core (r := r) (p := p) (w := w) (M' := M') (t := t) (N := N)
    (P₁ := P₁) (P₂ := P₂) hS hp0 hwp h0 hf hfe hc hcS hr S.top_mem ha ht1 ha2 (by omega) haM
    (by omega) EL ER hkL.kind hkR.kind TY (ωL := χ.ω) (ωK := ωK) (DL := DL) (DR := DR)
    (AK := AK) (R := R) hELω hELA hELR hERω hERR hERA hTYω hTYA hTYR hTYM hTYw
    hregK hw2 hwK' hRw hspN hspRL hspRR hRrowL' hwinL_EL hKwin hsm hP hYc hL hR hgrid_tp
    hgridQ_tp htie hspP₁ hspP₂ hcut₁1 hcut₁2 hcut₂1 hcut₂2 c1 cH

/-- Two-mark `lem_free_action_at_K` without the cap-table tie. -/
theorem lem_free_action_at_K {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a * p + w = B - A) (ha2 : 2 ≤ a)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (ωK : MarkedInner) (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hwK : ωK.width = w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) :
    ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R₀ C₀ : Finset ℕ), IsBase cs s₀ t₀ R₀ C₀ ∧
      ∀ (L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
        (_ : IsPaddedInverse (mulMat w jtSeries) L₀
          (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
          (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)),
      ∀ x, rhoRow w (endGram P₂ w M p) ⬝ᵥ x = 0 →
        projOpOf (Operators.blk (Prof.properPaddedInverse P₂) (a * p) (a * p) (w + 1))
          jtSeries (unitU w (endBoardInit P₂ w) jtSeries) *ᵥ x =
        projOpOf L₀ jtSeries (unitU w (endBoardInit P₂ w) jtSeries) *ᵥ x := by
  obtain ⟨cs, s₀, t₀, R₀, C₀, hc, h⟩ :=
    lem_free_action_at_K_tied hS hχ hch hper hwid hspD h0 hl ha ha2 hIH ωK hωK hperK hwK hKwin hfree
  exact ⟨cs, s₀, t₀, R₀, C₀, hc.1, h⟩

end SkewRestorationClock.Grid
