/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/NonribbonPrivateWords.lean (cited tensor)
import SkewRestorationTensor.RestorationAssemblyN1
import SkewRestorationClock.Grid.NonribbonPrivateChart

/-!
# Private words of a marked literal inner

In `subsec:marked` the mate's private words are read from the calibrated strips. A large
occurrence identifies the two end windows with those of the specified inner, and the chart
hypotheses of the calibration come from strictly smaller matched components.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators
  SkewRestorationClock.Words SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon

/-- The end windows of the literal inner agree with those of the mate. A large occurrence is
needed: at a cell its diagram is a translate of the literal inner, and at a noncell its chart
identifies the windows with those of its inner. -/
theorem windows_agree_of_literal_inner {r₁ r₂ p w : ℕ} {P₁ : Profile (r₁ + 1)}
    {P₂ : Profile (r₂ + 1)} {K : Diagram} (hK : LiteralInnerClauses p w P₁ P₂ K)
    (hw : w < p) {A B : ℕ} (hAB : IsPosComp (profRows P₂, profCols P₂) A B)
    (hlarge : p ≤ B - A) : WindowsAgree p K P₂.cells := by
  obtain ⟨S, -, hwin, hocc⟩ := hK.2.2 A B hAB hlarge
  have hr : 1 ≤ S.O₂.r := S.O₂.r_pos
  have hs : span (S.cellOf 1) = B - A := by
    simpa using S.span_cellOf 1 hr
  obtain ⟨t, ht⟩ := exists_t_of_setting S hlarge hw
  have ht₁ : 1 ≤ t := by
    by_contra! ht₁
    have : t = 0 := by omega
    subst t
    simp only [zero_mul, zero_add] at ht
    omega
  have hs₁ : p + w ≤ span (S.cellOf 1) := by
    rw [hs, ht]
    simpa using Nat.add_le_add_right (Nat.mul_le_mul_right p ht₁) w
  have htranslate (u : ℤ × ℤ) : WindowsAgree p (translate u K) K :=
    ⟨⟨u, firstWindow_translate hK.1.2.1 u p⟩, ⟨u, lastWindowP_translate hK.1.2.1 u p⟩⟩
  obtain ⟨hcell, hchart, hinner⟩ := hocc 1 le_rfl hr
  rcases hs₁.eq_or_lt with hEq | hLt
  · obtain ⟨u, hu⟩ := hcell hEq.symm
    have hKcell : WindowsAgree p K (S.cellOf 1) := hu.symm ▸ (htranslate u).symm
    exact hKcell.trans (hwin 1 hr)
  · obtain ⟨ψ, hψ, hpψ, hwψ, hchψ⟩ := hchart hLt
    obtain ⟨u, hu⟩ := hinner ψ hψ hpψ hwψ hchψ
    obtain ⟨v, hv⟩ := hchψ
    have hKψ : WindowsAgree p K ψ.ω.E := hu.symm ▸ (htranslate u).symm
    exact hKψ.trans
      ((windowsAgree_composite_inner hψ.2.2.2 hψ.1 hpψ hv).symm.trans (hwin 1 hr))

/-- The private words on profile cells, calibrated with the supplied mark. The only restoration
input is the chart bound on strictly smaller areas at the same pitch.

**Differs from the paper's route.** The clock's private-return theorem supplies the stationary
private words in place of the stationary trace calculation of `sec:paths`. -/
theorem nonribbon_private_bits_on_profiles {r p : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal)
    (hch : χ.IsChartOf P₁.cells) (hp : χ.period = p)
    (hD : ¬ SkewRestorationClock.Ribbon.IsRibbon χ.D) (IH : AreaIH p P₁.cells.card)
    {ω : MarkedInner} (hω : ω.IsLegal) (hωp : ω.period = (p : ℤ))
    (hK : LiteralInnerClauses p χ.ω.width P₁ P₂ ω.E) :
    PrivateBitsFromK p χ.ω.width (span χ.D) P₂.cells ω.E := by
  obtain ⟨-, -, -, -, hw⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hp⟩ hch
  by_cases hw₂ : χ.ω.width + 2 ≤ p
  · obtain ⟨v, hv⟩ := hch
    obtain ⟨A, B, hAB, -, -, -, -, hl⟩ :=
      chart_mate_posComp_of_not_ribbon ⟨hχ, hp⟩ hv hS hD
    have hwin := windows_agree_of_literal_inner hK hw hAB hl
    have hIH := noncell_chart_of_areaIH (P₂ := P₂) hχ ⟨v, hv⟩ hp IH
    have hin : PrivateCalibrationInputs P₁ P₂ p χ.ω.width :=
      ⟨hIH, ω, hω, hωp, hK.2.1, hwin⟩
    obtain ⟨t, LT, R, R', -, -, -, -, hreturn⟩ :=
      privateReturnFinal_chart_source hS hχ ⟨v, hv⟩ hp rfl rfl ⟨A, B, hAB, hl⟩
        hin.1 hω hωp hK.2.1 hwin hw₂ hD
    exact hreturn.bits
  · intro i hi r hrw hrp
    omega

/-- The private return on the specified mate, with exactly the supplied literal inner. -/
theorem nonribbon_private_return (p : ℕ) : NonribbonPrivateReturn p (LiteralInnerRel p) := by
  intro n ih F χ hχ hp hch hn hribbon H _ _ K hK ω hω hE hωp _
  subst K
  obtain ⟨r, P₁, P₂, u, v, hF, hH, hS, hK⟩ := hK
  obtain ⟨t, ht⟩ := hch
  have hch₁ : χ.IsChartOf P₁.cells := by
    refine ⟨-u + t, ?_⟩
    rw [eq_translate_symm hF, ht, SkewGluing.translate_translate]
  have hcard : P₁.cells.card = n := by rw [← hn, hF, card_translate]
  have hIH : AreaIH p P₁.cells.card := hcard ▸ areaIH_of_restorationAt ih
  have hD : ¬ SkewRestorationClock.Ribbon.IsRibbon χ.D := fun h => hribbon h.2
  have hbits := nonribbon_private_bits_on_profiles hS hχ hch₁ hp hD hIH hω hωp hK
  have hspan₁ := (IsProperLegalOfPitch.span_data ⟨hχ, hp⟩ hch₁).1
  have hspan₂ : span P₂.cells = span χ.D * p + χ.ω.width :=
    Prof.span_cells.trans ((span_eq_of_schur_eq' P₂ P₁ hS.symm).trans
      (Prof.span_cells.symm.trans hspan₁))
  intro i hi j hjw hjp
  have hij : i * p + j ≤ span P₂.cells := by
    have hmul := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hmul
    rw [hspan₂]
    omega
  rw [hH, wordX_translate P₂.isConnectedSkew_cells v hij,
    wordY_translate P₂.isConnectedSkew_cells v hij]
  exact hbits i hi j hjw hjp

end SkewRestorationTensor
