/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkAction3.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkLowEnds
import SkewRestorationClock.Grid.TwoMarkGammaQ
import SkewRestorationClock.Grid.FreeActionStripEndAction
import SkewRestorationClock.Grid.FreeActionStripEndChart
import SkewRestorationClock.Grid.FreeActionChiDef
import SkewRestorationClock.Grid.FreeActionDirComp
import SkewRestorationClock.Grid.FreeActionGammaLow

/-!
# Two-mark `actionR0` of `lem:free-action` at a free head of a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(\Cref{lem:free-action}) and «Calibration on the pitch grid» (\eqref{eq:strict-product},
\eqref{eq:two-frames}) without the single-mark shortcut `MateMarkChoice`.

`actionR0_of_chart_free_head_twoMark` replaces:
* `eQ`/`hmark` by `hgridQ : GriddedBelow p (S - a p + 1) (gOf Q * (gammaPair (EL.ω ∘ EL.R))⁻¹)`
  and `hgrid : GriddedBelow p (w + 1) (gammaPair (EY.ω ∘ EY.R) * (gammaPair (EL.ω ∘ EL.R))⁻¹)`
  from `TwoMarkGammaQ.twoMark_gammaRatio_and_gOf`;
* `hori` (`LowEnds` of the mate against `χ.ω`) by `WindowsAgree` of the source `P₁` against
  `EL.ω` (the chart's mark) and `WindowsAgree` of the mate `P₂` against `ωK` (`EY.ω.rotate`),
  combined via `TwoMarkLowEnds.hsum_two_marks` (\eqref{eq:two-frames}) and `hWL_of_gridded`.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

variable {p a : ℕ} {fpr : Lambda}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

/-- **Two-mark action of a free head on `R_0`, for source ends and incident child of any
`StripEnd` kind.** -/
theorem actionR0_of_chart_free_head_twoMark {l mv : ℕ} {S : ℕ+} {c r : Lambda}
    {ν M : ℕ} (P₁ P₂ : Profile (ν + 1)) (hS : P₁.schur = P₂.schur)
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (hSf : S ∈ fpr.vars) (hmv : Prof.span P₂ ≤ mv)
    (EL EY ER : StripEnd fpr p a)
    (hK : EY.C.n = EL.ω.width)
    (hERω : ER.ω = EL.ω.rotate) (hERR : ER.R = rotate EL.R)
    (hR : ER.ω.width = EL.ω.width)
    {ωK : MarkedInner} {AK DR : Diagram} (hEω : EY.ω = ωK.rotate)
    (hEA : EY.A = rotate AK) (hERA : ER.A = rotate DR)
    (hw : a * p + (EL.ω.width + 1) ≤ Prof.span P₂ + 1)
    (haS : a * p ≤ (S : ℕ)) (haM : a ≤ M)
    (hloc : LocSeries fpr (a * p + EL.ω.width)
        (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ∧
      LocSeries fpr (a * p + EL.ω.width) EY.C.U ∧
      LocSeries fpr (a * p + EL.ω.width) EL.C.U ∧
      LocSeries fpr (a * p + EL.ω.width) ER.C.U)
    (hwinL : WindowsAgree p EL.ω.E P₁.cells)
    (hwinK : WindowsAgree p ωK.E P₂.cells)
    (hsm : SmallSeries fpr (a * p + EL.ω.width)
      (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
          diagU (ωK.rotate.compose (rotate AK)) -
        diagU (EL.ω.compose EL.A) *
          diagU (EL.ω.rotate.compose (rotate DR))))
    (hl : 1 ≤ l) (hlN : l ≤ span EL.R) (hS1 : l * p ≤ (S : ℕ))
    (hreg : StripGammaReg fpr EL.ω EL.R p l a mv)
    (hSmv : (S : ℕ) ≤ mv)
    (hmodS : p ∣ (S : ℕ) - a * p - EL.ω.width)
    (haw : a * p + EL.ω.width ≤ (S : ℕ))
    {q : ℕ} (Q : Profile q) (hQ : Q.schur = fpr) (hQS : (S : ℕ) = SkewGluing.span Q.cells)
    (hgridQ : GriddedBelow p ((S : ℕ) - a * p + 1)
      (gOf (Prof.span Q) jtSeries (Prof.properPaddedInverse Q) *
        (gammaPair (EL.ω.compose EL.R))⁻¹))
    (hgrid : GriddedBelow p (EL.ω.width + 1)
      (gammaPair (EY.ω.compose EY.R) *
        (gammaPair (EL.ω.compose EL.R))⁻¹))
    (hY : ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
        unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        Direction fpr mv (a * p) (lamVec x) D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
              unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            EL.ω.width a p (lamVec x)) →
        EL.C.Dir D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
              unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            EL.ω.width a p (lamVec x)) ∧
        EY.C.Dir D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
              unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            EL.ω.width a p (lamVec x)) ∧
        ER.C.Dir D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
              unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            EL.ω.width a p (lamVec x)))
    {cs : AttachCase} {s₀ t₀ : ℕ} {R₀ C₀ : Finset ℕ}
    (hbase : IsBase cs s₀ t₀ R₀ C₀)
    (hspanP₁ : M * p + EL.ω.width = Prof.span P₁)
    (hspanP₂ : M * p + EL.ω.width = Prof.span P₂) (hpos : 0 < M * p)
    (hcut₁1 : IsCut (Prof.properPaddedInverse P₁) (EL.ω.width + 1))
    (hcut₁2 : IsCut (Prof.properPaddedInverse P₁) (M * p))
    (hcut₂1 : IsCut (Prof.properPaddedInverse P₂) (EL.ω.width + 1))
    (hcut₂2 : IsCut (Prof.properPaddedInverse P₂) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse P₂) (a * p))
    (cH : IsCut (Prof.properPaddedInverse P₂) (a * p + (EL.ω.width + 1)))
    (hI : headLists (wordX P₂.cells) (wordY P₂.cells) p EL.ω.width 0 =
      slotHead cs s₀ t₀ R₀ C₀ 0 1)
    (hT : headLists (wordX P₂.cells) (wordY P₂.cells) p EL.ω.width M =
      slotHead cs s₀ t₀ R₀ C₀ 1 0)
    (L₀ : Matrix (Fin (EL.ω.width + 1)) (Fin (EL.ω.width + 1)) LambdaField)
    (h₀ : IsPaddedInverse (mulMat EL.ω.width jtSeries) L₀
      (Finset.univ.filter fun c : Fin (EL.ω.width + 1) =>
        (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
      (Finset.univ.filter fun r : Fin (EL.ω.width + 1) =>
        (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)) :
    ∀ x, rhoRow EL.ω.width (endGram P₂ EL.ω.width M p) ⬝ᵥ x = 0 →
      projOpOf (Operators.blk (Prof.properPaddedInverse P₂) (a * p) (a * p)
          (EL.ω.width + 1))
        jtSeries (unitU EL.ω.width (endBoardInit P₂ EL.ω.width) jtSeries) *ᵥ x =
      projOpOf L₀ jtSeries
        (unitU EL.ω.width (endBoardInit P₂ EL.ω.width) jtSeries) *ᵥ x := by
  obtain ⟨sK, tK, NK, hωK, hpK, hf2K, hphK, hAK, hRK, hspK, hRrowK, ha1K, haNK⟩ := EY.facts
  obtain ⟨sL, tL, NL, hωL, hpL, hf2L, hphL, hAL, hRL, hspL, hRrowL, ha1L, haNL⟩ := EL.facts
  obtain ⟨sR, tR, NR, hωR, hpR, hf2R, hphR, hAR, hRR, hspR, hRrowR, ha1R, haNR⟩ := ER.facts
  have hwK : EY.ω.width = EL.ω.width := EY.hn.symm.trans hK
  have hM1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h] at hpos; simp at hpos
    · exact h
  have hLH := Prof.isPaddedInverse_properPaddedInverse P₂
  have h0H := Prof.properPadded_zero_notMem P₂
  have lH := Prof.properPadded_last_notMem P₂
  have hrr : EY.ω.rotate = ωK := by rw [hEω, MarkedInner.rotate_rotate]
  have hwinK' : WindowsAgree p EY.ω.rotate.E P₂.cells := by rw [hrr]; exact hwinK
  have hωK' : EY.ω.rotate.IsLegal := MarkedInner.isLegal_rotate hωK
  have hpK' : EY.ω.rotate.period = p := (MarkedInner.period_rotate _).trans hpK
  have hR'' : IsConnectedSkew (rotate EY.R) := SkewGluing.isConnectedSkew_rotate hRK
  have hspR'' : span (rotate EY.R) = NK := by rw [SkewGluing.span_rotate]; exact hspK
  have hwK' : EY.ω.rotate.width = EL.ω.width := (MarkedInner.width_rotate _).trans hwK
  have hLowK : LowEnds (Finset.univ.image (Prof.properCol P₂))
      (Finset.univ.image (Prof.properRow P₂)) EY.ω.rotate p (rotate EY.R) :=
    lowEnds_of_windowsAgree hωK' hpK' hf2K P₂ hM1
      (by rw [hwK']; exact hspanP₂.symm) hwinK' hR''
  have hW := W_low_eq_of_lowEnds hLH h0H lH hωK' hpK' hf2K hR'' (by omega) hLowK
  have hWK : ∀ n ≤ EL.ω.width,
      coeff n (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
        unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) =
        coeff n (jtSeries * gammaPair (EY.ω.compose EY.R)) := fun n hn => by
    have := hW n (by rw [hwK']; exact hn)
    rwa [MarkedInner.rotate_compose hRK.2.1 EY.ω,
      gammaPair_rotate (hωK.isConnectedSkew_compose hRK)] at this
  have hww : EL.ω.width < p := width_lt_of_legal hωL hpL
  have hWL := hWL_of_gridded hww (constantCoeff_gammaPair _) (constantCoeff_gammaPair _)
    hgrid hWK
  have hQs : Prof.span Q = (S : ℕ) := (Prof.span_cells (P := Q)).symm.trans hQS.symm
  have hχ := chi_properPadded_eq Q hfe hcS hr hQ hQS
  have hgridQ' : GriddedBelow p (Prof.span Q - a * p + 1)
      (gOf (Prof.span Q) jtSeries (Prof.properPaddedInverse Q) *
        (gammaPair (EL.ω.compose EL.R))⁻¹) := by
    have e : Prof.span Q - a * p + 1 = (S : ℕ) - a * p + 1 := by omega
    rw [e]; exact hgridQ
  have hD : ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
        unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∃ D : DerOn LambdaField, Direction fpr mv (a * p) (lamVec x) D
        (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
          (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
            unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
          EL.ω.width a p (lamVec x)) := fun x _ hρ =>
    direction_of_strip_gridded_ext hωL hpL hf2L hRL hspL hRrowL hl (by rw [← hspL]; exact hlN)
      hww hS1 ha1L hWL x hf hfe hc hcS hr hSf (Prof.span Q) mv (by omega) (by omega)
      (by rw [hQs]; exact hmodS) hreg (Prof.isPaddedInverse_properPaddedInverse Q) hχ hgridQ' hρ
  have hBm : castMat hK EY.C.Bm = castMat hwK (neutralHead EY.ω EY.R p a) := by
    rw [← EY.hBm, castMat_castMat]
  have hnat : ∃ L₁ : Matrix (Fin (EL.ω.width + 1)) (Fin (EL.ω.width + 1)) LambdaField,
      (IsPaddedInverse (mulMat EL.ω.width jtSeries) L₁
        (Finset.univ.filter fun c : Fin (EL.ω.width + 1) =>
          (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
        (Finset.univ.filter fun r : Fin (EL.ω.width + 1) =>
          (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1) ∨
       IsPaddedInverse (mulMat EL.ω.width jtSeries) L₁
        (Finset.univ.filter fun c : Fin (EL.ω.width + 1) =>
          (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 1 1).2)
        (Finset.univ.filter fun r : Fin (EL.ω.width + 1) =>
          (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 1 1).1)) ∧
      adj (gram EL.ω.width
          (jtSeries * unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
          unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries))
        (castMat hK EY.C.Bm) =
      projOpOf L₁ jtSeries (unitU EL.ω.width (endBoardInit P₂ EL.ω.width) jtSeries) := by
    obtain ⟨L₁, hL₁, hEq⟩ := hnat_core (a := a) (N := NK) (K := M) (ωK := EY.ω.rotate)
      (ωE := EY.ω) (R'' := rotate EY.R) (RE := EY.R) P₂ hωK' hpK' hf2K hR''
      hspR'' (wordY_rotate_row hRK hspK hRrowK) ha1K haNK
      (MarkedInner.rotate_rotate _).symm SkewGluing.rotate_rotate.symm hwK' hwK hM1
      hspanP₂ hwinK' hcut₂1 (fun n hn => hW n (by rw [hwK']; exact hn))
      hbase hI hT
    exact ⟨L₁, hL₁, by rw [hBm]; exact hEq⟩
  have hsum : castMat (EY.hn.symm.trans hK) (neutralHeadTurn EY.ω EY.A p 0) +
      castMat (EY.hn.symm.trans hK) (neutralHead EY.ω EY.A p 0) =
      neutralHead EL.ω EL.A p 0 + castMat hR (neutralHead ER.ω ER.A p 0) :=
    hsum_two_marks (P₁ := P₁) (P₂ := P₂) (hspanP₂.symm.trans hspanP₁) hS
      (by rw [← hspanP₁]; omega) hωL hpL hf2L hωK' hpK' hAL
      (SkewGluing.isConnectedSkew_rotate hAR) (SkewGluing.isConnectedSkew_rotate hAK)
      (MarkedInner.rotate_rotate _).symm SkewGluing.rotate_rotate.symm hERω
      SkewGluing.rotate_rotate.symm hwK hR hwK' (by rw [← hspanP₁]; omega)
      hcut₁1 ((show Prof.span P₁ - EL.ω.width = M * p by omega) ▸ hcut₁2)
      hcut₂1 ((show Prof.span P₂ - EL.ω.width = M * p by omega) ▸ hcut₂2)
      (lowEnds_of_windowsAgree hωL hpL hf2L P₁ hM1 hspanP₁.symm hwinL hAL)
      (lowEnds_of_windowsAgree hωL hpL hf2L P₁ hM1 hspanP₁.symm hwinL
        (SkewGluing.isConnectedSkew_rotate hAR))
      (lowEnds_of_windowsAgree hωK' hpK' hf2K P₂ hM1 (by rw [hwK']; exact hspanP₂.symm)
        hwinK' (SkewGluing.isConnectedSkew_rotate hAK))
  have hnb := hnb_of_ends_se EL ER EY rfl rfl hERω hERA hEω hEA hsm
  obtain ⟨L₁, hL₁, hA⟩ := hnat
  have hfin := free_action_final_strip_closed_se hf hfe hc hcS hr hmv EL EY ER hK hERω hERR hR hsum
    hw hLH h0H lH c1 cH haS hWL hLowK hloc hnb hD hY
  rw [hA] at hfin
  exact actionR0_of_agreesOnR0 P₂ hbase hspanP₂ hpos hcut₂1 hcut₂2 c1 cH hw hI hT L₁ hL₁ hfin L₀ h₀

end SkewRestorationClock.Grid
