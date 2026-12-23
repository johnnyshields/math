/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionStripEndAction.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionStripEndClosed
import SkewRestorationClock.Grid.FreeActionTermAction
import SkewRestorationClock.Grid.FreeActionSumsSwap
import SkewRestorationClock.Grid.FreeActionGammaLow

/-!
# `lem:free-action` at a free head of a chart source with ends of either kind

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t`): "the principal projection agrees on `R_0` with a native neutral
projection", where the left end, the right end and the incident child are each non-terminal or
terminal at the head.

`hD_of_gridded_se` is `hD_of_gridded` for a left `StripEnd`.
`actionR0_of_free_action_strip_se` is `actionR0_of_free_action_strip_child_er` with the two source
ends of either kind and the four regularity facts `hloc` an input: for `a p + w < S` they follow
from the cuts (`hloc_of_heights`), at `a p + w = S` from the regular prefix of the board
(`locSeries_prefix`, `locSeries_prefix_turn`) and the regularity of the signals of the occurrence
components through their span (`locSeries_diagU_comp`, `locSeries_diagU_comp_turn`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

variable {p a : ℕ} {fpr : Lambda}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

/-- **`hD_of_gridded` for a left `StripEnd`.**  The mate board `LH` of span `m` gives the Gram
series `W` (`hLowL`); the terminal value `χ` is that of a SEPARATE board `LC` of span `mc` (the
board of the component of the prime, `mc = S`: for the mate board `χ ≠ f / c` by
`chi_ne_of_vars_lt`); the direction is a variation through `mv ≥ m, mc`. -/
theorem hD_of_gridded_se {S : ℕ+} {c r : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (hSf : S ∈ fpr.vars) {m mc mv l : ℕ} (hmv : m ≤ mv) (hmc : mc ≤ mv) (EL : StripEnd fpr p a)
    (hl : 1 ≤ l)
    (hlN : l ≤ span (EL.R)) (hS1 : l * p ≤ (S : ℕ))
    (hw : a * p + ((EL.ω).width + 1) ≤ m + 1)
    (hwc : a * p + ((EL.ω).width + 1) ≤ mc + 1)
    (hmod : p ∣ mc - a * p - (EL.ω).width)
    (hreg : StripGammaReg fpr (EL.ω) (EL.R) p l a mv)
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH)
    (hWL : ∀ n ≤ (EL.ω).width,
      coeff n (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) =
        coeff n (jtSeries * gammaPair ((EL.ω).compose (EL.R))))
    {CC IC : Finset (Fin (mc + 1))} {LC : Matrix (Fin (mc + 1)) (Fin (mc + 1)) LambdaField}
    (hLC : IsPaddedInverse (mulMat mc jtSeries) LC CC IC)
    (hχdef : coeff mc (valueV mc LC jtSeries) =
      algebraMap Lambda LambdaField fpr / algebraMap Lambda LambdaField c)
    (hgrid : GriddedBelow p (mc - a * p + 1)
      (gOf mc jtSeries LC * (gammaPair ((EL.ω).compose (EL.R)))⁻¹)) :
    ∀ x : Fin ((EL.ω).width + 1) → Lambda,
      rhoRow (EL.ω).width
        (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∃ D : DerOn LambdaField, Direction fpr mv (a * p) (lamVec x) D
        (fcirc (jtSeries * gammaPair ((EL.ω).compose (EL.R)))
          (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) (EL.ω).width a p
          (lamVec x)) := by
  intro x hρ
  obtain ⟨sL, tL, NL, hωL, hpL, hf2L, hphL, hAL, hRL, hspL, hRrowL, ha1L, haNL⟩ := EL.facts
  exact direction_of_strip_gridded_ext hωL hpL hf2L hRL hspL hRrowL hl (by rw [← hspL]; exact hlN)
    (width_lt_of_legal hωL hpL) hS1 ha1L hWL x hf hfe hc hcS hr hSf mc mv (by omega) hmc hmod hreg
    hLC hχdef hgrid hρ

/-- **The action of a free head on `R_0`, for source ends and incident child of either kind.** -/
theorem actionR0_of_free_action_strip_se {l mv mc : ℕ} {S : ℕ+} {c r : Lambda}
    {ν M : ℕ} (P : Profile (ν + 1))
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (hSf : S ∈ fpr.vars) (hmv : Prof.span P ≤ mv) (hmc : mc ≤ mv)
    (EL EY ER : StripEnd fpr p a)
    (hK : EY.C.n = (EL.ω).width)
    (hERω : ER.ω = (EL.ω).rotate) (hERR : ER.R = rotate (EL.R))
    (hR : (ER.ω).width = (EL.ω).width)
    (hw : a * p + ((EL.ω).width + 1) ≤ (Prof.span P) + 1)
    (haS : a * p ≤ (S : ℕ)) (haM : a ≤ M)
    (hloc : LocSeries fpr (a * p + (EL.ω).width)
        (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ∧
      LocSeries fpr (a * p + (EL.ω).width) EY.C.U ∧
      LocSeries fpr (a * p + (EL.ω).width) EL.C.U ∧
      LocSeries fpr (a * p + (EL.ω).width) ER.C.U)
    (hori : (LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
        (EL.ω) p (EL.A) ∧
      LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
        (EL.ω) p (rotate (ER.A)) ∧
      LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
        (EY.ω).rotate p (rotate (EY.A))) ∨
      (LowEnds (Finset.univ.image (Prof.properCol P.rotate))
        (Finset.univ.image (Prof.properRow P.rotate)) (EL.ω) p (EL.A) ∧
      LowEnds (Finset.univ.image (Prof.properCol P.rotate))
        (Finset.univ.image (Prof.properRow P.rotate)) (EL.ω) p (rotate (ER.A)) ∧
      LowEnds (Finset.univ.image (Prof.properCol P.rotate))
        (Finset.univ.image (Prof.properRow P.rotate)) (EY.ω) p (EY.A)))
    (hwinK : WindowsAgree p (EY.ω).rotate.E P.cells)
    (hnb : SmallSeries fpr (a * p + (EL.ω).width)
      (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries * EY.C.U -
        EL.C.U * ER.C.U))
    (hl : 1 ≤ l) (hlN : l ≤ span (EL.R)) (hS1 : l * p ≤ (S : ℕ))
    (hreg : StripGammaReg fpr (EL.ω) (EL.R) p l a mv)
    (hwc : a * p + ((EL.ω).width + 1) ≤ mc + 1) (hmodc : p ∣ mc - a * p - (EL.ω).width)
    {CC IC : Finset (Fin (mc + 1))} {LC : Matrix (Fin (mc + 1)) (Fin (mc + 1)) LambdaField}
    (hLC : IsPaddedInverse (mulMat mc jtSeries) LC CC IC)
    (hχdef : coeff mc (valueV mc LC jtSeries) =
      algebraMap Lambda LambdaField fpr / algebraMap Lambda LambdaField c)
    (hG : GriddedBelow p (mc - a * p + 1)
      (gOf mc jtSeries LC * (gammaPair ((EY.ω).compose (EY.R)))⁻¹))
    (hgrid : GriddedBelow p (mc - a * p + 1)
      (gammaPair ((EY.ω).compose (EY.R)) *
        (gammaPair ((EL.ω).compose (EL.R)))⁻¹))
    (hY : ∀ x : Fin ((EL.ω).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (EL.ω).width (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        Direction fpr mv (a * p) (lamVec x) D
          (fcirc (jtSeries * gammaPair ((EL.ω).compose (EL.R)))
            (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
              unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
            (EL.ω).width a p (lamVec x)) →
        EL.C.Dir D
          (fcirc (jtSeries * gammaPair ((EL.ω).compose (EL.R)))
            (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
              unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
            (EL.ω).width a p (lamVec x)) ∧
        EY.C.Dir D
          (fcirc (jtSeries * gammaPair ((EL.ω).compose (EL.R)))
            (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
              unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
            (EL.ω).width a p (lamVec x)) ∧
        ER.C.Dir D
          (fcirc (jtSeries * gammaPair ((EL.ω).compose (EL.R)))
            (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
              unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
            (EL.ω).width a p (lamVec x)))
    {cs : AttachCase} {s₀ t₀ : ℕ} {R₀ C₀ : Finset ℕ}
    (hbase : IsBase cs s₀ t₀ R₀ C₀)
    (hspanP : M * p + (EL.ω).width = Prof.span P) (hpos : 0 < M * p)
    (hcut1 : IsCut (Prof.properPaddedInverse P) ((EL.ω).width + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse P) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse P) (a * p))
    (cH : IsCut (Prof.properPaddedInverse P) (a * p + ((EL.ω).width + 1)))
    (hI : headLists (wordX P.cells) (wordY P.cells) p (EL.ω).width 0 =
      slotHead cs s₀ t₀ R₀ C₀ 0 1)
    (hT : headLists (wordX P.cells) (wordY P.cells) p (EL.ω).width M =
      slotHead cs s₀ t₀ R₀ C₀ 1 0)
    (L₀ : Matrix (Fin ((EL.ω).width + 1)) (Fin ((EL.ω).width + 1)) LambdaField)
    (h₀ : IsPaddedInverse (mulMat (EL.ω).width jtSeries) L₀
      (Finset.univ.filter fun c : Fin ((EL.ω).width + 1) =>
        (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
      (Finset.univ.filter fun r : Fin ((EL.ω).width + 1) =>
        (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)) :
    ∀ x, rhoRow (EL.ω).width (endGram P (EL.ω).width M p) ⬝ᵥ x = 0 →
      projOpOf (Operators.blk (Prof.properPaddedInverse P) (a * p) (a * p)
          ((EL.ω).width + 1))
        jtSeries (unitU (EL.ω).width (endBoardInit P (EL.ω).width) jtSeries) *ᵥ x =
      projOpOf L₀ jtSeries
        (unitU (EL.ω).width (endBoardInit P (EL.ω).width) jtSeries) *ᵥ x := by
  obtain ⟨sK, tK, NK, hωK, hpK, hf2K, hphK, hAK, hRK, hspK, hRrowK, ha1K, haNK⟩ := EY.facts
  obtain ⟨sL, tL, NL, hωL, hpL, hf2L, hphL, hAL, hRL, hspL, hRrowL, ha1L, haNL⟩ := EL.facts
  obtain ⟨sR, tR, NR, hωR, hpR, hf2R, hphR, hAR, hRR, hspR, hRrowR, ha1R, haNR⟩ := ER.facts
  have hwK : (EY.ω).width = (EL.ω).width := (EY.hn).symm.trans hK
  have hp0 : p ≠ 0 := by omega
  have hM1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h] at hpos; simp at hpos
    · exact h
  have hLH := Prof.isPaddedInverse_properPaddedInverse P
  have h0H := Prof.properPadded_zero_notMem P
  have lH := Prof.properPadded_last_notMem P
  have hLowK : LowEnds (Finset.univ.image (Prof.properCol P))
      (Finset.univ.image (Prof.properRow P)) (EY.ω).rotate p (rotate (EY.R)) :=
    lowEnds_of_windowsAgree (MarkedInner.isLegal_rotate hωK)
      ((MarkedInner.period_rotate _).trans hpK) hf2K P hM1
      (by rw [MarkedInner.width_rotate, hwK]; exact hspanP.symm) hwinK
      (SkewGluing.isConnectedSkew_rotate hRK)
  have hE : constantCoeff (gammaPair ((EL.ω).compose (EL.R))) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  have hKc : constantCoeff (gammaPair ((EY.ω).compose (EY.R))) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  have hgE : GriddedBelow p (mc - a * p + 1)
      (gammaPair ((EL.ω).compose (EL.R)) *
        (gammaPair ((EY.ω).compose (EY.R)))⁻¹) :=
    gammaPair_ratio_inv hp0 (BE := (EY.ω).compose (EY.R))
      (BK := (EL.ω).compose (EL.R)) hgrid
  have hww : (EL.ω).width < p := width_lt_of_legal hωL hpL
  have hWK : ∀ n ≤ (EL.ω).width,
      coeff n (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) =
        coeff n (jtSeries * gammaPair ((EY.ω).compose (EY.R))) := fun n hn => by
    have := W_low_eq_of_lowEnds hLH h0H lH (MarkedInner.isLegal_rotate hωK)
      ((MarkedInner.period_rotate _).trans hpK) hf2K (SkewGluing.isConnectedSkew_rotate hRK)
      (by rw [MarkedInner.width_rotate]; omega) hLowK n (by rw [MarkedInner.width_rotate, hwK]; exact hn)
    rwa [MarkedInner.rotate_compose hRK.2.1 (EY.ω),
      gammaPair_rotate (hωK.isConnectedSkew_compose hRK)] at this
  have hWL := hWL_of_gridded hww (constantCoeff_gammaPair _) (constantCoeff_gammaPair _)
    (hgrid.mono (by omega)) hWK
  have hD := hD_of_gridded_se hf hfe hc hcS hr hSf hmv hmc EL hl hlN hS1 hw hwc hmodc hreg hLH h0H lH hWL hLC hχdef
    (gridded_ratio_of_ratios hp0 hE hKc hG hgE)
  have hωK' : ((EY.ω).rotate).IsLegal := MarkedInner.isLegal_rotate hωK
  have hpK' : ((EY.ω).rotate).period = p := (MarkedInner.period_rotate _).trans hpK
  have hR'' : IsConnectedSkew (rotate (EY.R)) := SkewGluing.isConnectedSkew_rotate hRK
  have hspR'' : span (rotate (EY.R)) = NK := by rw [SkewGluing.span_rotate]; exact hspK
  have hwK' : (EY.ω).rotate.width = (EL.ω).width :=
    (MarkedInner.width_rotate _).trans hwK
  have hW := W_low_eq_of_lowEnds hLH h0H lH hωK' hpK' hf2K hR'' (by omega) hLowK
  have hBm : castMat hK EY.C.Bm =
      castMat hwK (neutralHead (EY.ω) (EY.R) p a) := by
    rw [← EY.hBm, castMat_castMat]
  have hnat : ∃ L₁ : Matrix (Fin ((EL.ω).width + 1)) (Fin ((EL.ω).width + 1))
        LambdaField,
      (IsPaddedInverse (mulMat (EL.ω).width jtSeries) L₁
        (Finset.univ.filter fun c : Fin ((EL.ω).width + 1) =>
          (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
        (Finset.univ.filter fun r : Fin ((EL.ω).width + 1) =>
          (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1) ∨
       IsPaddedInverse (mulMat (EL.ω).width jtSeries) L₁
        (Finset.univ.filter fun c : Fin ((EL.ω).width + 1) =>
          (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 1 1).2)
        (Finset.univ.filter fun r : Fin ((EL.ω).width + 1) =>
          (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 1 1).1)) ∧
      adj (gram (EL.ω).width
          (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
          unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries))
        (castMat hK EY.C.Bm) =
      projOpOf L₁ jtSeries (unitU (EL.ω).width (endBoardInit P (EL.ω).width) jtSeries) := by
    obtain ⟨L₁, hL₁, hEq⟩ := hnat_core (a := a) (N := NK) (K := M) (ωK := (EY.ω).rotate)
      (ωE := EY.ω) (R'' := rotate (EY.R)) (RE := EY.R) P hωK' hpK' hf2K hR''
      hspR'' (wordY_rotate_row hRK hspK hRrowK) ha1K haNK
      (MarkedInner.rotate_rotate _).symm SkewGluing.rotate_rotate.symm hwK' hwK hM1
      hspanP hwinK hcut1 (fun n hn => hW n (by rw [MarkedInner.width_rotate, hwK]; exact hn))
      hbase hI hT
    exact ⟨L₁, hL₁, by rw [hBm]; exact hEq⟩
  have hsum : castMat ((EY.hn).symm.trans hK) (neutralHeadTurn (EY.ω) (EY.A) p 0) +
      castMat ((EY.hn).symm.trans hK) (neutralHead (EY.ω) (EY.A) p 0) =
      neutralHead (EL.ω) (EL.A) p 0 + castMat hR (neutralHead (ER.ω) (ER.A) p 0) := by
    rcases hori with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hsum_unequal (P := P) (ωL := EL.ω) (ωK := (EY.ω).rotate)
        (ωE := EY.ω) (ωR := ER.ω) (DL := EL.A) (DR := rotate (ER.A))
        (AK := rotate (EY.A)) (AE := EY.A) (AR := ER.A) hωL hpL hf2L hωK' hpK' hAL
        (SkewGluing.isConnectedSkew_rotate hAR) (SkewGluing.isConnectedSkew_rotate hAK)
        (MarkedInner.rotate_rotate _).symm SkewGluing.rotate_rotate.symm hERω
        SkewGluing.rotate_rotate.symm hwK hR hwK' h1 h2 h3
    · exact hsum_swapped (P := P) (ωL := EL.ω) (ωK := (EY.ω).rotate)
        (ωE := EY.ω) (ωR := ER.ω) (DL := EL.A) (DR := rotate (ER.A))
        (AK := rotate (EY.A)) (AE := EY.A) (AR := ER.A) hωL hpL hf2L hωK' hpK' hAL
        (SkewGluing.isConnectedSkew_rotate hAR) (SkewGluing.isConnectedSkew_rotate hAK)
        (MarkedInner.rotate_rotate _).symm SkewGluing.rotate_rotate.symm hERω
        SkewGluing.rotate_rotate.symm hwK hR hwK' h1 h2
        (by rw [MarkedInner.rotate_rotate, SkewGluing.rotate_rotate]; exact h3)
  obtain ⟨L₁, hL₁, hA⟩ := hnat
  have hfin := free_action_final_strip_closed_se hf hfe hc hcS hr hmv EL EY ER hK hERω hERR hR hsum hw
    hLH h0H lH c1 cH haS hWL hLowK hloc hnb (fun x _ hx => hD x hx) hY
  rw [hA] at hfin
  exact actionR0_of_agreesOnR0 P hbase hspanP hpos hcut1 hcut2 c1 cH hw hI hT L₁ hL₁ hfin L₀ h₀

end SkewRestorationClock.Grid
