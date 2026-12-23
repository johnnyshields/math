/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTermAction.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionTermClosed

/-!
# `lem:free-action` at a free head of a chart source with ends of either kind

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t`): "the principal projection agrees on `R_0` with a native neutral
projection", where the left end, the right end and the incident child are each non-terminal or
terminal at the head.

`hD_of_gridded_tm` is `hD_of_gridded` for a left end of either kind.
`actionR0_of_free_action_strip_tm` is `actionR0_of_free_action_strip_child_er` with the two source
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

/-- **The strip direction through a degree `mv` above the span `m` of the mate.**  As
`direction_of_strip_gridded`, with the variation required through `mv ≥ m` (the span of a strip
longer than the mate board, as for a parent source end, whose strip needs `N > span A`); the board
condition `D χ = 0` is that through `m + 1`, the regularity `hreg` of the coefficients of `Γ_E` is
that through `mv - a p`.  The derivation on the letters above `m` is the variation
`D h_k = [z^k](𝓗 f°)`, regular at `f` by `hreg`. -/
theorem direction_of_strip_gridded_ext {ω : MarkedInner} {R : Diagram} {p N l a : ℕ} {f c r : Lambda}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p) (hR : IsConnectedSkew R)
    (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl : 1 ≤ l)
    (hlN : l ≤ N) (hwp : ω.width < p) {S : ℕ+} (hS1 : l * p ≤ (S : ℕ))
    (ha : 1 ≤ a) {W : LambdaField⟦X⟧}
    (hW : ∀ n, n ≤ ω.width → coeff n W = coeff n (jtSeries * gammaPair (ω.compose R)))
    (x : Fin (ω.width + 1) → Lambda)
    (hf : Prime f) (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (hSf : S ∈ f.vars) (m mv : ℕ) (hm : a * p + ω.width ≤ m) (hmv : m ≤ mv)
    (hmod : p ∣ m - a * p - ω.width) (hreg : StripGammaReg f ω R p l a mv)
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CH IH : Finset (Fin (m + 1))}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (hχdef : coeff m (valueV m LH jtSeries) =
      algebraMap Lambda LambdaField f / algebraMap Lambda LambdaField c)
    (hgrid : GriddedBelow p (m - a * p + 1)
      (gOf m jtSeries LH * (gammaPair (ω.compose R))⁻¹))
    (hρ : rhoRow ω.width W ⬝ᵥ lamVec x = 0) :
    ∃ D : DerOn LambdaField, Direction f mv (a * p) (lamVec x) D
      (fcirc (jtSeries * gammaPair (ω.compose R)) W ω.width a p (lamVec x)) :=
  direction_of_strip_reg hω hp hf2 hR hspR hRrow hl hlN hwp hS1 ha hW x hf hfe hc hcS hr hSf mv
    (by omega) hreg fun D hv => by
      rw [← hχdef]
      exact deriv_chi_of_gridded hLH (constantCoeff_gammaPair _) (lamVec x) D
        (isVariation_mono hv (by omega)) hm hwp hmod hgrid hρ

/-- **`hD_of_gridded` for a left end of either kind, through a degree `mv ≥ m`.** -/
theorem hD_of_gridded_tm {S : ℕ+} {c r : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (hSf : S ∈ fpr.vars) {m mv l : ℕ} (hmv : m ≤ mv) (EL : EndData p a ⊕ TermData fpr p a)
    (hl : 1 ≤ l)
    (hlN : l ≤ span (childR EL)) (hS1 : l * p ≤ (S : ℕ))
    (hw : a * p + ((childω EL).width + 1) ≤ m + 1)
    (hmod : p ∣ m - a * p - (childω EL).width)
    (hreg : StripGammaReg fpr (childω EL) (childR EL) p l a mv)
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (hLowL : LowEnds CH IH (childω EL) p (childR EL))
    (hχdef : coeff m (valueV m LH jtSeries) =
      algebraMap Lambda LambdaField fpr / algebraMap Lambda LambdaField c)
    (hgrid : GriddedBelow p (m - a * p + 1)
      (gOf m jtSeries LH * (gammaPair ((childω EL).compose (childR EL)))⁻¹)) :
    ∀ x : Fin ((childω EL).width + 1) → Lambda,
      rhoRow (childω EL).width
        (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∃ D : DerOn LambdaField, Direction fpr mv (a * p) (lamVec x) D
        (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
          (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) (childω EL).width a p
          (lamVec x)) := by
  intro x hρ
  obtain ⟨sL, tL, NL, hωL, hpL, hf2L, hphL, hAL, hRL, hspL, hRrowL, ha1L, haNL⟩ := childStrip EL
  have hwL := W_low_eq_of_lowEnds hLH h0H lH hωL hpL hf2L hRL (by omega) hLowL
  exact direction_of_strip_gridded_ext hωL hpL hf2L hRL hspL hRrowL hl (by rw [← hspL]; exact hlN)
    (width_lt_of_legal hωL hpL) hS1 ha1L hwL x hf hfe hc hcS hr hSf m mv (by omega) hmv hmod hreg
    hLH hχdef hgrid hρ

/-- **The action of a free head on `R_0`, for source ends and incident child of either kind.** -/
theorem actionR0_of_free_action_strip_tm {l mv : ℕ} {S : ℕ+} {c r : Lambda}
    {ν M : ℕ} (P : Profile (ν + 1))
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (hSf : S ∈ fpr.vars) (hmv : Prof.span P ≤ mv)
    (EL EY ER : EndData p a ⊕ TermData fpr p a)
    (hK : (childOf hf EY).n = (childω EL).width)
    (hERω : childω ER = (childω EL).rotate) (hERR : childR ER = rotate (childR EL))
    (hR : (childω ER).width = (childω EL).width)
    (hw : a * p + ((childω EL).width + 1) ≤ (Prof.span P) + 1)
    (haS : a * p ≤ (S : ℕ)) (haM : a ≤ M)
    (hloc : LocSeries fpr (a * p + (childω EL).width)
        (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ∧
      LocSeries fpr (a * p + (childω EL).width) (childOf hf EY).U ∧
      LocSeries fpr (a * p + (childω EL).width) (childOf hf EL).U ∧
      LocSeries fpr (a * p + (childω EL).width) (childOf hf ER).U)
    (hwinL : WindowsAgree p (childω EL).E P.cells)
    (hwinK : WindowsAgree p (childω EY).rotate.E P.cells)
    (hnb : SmallSeries fpr (a * p + (childω EL).width)
      (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries * (childOf hf EY).U -
        (childOf hf EL).U * (childOf hf ER).U))
    (hl : 1 ≤ l) (hlN : l ≤ span (childR EL)) (hS1 : l * p ≤ (S : ℕ))
    (hreg : StripGammaReg fpr (childω EL) (childR EL) p l a mv)
    (hχdef : coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      algebraMap Lambda LambdaField fpr / algebraMap Lambda LambdaField c)
    (hG : GriddedBelow p (Prof.span P - a * p + 1)
      (gOf (Prof.span P) jtSeries (Prof.properPaddedInverse P) *
        (gammaPair ((childω EY).compose (childR EY)))⁻¹))
    (hgrid : GriddedBelow p (Prof.span P - a * p + 1)
      (gammaPair ((childω EY).compose (childR EY)) *
        (gammaPair ((childω EL).compose (childR EL)))⁻¹))
    (hY : ∀ x : Fin ((childω EL).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (childω EL).width (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D mv jtSeries
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
            (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
              unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
            (childω EL).width a p (lamVec x)) →
        (childOf hf EL).Dir D
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
            (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
              unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
            (childω EL).width a p (lamVec x)) ∧
        (childOf hf EY).Dir D
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
            (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
              unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
            (childω EL).width a p (lamVec x)) ∧
        (childOf hf ER).Dir D
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
            (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
              unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
            (childω EL).width a p (lamVec x)))
    {cs : AttachCase} {s₀ t₀ : ℕ} {R₀ C₀ : Finset ℕ}
    (hbase : IsBase cs s₀ t₀ R₀ C₀)
    (hspanP : M * p + (childω EL).width = Prof.span P) (hpos : 0 < M * p)
    (hcut1 : IsCut (Prof.properPaddedInverse P) ((childω EL).width + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse P) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse P) (a * p))
    (cH : IsCut (Prof.properPaddedInverse P) (a * p + ((childω EL).width + 1)))
    (hI : headLists (wordX P.cells) (wordY P.cells) p (childω EL).width 0 =
      slotHead cs s₀ t₀ R₀ C₀ 0 1)
    (hT : headLists (wordX P.cells) (wordY P.cells) p (childω EL).width M =
      slotHead cs s₀ t₀ R₀ C₀ 1 0)
    (L₀ : Matrix (Fin ((childω EL).width + 1)) (Fin ((childω EL).width + 1)) LambdaField)
    (h₀ : IsPaddedInverse (mulMat (childω EL).width jtSeries) L₀
      (Finset.univ.filter fun c : Fin ((childω EL).width + 1) =>
        (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
      (Finset.univ.filter fun r : Fin ((childω EL).width + 1) =>
        (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)) :
    ∀ x, rhoRow (childω EL).width (endGram P (childω EL).width M p) ⬝ᵥ x = 0 →
      projOpOf (Operators.blk (Prof.properPaddedInverse P) (a * p) (a * p)
          ((childω EL).width + 1))
        jtSeries (unitU (childω EL).width (endBoardInit P (childω EL).width) jtSeries) *ᵥ x =
      projOpOf L₀ jtSeries
        (unitU (childω EL).width (endBoardInit P (childω EL).width) jtSeries) *ᵥ x := by
  obtain ⟨sK, tK, NK, hωK, hpK, hf2K, hphK, hAK, hRK, hspK, hRrowK, ha1K, haNK⟩ := childStrip EY
  obtain ⟨sL, tL, NL, hωL, hpL, hf2L, hphL, hAL, hRL, hspL, hRrowL, ha1L, haNL⟩ := childStrip EL
  obtain ⟨sR, tR, NR, hωR, hpR, hf2R, hphR, hAR, hRR, hspR, hRrowR, ha1R, haNR⟩ := childStrip ER
  have hwK : (childω EY).width = (childω EL).width := (childOf_n hf EY).symm.trans hK
  have hp0 : p ≠ 0 := by omega
  have hM1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h] at hpos; simp at hpos
    · exact h
  have hLH := Prof.isPaddedInverse_properPaddedInverse P
  have h0H := Prof.properPadded_zero_notMem P
  have lH := Prof.properPadded_last_notMem P
  have hmod : p ∣ Prof.span P - a * p - (childω EL).width := by
    refine ⟨M - a, ?_⟩
    have : Prof.span P - a * p - (childω EL).width = (M - a) * p := by
      rw [Nat.sub_mul]; omega
    rw [this, Nat.mul_comm]
  have hLowL := lowEnds_of_windowsAgree hωL hpL hf2L P hM1 hspanP.symm hwinL hRL
  have hLowK : LowEnds (Finset.univ.image (Prof.properCol P))
      (Finset.univ.image (Prof.properRow P)) (childω EY).rotate p (rotate (childR EY)) :=
    lowEnds_of_windowsAgree (MarkedInner.isLegal_rotate hωK)
      ((MarkedInner.period_rotate _).trans hpK) hf2K P hM1
      (by rw [MarkedInner.width_rotate, hwK]; exact hspanP.symm) hwinK
      (SkewGluing.isConnectedSkew_rotate hRK)
  have hE : constantCoeff (gammaPair ((childω EL).compose (childR EL))) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  have hKc : constantCoeff (gammaPair ((childω EY).compose (childR EY))) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  have hgE : GriddedBelow p (Prof.span P - a * p + 1)
      (gammaPair ((childω EL).compose (childR EL)) *
        (gammaPair ((childω EY).compose (childR EY)))⁻¹) :=
    gammaPair_ratio_inv hp0 (BE := (childω EY).compose (childR EY))
      (BK := (childω EL).compose (childR EL)) hgrid
  have hD := hD_of_gridded_tm hf hfe hc hcS hr hSf hmv EL hl hlN hS1 hw hmod hreg hLH h0H lH hLowL hχdef
    (gridded_ratio_of_ratios hp0 hE hKc hG hgE)
  have hωK' : ((childω EY).rotate).IsLegal := MarkedInner.isLegal_rotate hωK
  have hpK' : ((childω EY).rotate).period = p := (MarkedInner.period_rotate _).trans hpK
  have hR'' : IsConnectedSkew (rotate (childR EY)) := SkewGluing.isConnectedSkew_rotate hRK
  have hspR'' : span (rotate (childR EY)) = NK := by rw [SkewGluing.span_rotate]; exact hspK
  have hwK' : (childω EY).rotate.width = (childω EL).width :=
    (MarkedInner.width_rotate _).trans hwK
  have hW := W_low_eq_of_lowEnds hLH h0H lH hωK' hpK' hf2K hR'' (by omega) hLowK
  have hBm : castMat hK (childOf hf EY).Bm =
      castMat hwK (neutralHead (childω EY) (childR EY) p a) := by
    rw [← childOf_Bm hf EY, castMat_castMat]
  have hnat : ∃ L₁ : Matrix (Fin ((childω EL).width + 1)) (Fin ((childω EL).width + 1))
        LambdaField,
      (IsPaddedInverse (mulMat (childω EL).width jtSeries) L₁
        (Finset.univ.filter fun c : Fin ((childω EL).width + 1) =>
          (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
        (Finset.univ.filter fun r : Fin ((childω EL).width + 1) =>
          (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1) ∨
       IsPaddedInverse (mulMat (childω EL).width jtSeries) L₁
        (Finset.univ.filter fun c : Fin ((childω EL).width + 1) =>
          (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 1 1).2)
        (Finset.univ.filter fun r : Fin ((childω EL).width + 1) =>
          (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 1 1).1)) ∧
      adj (gram (childω EL).width
          (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
          unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries))
        (castMat hK (childOf hf EY).Bm) =
      projOpOf L₁ jtSeries (unitU (childω EL).width (endBoardInit P (childω EL).width) jtSeries) := by
    obtain ⟨L₁, hL₁, hEq⟩ := hnat_core (a := a) (N := NK) (K := M) (ωK := (childω EY).rotate)
      (ωE := childω EY) (R'' := rotate (childR EY)) (RE := childR EY) P hωK' hpK' hf2K hR''
      hspR'' (wordY_rotate_row hRK hspK hRrowK) ha1K haNK
      (MarkedInner.rotate_rotate _).symm SkewGluing.rotate_rotate.symm hwK' hwK hM1
      hspanP hwinK hcut1 (fun n hn => hW n (by rw [MarkedInner.width_rotate, hwK]; exact hn))
      hbase hI hT
    exact ⟨L₁, hL₁, by rw [hBm]; exact hEq⟩
  have hsum := hsum_unequal (P := P) (ωL := childω EL) (ωK := (childω EY).rotate)
    (ωE := childω EY) (ωR := childω ER) (DL := childA EL) (DR := rotate (childA ER))
    (AK := rotate (childA EY)) (AE := childA EY) (AR := childA ER) hωL hpL hf2L hωK' hpK' hAL
    (SkewGluing.isConnectedSkew_rotate hAR) (SkewGluing.isConnectedSkew_rotate hAK)
    (MarkedInner.rotate_rotate _).symm SkewGluing.rotate_rotate.symm hERω
    SkewGluing.rotate_rotate.symm hwK hR hwK'
    (lowEnds_of_windowsAgree hωL hpL hf2L P hM1 hspanP.symm hwinL hAL)
    (lowEnds_of_windowsAgree hωL hpL hf2L P hM1 hspanP.symm hwinL
      (SkewGluing.isConnectedSkew_rotate hAR))
    (lowEnds_of_windowsAgree hωK' hpK' hf2K P hM1
      (by rw [MarkedInner.width_rotate, hwK]; exact hspanP.symm) hwinK
      (SkewGluing.isConnectedSkew_rotate hAK))
  obtain ⟨L₁, hL₁, hA⟩ := hnat
  have hfin := free_action_final_strip_closed_tm hf hfe hc hcS hr hmv EL EY ER hK hERω hERR hR hsum hw
    hLH h0H lH c1 cH haS hLowL hLowK hloc hnb (fun x _ hx => hD x hx) hY
  rw [hA] at hfin
  exact actionR0_of_agreesOnR0 P hbase hspanP hpos hcut1 hcut2 c1 cH hw hI hT L₁ hL₁ hfin L₀ h₀

end SkewRestorationClock.Grid
