/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTermAction2.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionTermClosed2
import SkewRestorationClock.Grid.FreeActionTermAction
import SkewRestorationClock.Grid.FreeActionSumsSwap
import SkewRestorationClock.Grid.FreeActionGammaLow
import SkewRestorationClock.Grid.FreeActionChildEr2

/-!
# `lem:free-action` at a free head of a chart source: ends of either kind, any orientation

`actionR0_of_free_action_strip_tm2` is `actionR0_of_free_action_strip_tm` (source ends and child of
either kind, directions through `mv ≥ span P`) with the two generalizations of
`actionR0_of_free_action_strip_child_er2` (the Gram agreement `hWL` derived from `hgrid`, the common
initial sums in either orientation, `hori`).  The chart theorem therefore covers parent source ends
and terminal ends and every orientation of the mate.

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

/-- **The action of a free head on `R_0`, for source ends and incident child of either kind.** -/
theorem actionR0_of_free_action_strip_tm2 {l mv : ℕ} {S : ℕ+} {c r : Lambda}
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
    (hori : (LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
        (childω EL) p (childA EL) ∧
      LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
        (childω EL) p (rotate (childA ER)) ∧
      LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
        (childω EY).rotate p (rotate (childA EY))) ∨
      (LowEnds (Finset.univ.image (Prof.properCol P.rotate))
        (Finset.univ.image (Prof.properRow P.rotate)) (childω EL) p (childA EL) ∧
      LowEnds (Finset.univ.image (Prof.properCol P.rotate))
        (Finset.univ.image (Prof.properRow P.rotate)) (childω EL) p (rotate (childA ER)) ∧
      LowEnds (Finset.univ.image (Prof.properCol P.rotate))
        (Finset.univ.image (Prof.properRow P.rotate)) (childω EY) p (childA EY)))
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
  have hωK' : ((childω EY).rotate).IsLegal := MarkedInner.isLegal_rotate hωK
  have hpK' : ((childω EY).rotate).period = p := (MarkedInner.period_rotate _).trans hpK
  have hR'' : IsConnectedSkew (rotate (childR EY)) := SkewGluing.isConnectedSkew_rotate hRK
  have hspR'' : span (rotate (childR EY)) = NK := by rw [SkewGluing.span_rotate]; exact hspK
  have hwK' : (childω EY).rotate.width = (childω EL).width :=
    (MarkedInner.width_rotate _).trans hwK
  have hW := W_low_eq_of_lowEnds hLH h0H lH hωK' hpK' hf2K hR'' (by omega) hLowK
  have hWK : ∀ n ≤ (childω EL).width,
      coeff n (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) =
        coeff n (jtSeries * gammaPair ((childω EY).compose (childR EY))) := fun n hn => by
    have := hW n (by rw [MarkedInner.width_rotate, hwK]; exact hn)
    rwa [MarkedInner.rotate_compose hRK.2.1 (childω EY),
      gammaPair_rotate (hωK.isConnectedSkew_compose hRK)] at this
  have hww : (childω EL).width < p := width_lt_of_legal hωL hpL
  have hWL := hWL_of_gridded hww (constantCoeff_gammaPair _) (constantCoeff_gammaPair _)
    (hgrid.mono (by omega)) hWK
  have hD := fun (x : Fin ((childω EL).width + 1) → Lambda)
      (hρ : rhoRow (childω EL).width (jtSeries *
        unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) ⬝ᵥ lamVec x = 0) =>
    direction_of_strip_gridded_ext hωL hpL hf2L hRL hspL hRrowL hl (by rw [← hspL]; exact hlN)
      hww hS1 ha1L hWL x hf hfe hc hcS hr hSf (Prof.span P) mv (by omega) hmv hmod hreg hLH
      hχdef (gridded_ratio_of_ratios hp0 hE hKc hG hgE) hρ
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
  have hsum : castMat ((childOf_n hf EY).symm.trans hK)
        (neutralHeadTurn (childω EY) (childA EY) p 0) +
      castMat ((childOf_n hf EY).symm.trans hK) (neutralHead (childω EY) (childA EY) p 0) =
      neutralHead (childω EL) (childA EL) p 0 +
        castMat hR (neutralHead (childω ER) (childA ER) p 0) := by
    rcases hori with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hsum_unequal (P := P) (ωL := childω EL) (ωK := (childω EY).rotate)
        (ωE := childω EY) (ωR := childω ER) (DL := childA EL) (DR := rotate (childA ER))
        (AK := rotate (childA EY)) (AE := childA EY) (AR := childA ER) hωL hpL hf2L hωK' hpK' hAL
        (SkewGluing.isConnectedSkew_rotate hAR) (SkewGluing.isConnectedSkew_rotate hAK)
        (MarkedInner.rotate_rotate _).symm SkewGluing.rotate_rotate.symm hERω
        SkewGluing.rotate_rotate.symm hwK hR hwK' h1 h2 h3
    · exact hsum_swapped (P := P) (ωL := childω EL) (ωK := (childω EY).rotate)
        (ωE := childω EY) (ωR := childω ER) (DL := childA EL) (DR := rotate (childA ER))
        (AK := rotate (childA EY)) (AE := childA EY) (AR := childA ER) hωL hpL hf2L hωK' hpK' hAL
        (SkewGluing.isConnectedSkew_rotate hAR) (SkewGluing.isConnectedSkew_rotate hAK)
        (MarkedInner.rotate_rotate _).symm SkewGluing.rotate_rotate.symm hERω
        SkewGluing.rotate_rotate.symm hwK hR hwK' h1 h2
        (by rw [MarkedInner.rotate_rotate, SkewGluing.rotate_rotate]; exact h3)
  obtain ⟨L₁, hL₁, hA⟩ := hnat
  have hfin := free_action_final_strip_closed_tm2 hf hfe hc hcS hr hmv EL EY ER hK hERω hERR hR hsum hw
    hLH h0H lH c1 cH haS hWL hLowK hloc hnb (fun x _ hx => hD x hx) hY
  rw [hA] at hfin
  exact actionR0_of_agreesOnR0 P hbase hspanP hpos hcut1 hcut2 c1 cH hw hI hT L₁ hL₁ hfin L₀ h₀

end SkewRestorationClock.Grid
