/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTermChart3.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionTermAction3
import SkewRestorationClock.Grid.FreeActionTermChart
import SkewRestorationClock.Grid.FreeActionLocChart

/-!
# `lem:free-action` at a free head of a chart source: the chart theorem with the strip data on the prime's board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`).

`actionR0_of_chart_free_head_tm3` is `actionR0_of_chart_free_head_tm` over
`actionR0_of_free_action_strip_tm3` (parent and terminal ends, either orientation `hori`, `hWL`
from the low-degree gridded ratio): the normal-border input is the congruence `hsm` of
`normalBorder_chart_source`, `hloc` is supplied by `normalBorder_loc_chart_source`, and the strip data
`hχdef`, `hG`, `hgrid` of the mate board are replaced by the data of a profile `Q` of Schur function
`fpr` and span `S` (`hgridQ`).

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

/-- **The action of a free head on `R_0` of a chart source and any Schur mate.** -/
theorem actionR0_of_chart_free_head_tm3 {l mv : ℕ} {S : ℕ+} {c r : Lambda}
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
    {ωK : MarkedInner} {AK DR : Diagram} (hEω : childω EY = ωK.rotate)
    (hEA : childA EY = rotate AK) (hERA : childA ER = rotate DR)
    (hwinK : WindowsAgree p ωK.E P.cells)
    (hsm : SmallSeries fpr (a * p + (childω EL).width)
      (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
          diagU (ωK.rotate.compose (rotate AK)) -
        diagU ((childω EL).compose (childA EL)) *
          diagU ((childω EL).rotate.compose (rotate DR))))
    (hl : 1 ≤ l) (hlN : l ≤ span (childR EL)) (hS1 : l * p ≤ (S : ℕ))
    (hreg : StripGammaReg fpr (childω EL) (childR EL) p l a mv)
    (hSmv : (S : ℕ) ≤ mv)
    (hmodS : p ∣ (S : ℕ) - a * p - (childω EL).width)
    (haw : a * p + (childω EL).width ≤ (S : ℕ))
    {q : ℕ} (Q : Profile q) (hQ : Q.schur = fpr) (hQS : (S : ℕ) = SkewGluing.span Q.cells)
    (hgridQ : GriddedBelow p ((S : ℕ) - a * p + 1)
      (gOf (Prof.span Q) jtSeries (Prof.properPaddedInverse Q) *
        (gammaPair ((childω EL).compose (childR EL)))⁻¹))
    (hgrid : GriddedBelow p ((childω EL).width + 1)
      (gammaPair ((childω EY).compose (childR EY)) *
        (gammaPair ((childω EL).compose (childR EL)))⁻¹))
    (hY : ∀ x : Fin ((childω EL).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (childω EL).width (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField, LocDer fpr D →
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
  have hnb := hnb_of_ends_tm hf EL ER EY rfl rfl hERω hERA hEω hEA hsm
  have hrr : (childω EY).rotate = ωK := by rw [hEω, MarkedInner.rotate_rotate]
  have hwinK' : WindowsAgree p (childω EY).rotate.E P.cells := by
    rw [hrr]; exact hwinK
  exact actionR0_of_free_action_strip_tm3 P hf hfe hc hcS hr hSf hmv EL EY ER hK hERω hERR hR hw
    haS haM hloc hori hwinK' hnb hl hlN hS1 hreg hSmv hmodS haw Q hQ hQS hgridQ hgrid hY hbase
    hspanP hpos hcut1 hcut2 c1 cH hI hT L₀ h₀

end SkewRestorationClock.Grid
