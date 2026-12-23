/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionStripEndChart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionStripEndAction

/-!
# `lem:free-action` at a free head of a chart source over `StripEnd`s

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t`).

`actionR0_of_chart_free_head_se` is `actionR0_of_chart_free_head_tm` with the left end, the right end
and the incident child any `StripEnd`: in particular a terminal head of an outer of span `a = 1`
(`StripEnd.ofCell`, over the congruence of the head blocks `hcong`), for which no `TermData` exists.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

/-- **The normal-border congruence for `StripEnd`s.** -/
theorem hnb_of_ends_se {p a : ℕ} {fpr : Lambda} {m' : ℕ} {U : LambdaField⟦X⟧}
    {ω ωK : MarkedInner} {DL DR AK : Diagram} (EL ER E : StripEnd fpr p a)
    (h1 : EL.ω = ω) (h2 : EL.A = DL) (h3 : ER.ω = ω.rotate)
    (h4 : ER.A = rotate DR) (h5 : E.ω = ωK.rotate) (h6 : E.A = rotate AK)
    (h : SmallSeries fpr m'
      (U * diagU (ωK.rotate.compose (rotate AK)) -
        diagU (ω.compose DL) * diagU (ω.rotate.compose (rotate DR)))) :
    SmallSeries fpr m' (U * E.C.U - EL.C.U * ER.C.U) := by
  rw [E.hU, EL.hU, ER.hU, h1, h2, h3, h4, h5, h6]
  exact h

/-- **`hloc` of the chart theorem from the four signals in the form `diagU (ω ∘ A)`.** -/
theorem hloc_of_signals_se {p a : ℕ} {fpr : Lambda} (EL E ER : StripEnd fpr p a) {d : ℕ}
    {U : LambdaField⟦X⟧} (hU : LocSeries fpr d U)
    (hE : LocSeries fpr d (diagU (E.ω.compose E.A)))
    (hL : LocSeries fpr d (diagU (EL.ω.compose EL.A)))
    (hR : LocSeries fpr d (diagU (ER.ω.compose ER.A))) :
    LocSeries fpr d U ∧ LocSeries fpr d E.C.U ∧ LocSeries fpr d EL.C.U ∧
      LocSeries fpr d ER.C.U := by
  rw [E.hU, EL.hU, ER.hU]
  exact ⟨hU, hE, hL, hR⟩

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

/-- **The action of a free head on `R_0`, of a chart source and any Schur mate, with source ends
and incident child of either kind.**  The normal-border input is the congruence `hsm` that
`normalBorder_chart_source` produces; `hloc` is the regularity of the board of the mate and of the
three signals through degree `a p + w`. -/
theorem actionR0_of_chart_free_head_se {p a l mv mc : ℕ} {fpr : Lambda} {S : ℕ+} {c r : Lambda}
    {ν M : ℕ} (P : Profile (ν + 1))
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (hSf : S ∈ fpr.vars) (hmv : Prof.span P ≤ mv) (hmc : mc ≤ mv) (EL E ER : StripEnd fpr p a)
    (hK : E.C.n = (EL.ω).width)
    (hERω : ER.ω = (EL.ω).rotate) (hERR : ER.R = rotate (EL.R))
    (hR : (ER.ω).width = (EL.ω).width)
    {ωK : MarkedInner} {AK DR : Diagram} (hEω : E.ω = ωK.rotate)
    (hEA : E.A = rotate AK) (hERA : ER.A = rotate DR)
    (hw : a * p + ((EL.ω).width + 1) ≤ (Prof.span P) + 1)
    (haS : a * p ≤ (S : ℕ)) (haM : a ≤ M)
    (hloc : LocSeries fpr (a * p + (EL.ω).width)
        (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ∧
      LocSeries fpr (a * p + (EL.ω).width) E.C.U ∧
      LocSeries fpr (a * p + (EL.ω).width) EL.C.U ∧
      LocSeries fpr (a * p + (EL.ω).width) ER.C.U)
    (hori : (LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
        (EL.ω) p (EL.A) ∧
      LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
        (EL.ω) p (rotate (ER.A)) ∧
      LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
        (E.ω).rotate p (rotate (E.A))) ∨
      (LowEnds (Finset.univ.image (Prof.properCol P.rotate))
        (Finset.univ.image (Prof.properRow P.rotate)) (EL.ω) p (EL.A) ∧
      LowEnds (Finset.univ.image (Prof.properCol P.rotate))
        (Finset.univ.image (Prof.properRow P.rotate)) (EL.ω) p (rotate (ER.A)) ∧
      LowEnds (Finset.univ.image (Prof.properCol P.rotate))
        (Finset.univ.image (Prof.properRow P.rotate)) (E.ω) p (E.A)))
    (hwinK : WindowsAgree p ωK.E P.cells)
    (hsm : SmallSeries fpr (a * p + (EL.ω).width)
      (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
          diagU (ωK.rotate.compose (rotate AK)) -
        diagU ((EL.ω).compose (EL.A)) *
          diagU ((EL.ω).rotate.compose (rotate DR))))
    (hl : 1 ≤ l) (hlN : l ≤ span (EL.R)) (hS1 : l * p ≤ (S : ℕ))
    (hreg : StripGammaReg fpr (EL.ω) (EL.R) p l a mv)
    (hwc : a * p + ((EL.ω).width + 1) ≤ mc + 1) (hmodc : p ∣ mc - a * p - (EL.ω).width)
    {CC IC : Finset (Fin (mc + 1))} {LC : Matrix (Fin (mc + 1)) (Fin (mc + 1)) LambdaField}
    (hLC : IsPaddedInverse (mulMat mc jtSeries) LC CC IC)
    (hχdef : coeff mc (valueV mc LC jtSeries) =
      algebraMap Lambda LambdaField fpr / algebraMap Lambda LambdaField c)
    (hG : GriddedBelow p (mc - a * p + 1)
      (gOf mc jtSeries LC * (gammaPair ((E.ω).compose (E.R)))⁻¹))
    (hgrid : GriddedBelow p (mc - a * p + 1)
      (gammaPair ((E.ω).compose (E.R)) *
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
        E.C.Dir D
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
  have hnb := hnb_of_ends_se EL ER E rfl rfl hERω hERA hEω hEA hsm
  have hrr : (E.ω).rotate = ωK := by rw [hEω, MarkedInner.rotate_rotate]
  have hwinK' : WindowsAgree p (E.ω).rotate.E P.cells := by
    rw [hrr]; exact hwinK
  exact actionR0_of_free_action_strip_se P hf hfe hc hcS hr hSf hmv hmc EL E ER hK hERω hERR hR hw haS haM
    hloc hori hwinK' hnb hl hlN hS1 hreg hwc hmodc hLC hχdef hG hgrid hY hbase hspanP hpos hcut1 hcut2 c1 cH
    hI hT L₀ h₀

end SkewRestorationClock.Grid
