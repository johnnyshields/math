/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionChartLf.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionChart
import SkewRestorationClock.Grid.FreeActionClosedLf

/-!
# `lem:free-action` at a free head of a chart source: the action on `R_0`, letter-freeness proved

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = 1` or `a = t`): "its principal projection agrees on `R_0` with a native
neutral projection".

`actionR0_of_free_action_strip_lf` is `actionR0_of_free_action_strip` with the strip theorem
`free_action_final_strip_closed_lf`: the letter-freeness of the four head vectors is proved (not an
input), `hD` and `hY` are asked only for the vectors with entries free of `h_S`, and the two
further inputs are `a p ≤ S` (`haS`) and the cut of the board at `a p` (`c1`, already an input of
the translation).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

/-- **The action of a free head on `R_0` from `lem:free-action` (strip form), letter-freeness
proved.**  `hnat`: the adjoint of the neutral head of the opposite child is `P_{L_1}` (initial
gauge) for a padded inverse `L_1` of one of the two neutral lists of the slot. -/
theorem actionR0_of_free_action_strip_lf {p a : ℕ} {fpr : Lambda} {S : ℕ+} {c r : Lambda}
    {ν M : ℕ} (P : Profile (ν + 1))
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (EL : EndData p a) (EY : EndData p a ⊕ TermData fpr p a)
    (hK : (childOf hf EY).n = EL.ω.width)
    {Lc' : Matrix (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1))
      (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1)) LambdaField}
    (hLc' : IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate EL.A)).2) EL.c') Lc'
      (Finset.univ.image (Prof.properCol (cellProfile (rotate EL.A)).2))
      (Finset.univ.image (Prof.properRow (cellProfile (rotate EL.A)).2)))
    (hm : Prof.span (cellProfile (EL.ω.compose EL.A)).2 =
      Prof.span (cellProfile ((childω EY).compose (childA EY))).2)
    (hS : (cellProfile ((childω EY).compose (childA EY))).2.schur =
      (cellProfile (EL.ω.compose EL.A)).2.schur)
    (hw : a * p + (EL.ω.width + 1) ≤ (Prof.span P) + 1)
    (haS : a * p ≤ (S : ℕ))
    (hLowL : LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
      EL.ω p EL.R)
    (hLowK : LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
      (childω EY).rotate p (rotate (childR EY)))
    (hspan : Prof.span (cellProfile (EL.ω.compose EL.R)).2 ≤ (Prof.span P))
    (hloc : LocSeries fpr (a * p + EL.ω.width)
        (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ∧
      LocSeries fpr (a * p + EL.ω.width) (childOf hf EY).U ∧
      LocSeries fpr (a * p + EL.ω.width) EL.signal ∧
      LocSeries fpr (a * p + EL.ω.width) (EL.turn hLc').signal)
    (hnb : SmallSeries fpr (a * p + EL.ω.width)
      (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries * (childOf hf EY).U -
        EL.signal * (EL.turn hLc').signal))
    (hD : ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∃ D : DerOn LambdaField, Direction fpr (Prof.span P) (a * p) (lamVec x) D
        (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
          (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
            unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
          EL.ω.width a p (lamVec x)))
    (hY : ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D (Prof.span P) jtSeries
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
              unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
            EL.ω.width a p (lamVec x)) →
        (childOf hf EY).Dir D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
              unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
            EL.ω.width a p (lamVec x)))
    {cs : AttachCase} {s₀ t₀ : ℕ} {R₀ C₀ : Finset ℕ}
    (hbase : IsBase cs s₀ t₀ R₀ C₀)
    (hspanP : M * p + EL.ω.width = Prof.span P) (hpos : 0 < M * p)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (EL.ω.width + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse P) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse P) (a * p))
    (cH : IsCut (Prof.properPaddedInverse P) (a * p + (EL.ω.width + 1)))
    (hI : headLists (wordX P.cells) (wordY P.cells) p EL.ω.width 0 =
      slotHead cs s₀ t₀ R₀ C₀ 0 1)
    (hT : headLists (wordX P.cells) (wordY P.cells) p EL.ω.width M =
      slotHead cs s₀ t₀ R₀ C₀ 1 0)
    (hnat : ∃ L₁ : Matrix (Fin (EL.ω.width + 1)) (Fin (EL.ω.width + 1)) LambdaField,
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
      adj (gram EL.ω.width (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
          unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries))
        (castMat hK (childOf hf EY).Bm) =
      projOpOf L₁ jtSeries (unitU EL.ω.width (endBoardInit P EL.ω.width) jtSeries))
    (L₀ : Matrix (Fin (EL.ω.width + 1)) (Fin (EL.ω.width + 1)) LambdaField)
    (h₀ : IsPaddedInverse (mulMat EL.ω.width jtSeries) L₀
      (Finset.univ.filter fun c : Fin (EL.ω.width + 1) =>
        (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
      (Finset.univ.filter fun r : Fin (EL.ω.width + 1) =>
        (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)) :
    ∀ x, rhoRow EL.ω.width (endGram P EL.ω.width M p) ⬝ᵥ x = 0 →
      projOpOf (Operators.blk (Prof.properPaddedInverse P) (a * p) (a * p) (EL.ω.width + 1))
        jtSeries (unitU EL.ω.width (endBoardInit P EL.ω.width) jtSeries) *ᵥ x =
      projOpOf L₀ jtSeries (unitU EL.ω.width (endBoardInit P EL.ω.width) jtSeries) *ᵥ x := by
  obtain ⟨L₁, hL₁, hA⟩ := hnat
  have hfin := free_action_final_strip_closed_lf hf hfe hc hcS hr EL EY hK hLc' hm hS hw
    (Prof.isPaddedInverse_properPaddedInverse P) (Prof.properPadded_zero_notMem P)
    (Prof.properPadded_last_notMem P) c1 cH haS hLowL hLowK hspan hloc hnb hD hY
  rw [hA] at hfin
  exact actionR0_of_agreesOnR0 P hbase hspanP hpos hcut1 hcut2 c1 cH hw hI hT L₁ hL₁ hfin L₀ h₀

end SkewRestorationClock.Grid
