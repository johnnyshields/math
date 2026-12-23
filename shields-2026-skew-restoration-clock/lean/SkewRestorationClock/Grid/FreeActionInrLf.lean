/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.FreeActionChildLf

/-!
# `lem:free-action` at a free head of a chart source, terminal child

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t`: "an incident child has strip derivative by `eq:strip`, even at its
terminal by the vanishing correction and fixed monic").

`actionR0_of_free_action_strip_inr` is `actionR0_of_free_action_strip_child` for a terminal child
`T : TermDataStrip` (`hEY`), with `hY` from `Strip.hY_inr`: the inputs added are the span bound
`hmT`, the regularity `hregT` of the terminal factor along the variation of `f°`, and the gridded
ratio on the larger range.  `hlocY`, the regularity of the child's signal through degree
`a p + w` (the whole child, since `a = span` of its outer), stays an input.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

/-- **The action of a terminal free head on `R_0`, with the strip producers.** -/
theorem actionR0_of_free_action_strip_inr {p a l : ℕ} {fpr : Lambda} {S : ℕ+} {c r : Lambda}
    {ν M : ℕ} (P : Profile (ν + 1))
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (hSf : S ∈ fpr.vars) (EL : EndData p a)
    (EY : EndData p a ⊕ TermData fpr p a) (hK : (childOf hf EY).n = EL.ω.width)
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
    (haS : a * p ≤ (S : ℕ)) (hlt : a * p + EL.ω.width < (S : ℕ)) (haM : a ≤ M)
    (hbL : heightB EL.A a = 1) (hbR : heightB (rotate EL.A) a = 1)
    (hlocY : LocSeries fpr (a * p + EL.ω.width) (childOf hf EY).U)
    (hwinL : WindowsAgree p EL.ω.E P.cells)
    (hwinK : WindowsAgree p (childω EY).rotate.E P.cells)
    (hspan : Prof.span (cellProfile (EL.ω.compose EL.R)).2 ≤ (Prof.span P))
    (hnb : SmallSeries fpr (a * p + EL.ω.width)
      (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries * (childOf hf EY).U -
        EL.signal * (EL.turn hLc').signal))
    (hl : 1 ≤ l) (hlN : l ≤ EL.N) (hS1 : l * p ≤ (S : ℕ))
    (hreg : StripGammaReg fpr EL.ω EL.R p l a (Prof.span P))
    (hχdef : coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      algebraMap Lambda LambdaField fpr / algebraMap Lambda LambdaField c)
    (hG : GriddedBelow p (Prof.span P - a * p + 1)
      (gOf (Prof.span P) jtSeries (Prof.properPaddedInverse P) *
        (gammaPair ((childω EY).compose (childR EY)))⁻¹))
    (T : TermDataStrip fpr p a) (hEY : EY = Sum.inr T.toTermData)
    (hmT : T.N * p + T.ω.width ≤ Prof.span P)
    (hgridT : GriddedBelow p (max (Prof.span P - a * p + 1) (T.N * p + T.ω.width + 1))
      (gammaPair (T.ω.compose T.R) * (gammaPair (EL.ω.compose EL.R))⁻¹))
    (hregT : ∀ x : Fin (EL.ω.width + 1) → LambdaField,
      rhoRow EL.ω.width (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) ⬝ᵥ x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D (Prof.span P) jtSeries
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
              unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
            EL.ω.width a p x) →
        ∀ n, Reg fpr (coeff n (terminalFactor T.ω p T.M T.A T.R T.l T.c D)))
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
  subst hEY
  have hwK : T.ω.width = EL.ω.width :=
    (childOf_n hf (Sum.inr T.toTermData : EndData p a ⊕ TermData fpr p a)).symm.trans hK
  exact actionR0_of_free_action_strip_child P hf hfe hc hcS hr hSf EL _ hK hLc' hm hS hw haS hlt
    haM hbL hbR hlocY hwinL hwinK hspan hnb hl hlN hS1 hreg hχdef hG
    (hgridT.mono (le_max_left _ _))
    (fun x _ hx D hv => hY_inr hf T EL hwK hmT (hgridT.mono (le_max_right _ _)) hregT (lamVec x)
      hx D hv)
    hbase hspanP hpos hcut1 hcut2 c1 cH hI hT L₀ h₀

end SkewRestorationClock.Grid
