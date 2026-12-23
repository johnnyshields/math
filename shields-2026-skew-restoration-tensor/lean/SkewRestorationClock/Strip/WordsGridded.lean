/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsGridded.lean (dependency closure of the cell admission)
import SkewRestorationClock.Strip.WordsClosed
import SkewRestorationClock.Strip.WordsTerm
import SkewRestorationClock.Windows.BordersWinStripGrid

/-!
# `lem:free-action` for the strip setting with the producers' hypotheses

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`).

`free_action_final_strip_gridded` is `free_action_final_strip_closed` with `hD` replaced by the
hypotheses of `direction_of_strip_gridded`: the regularity of the proper denominators of `Γ_E`
(`StripGammaReg`), the terminal value `χ_LH = f / c` (`hχdef`), and the gridded ratios
`G_LH Γ_K⁻¹` and `Γ_K Γ_E⁻¹` below `m - a p + 1`.  The low coefficients of the Gram series
(`hW`) are supplied by `W_low_eq_of_lowEnds`.  `hρ` is the hypothesis of `hD` itself.

`free_action_final_strip_inl` and `free_action_final_strip_inr` also replace `hY`, by `hY_inl`
(non-terminal child, gridded ratio `Γ_K Γ_E⁻¹` below `N_K p + w + 1`) and `hY_inr` (terminal child,
gridded ratio and the regularity of its terminal factor).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Grid PowerSeries Matrix

/-- The `hD` of `free_action_final_strip_closed` from the hypotheses of
`direction_of_strip_gridded`. -/
theorem hD_of_gridded {p a : ℕ} {fpr : Lambda} {S : ℕ+} {c r : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (hSf : S ∈ fpr.vars) {m l : ℕ} (EL : EndData p a) (hl : 1 ≤ l) (hlN : l ≤ EL.N)
    (hS1 : l * p ≤ (S : ℕ)) (hw : a * p + (EL.ω.width + 1) ≤ m + 1)
    (hmod : p ∣ m - a * p - EL.ω.width) (hreg : StripGammaReg fpr EL.ω EL.R p l a m)
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (hLowL : LowEnds CH IH EL.ω p EL.R)
    (hχdef : coeff m (valueV m LH jtSeries) =
      algebraMap Lambda LambdaField fpr / algebraMap Lambda LambdaField c)
    (hgrid : GriddedBelow p (m - a * p + 1)
      (gOf m jtSeries LH * (gammaPair (EL.ω.compose EL.R))⁻¹)) :
    ∀ x : Fin (EL.ω.width + 1) → Lambda,
      rhoRow EL.ω.width (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ
        lamVec x = 0 →
      ∃ D : DerOn LambdaField, Direction fpr m (a * p) (lamVec x) D
        (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
          (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) EL.ω.width a p
          (lamVec x)) := by
  intro x hρ
  have hwL := W_low_eq_of_lowEnds hLH h0H lH EL.hω EL.hp EL.hf2 EL.hR (by omega) hLowL
  exact direction_of_strip_gridded EL.hω EL.hp EL.hf2 EL.hR EL.hspR EL.hRrow hl hlN
    (width_lt_of_legal EL.hω EL.hp) hS1 EL.ha hwL x hf hfe hc hcS hr hSf m (by omega) hmod hreg
    hLH hχdef hgrid hρ

/-- **`free_action_final` for the strip setting, with `hD` from its producers.**  The hypotheses
`hl`, `hlN`, `hS1`, `hmod`, `hreg`, `hχdef` and the gridded ratios `hG` (`G_LH Γ_K⁻¹`) and `hgrid`
(`Γ_K Γ_E⁻¹`) are those of `direction_of_strip_gridded`, with `Γ_E` the paired heat of `ω ∘ R` of
the left source and `Γ_K` that of the child; `hW` is derived from `hLowL`. -/
theorem free_action_final_strip_gridded {p a l : ℕ} {fpr : Lambda} {S : ℕ+} {c r : Lambda}
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (hSf : S ∈ fpr.vars) {m : ℕ} (EL : EndData p a)
    (EY : EndData p a ⊕ TermData fpr p a)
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
    (hw : a * p + (EL.ω.width + 1) ≤ m + 1)
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (cH : IsCut LH (a * p + (EL.ω.width + 1)))
    (hLowL : LowEnds CH IH EL.ω p EL.R) (hLowK : LowEnds CH IH (childω EY) p (childR EY))
    (hspan : Prof.span (cellProfile (EL.ω.compose EL.R)).2 ≤ m)
    (hloc : LocSeries fpr (a * p + EL.ω.width) (unitU m LH jtSeries) ∧
      LocSeries fpr (a * p + EL.ω.width) (childOf hf EY).U ∧
      LocSeries fpr (a * p + EL.ω.width) EL.signal ∧
      LocSeries fpr (a * p + EL.ω.width) (EL.turn hLc').signal)
    (hnb : SmallSeries fpr (a * p + EL.ω.width)
      (unitU m LH jtSeries * (childOf hf EY).U - EL.signal * (EL.turn hLc').signal))
    (hl : 1 ≤ l) (hlN : l ≤ EL.N) (hS1 : l * p ≤ (S : ℕ))
    (hmod : p ∣ m - a * p - EL.ω.width) (hreg : StripGammaReg fpr EL.ω EL.R p l a m)
    (hχdef : coeff m (valueV m LH jtSeries) =
      algebraMap Lambda LambdaField fpr / algebraMap Lambda LambdaField c)
    (hG : GriddedBelow p (m - a * p + 1)
      (gOf m jtSeries LH * (gammaPair ((childω EY).compose (childR EY)))⁻¹))
    (hgrid : GriddedBelow p (m - a * p + 1)
      (gammaPair ((childω EY).compose (childR EY)) * (gammaPair (EL.ω.compose EL.R))⁻¹))
    (hY : ∀ x : Fin (EL.ω.width + 1) → Lambda,
      rhoRow EL.ω.width (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ
        lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D m jtSeries
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) EL.ω.width a p
            (lamVec x)) →
        (childOf hf EY).Dir D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) EL.ω.width a p
            (lamVec x)))
    (hfree : ∀ x : Fin (EL.ω.width + 1) → Lambda,
      rhoRow EL.ω.width (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ
        lamVec x = 0 →
      ∀ j : Fin (EL.ω.width + 1),
      LetterFree S ((neutralHead EL.ω EL.R p a *ᵥ lamVec x) j +
        (castMat (MarkedInner.width_rotate EL.ω)
          (neutralHead (EL.turn hLc').ω (EL.turn hLc').R p a) *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1) *ᵥ lamVec x) j -
        (castMat hK (childOf hf EY).Bm *ᵥ lamVec x) j)) :
    AgreesOnR0 (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)
      (adj (Operators.gram EL.ω.width
        (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
        (castMat hK (childOf hf EY).Bm))
      (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1)) := by
  have hp0 : p ≠ 0 := by have := EL.hf2; omega
  have hE : constantCoeff (gammaPair (EL.ω.compose EL.R)) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  have hKc : constantCoeff (gammaPair ((childω EY).compose (childR EY))) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  have hgE : GriddedBelow p (m - a * p + 1)
      (gammaPair (EL.ω.compose EL.R) * (gammaPair ((childω EY).compose (childR EY)))⁻¹) :=
    gammaPair_ratio_inv hp0 (BE := (childω EY).compose (childR EY)) (BK := EL.ω.compose EL.R)
      hgrid
  exact free_action_final_strip_closed hf hfe hc hcS hr EL EY hK hLc' hm hS hw hLH h0H lH cH
    hLowL hLowK hspan hloc hnb
    (hD_of_gridded hf hfe hc hcS hr hSf EL hl hlN hS1 hw hmod hreg hLH h0H lH hLowL hχdef
      (gridded_ratio_of_ratios hp0 hE hKc hG hgE))
    hY hfree

set_option linter.style.longLine false in
/-- **`free_action_final_strip_gridded` for a non-terminal child**, with `hY` from `hY_inl`: the
ratio `Γ_K Γ_E⁻¹` is gridded below `max (m - a p + 1) (N_K p + w + 1)`. -/
theorem free_action_final_strip_inl {p a l : ℕ} {fpr : Lambda} {S : ℕ+} {c r : Lambda}
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (hSf : S ∈ fpr.vars) {m : ℕ} (EL : EndData p a)
    (E : EndData p a)
    (hK : (childOf hf (Sum.inl E : EndData p a ⊕ TermData fpr p a)).n = EL.ω.width)
    {Lc' : Matrix (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1))
      (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1)) LambdaField}
    (hLc' : IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate EL.A)).2) EL.c') Lc'
      (Finset.univ.image (Prof.properCol (cellProfile (rotate EL.A)).2))
      (Finset.univ.image (Prof.properRow (cellProfile (rotate EL.A)).2)))
    (hm : Prof.span (cellProfile (EL.ω.compose EL.A)).2 =
      Prof.span (cellProfile ((childω (Sum.inl E : EndData p a ⊕ TermData fpr p a)).compose (childA (Sum.inl E : EndData p a ⊕ TermData fpr p a)))).2)
    (hS : (cellProfile ((childω (Sum.inl E : EndData p a ⊕ TermData fpr p a)).compose (childA (Sum.inl E : EndData p a ⊕ TermData fpr p a)))).2.schur =
      (cellProfile (EL.ω.compose EL.A)).2.schur)
    (hw : a * p + (EL.ω.width + 1) ≤ m + 1)
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (cH : IsCut LH (a * p + (EL.ω.width + 1)))
    (hLowL : LowEnds CH IH EL.ω p EL.R) (hLowK : LowEnds CH IH (childω (Sum.inl E : EndData p a ⊕ TermData fpr p a)) p (childR (Sum.inl E : EndData p a ⊕ TermData fpr p a)))
    (hspan : Prof.span (cellProfile (EL.ω.compose EL.R)).2 ≤ m)
    (hloc : LocSeries fpr (a * p + EL.ω.width) (unitU m LH jtSeries) ∧
      LocSeries fpr (a * p + EL.ω.width) (childOf hf (Sum.inl E : EndData p a ⊕ TermData fpr p a)).U ∧
      LocSeries fpr (a * p + EL.ω.width) EL.signal ∧
      LocSeries fpr (a * p + EL.ω.width) (EL.turn hLc').signal)
    (hnb : SmallSeries fpr (a * p + EL.ω.width)
      (unitU m LH jtSeries * (childOf hf (Sum.inl E : EndData p a ⊕ TermData fpr p a)).U - EL.signal * (EL.turn hLc').signal))
    (hl : 1 ≤ l) (hlN : l ≤ EL.N) (hS1 : l * p ≤ (S : ℕ))
    (hmod : p ∣ m - a * p - EL.ω.width) (hreg : StripGammaReg fpr EL.ω EL.R p l a m)
    (hχdef : coeff m (valueV m LH jtSeries) =
      algebraMap Lambda LambdaField fpr / algebraMap Lambda LambdaField c)
    (hG : GriddedBelow p (m - a * p + 1)
      (gOf m jtSeries LH * (gammaPair ((childω (Sum.inl E : EndData p a ⊕ TermData fpr p a)).compose (childR (Sum.inl E : EndData p a ⊕ TermData fpr p a))))⁻¹))
    (hgrid : GriddedBelow p (max (m - a * p + 1) (E.N * p + E.ω.width + 1))
      (gammaPair (E.ω.compose E.R) * (gammaPair (EL.ω.compose EL.R))⁻¹))
    (hspanK : Prof.span (cellProfile (E.ω.compose E.R)).2 ≤ m)
    (hfree : ∀ x : Fin (EL.ω.width + 1) → Lambda,
      rhoRow EL.ω.width (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ
        lamVec x = 0 →
      ∀ j : Fin (EL.ω.width + 1),
      LetterFree S ((neutralHead EL.ω EL.R p a *ᵥ lamVec x) j +
        (castMat (MarkedInner.width_rotate EL.ω)
          (neutralHead (EL.turn hLc').ω (EL.turn hLc').R p a) *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1) *ᵥ lamVec x) j -
        (castMat hK (childOf hf (Sum.inl E : EndData p a ⊕ TermData fpr p a)).Bm *ᵥ lamVec x) j)) :
    AgreesOnR0 (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)
      (adj (Operators.gram EL.ω.width
        (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
        (castMat hK (childOf hf (Sum.inl E : EndData p a ⊕ TermData fpr p a)).Bm))
      (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1))   := by
  have hwK : E.ω.width = EL.ω.width := (childOf_n hf (Sum.inl E : EndData p a ⊕ TermData fpr p a)).symm.trans hK
  exact free_action_final_strip_gridded hf hfe hc hcS hr hSf EL (Sum.inl E : EndData p a ⊕ TermData fpr p a) hK hLc' hm hS hw hLH
    h0H lH cH hLowL hLowK hspan hloc hnb hl hlN hS1 hmod hreg hχdef hG
    (hgrid.mono (le_max_left _ _))
    (fun x hx => hY_inl hf E EL hwK (hgrid.mono (le_max_right _ _)) hspanK (lamVec x) hx) hfree

set_option linter.style.longLine false in
/-- **`free_action_final_strip_gridded` for a terminal child**, with `hY` from `hY_inr`: the
regularity `hregT` of its terminal factor along the variation of `f°` is the named input. -/
theorem free_action_final_strip_inr {p a l : ℕ} {fpr : Lambda} {S : ℕ+} {c r : Lambda}
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (hSf : S ∈ fpr.vars) {m : ℕ} (EL : EndData p a)
    (T : TermDataStrip fpr p a)
    (hK : (childOf hf (Sum.inr T.toTermData : EndData p a ⊕ TermData fpr p a)).n = EL.ω.width)
    {Lc' : Matrix (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1))
      (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1)) LambdaField}
    (hLc' : IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate EL.A)).2) EL.c') Lc'
      (Finset.univ.image (Prof.properCol (cellProfile (rotate EL.A)).2))
      (Finset.univ.image (Prof.properRow (cellProfile (rotate EL.A)).2)))
    (hm : Prof.span (cellProfile (EL.ω.compose EL.A)).2 =
      Prof.span (cellProfile ((childω (Sum.inr T.toTermData : EndData p a ⊕ TermData fpr p a)).compose (childA (Sum.inr T.toTermData : EndData p a ⊕ TermData fpr p a)))).2)
    (hS : (cellProfile ((childω (Sum.inr T.toTermData : EndData p a ⊕ TermData fpr p a)).compose (childA (Sum.inr T.toTermData : EndData p a ⊕ TermData fpr p a)))).2.schur =
      (cellProfile (EL.ω.compose EL.A)).2.schur)
    (hw : a * p + (EL.ω.width + 1) ≤ m + 1)
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (cH : IsCut LH (a * p + (EL.ω.width + 1)))
    (hLowL : LowEnds CH IH EL.ω p EL.R) (hLowK : LowEnds CH IH (childω (Sum.inr T.toTermData : EndData p a ⊕ TermData fpr p a)) p (childR (Sum.inr T.toTermData : EndData p a ⊕ TermData fpr p a)))
    (hspan : Prof.span (cellProfile (EL.ω.compose EL.R)).2 ≤ m)
    (hloc : LocSeries fpr (a * p + EL.ω.width) (unitU m LH jtSeries) ∧
      LocSeries fpr (a * p + EL.ω.width) (childOf hf (Sum.inr T.toTermData : EndData p a ⊕ TermData fpr p a)).U ∧
      LocSeries fpr (a * p + EL.ω.width) EL.signal ∧
      LocSeries fpr (a * p + EL.ω.width) (EL.turn hLc').signal)
    (hnb : SmallSeries fpr (a * p + EL.ω.width)
      (unitU m LH jtSeries * (childOf hf (Sum.inr T.toTermData : EndData p a ⊕ TermData fpr p a)).U - EL.signal * (EL.turn hLc').signal))
    (hl : 1 ≤ l) (hlN : l ≤ EL.N) (hS1 : l * p ≤ (S : ℕ))
    (hmod : p ∣ m - a * p - EL.ω.width) (hreg : StripGammaReg fpr EL.ω EL.R p l a m)
    (hχdef : coeff m (valueV m LH jtSeries) =
      algebraMap Lambda LambdaField fpr / algebraMap Lambda LambdaField c)
    (hG : GriddedBelow p (m - a * p + 1)
      (gOf m jtSeries LH * (gammaPair ((childω (Sum.inr T.toTermData : EndData p a ⊕ TermData fpr p a)).compose (childR (Sum.inr T.toTermData : EndData p a ⊕ TermData fpr p a))))⁻¹))
    (hgrid : GriddedBelow p (max (m - a * p + 1) (T.N * p + T.ω.width + 1))
      (gammaPair (T.ω.compose T.R) * (gammaPair (EL.ω.compose EL.R))⁻¹))
    (hmT : T.N * p + T.ω.width ≤ m)
    (hregT : ∀ x : Fin (EL.ω.width + 1) → LambdaField,
      rhoRow EL.ω.width (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D m jtSeries
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) EL.ω.width a p x) →
        ∀ n, Reg fpr (coeff n (terminalFactor T.ω p T.M T.A T.R T.l T.c D)))
    (hfree : ∀ x : Fin (EL.ω.width + 1) → Lambda,
      rhoRow EL.ω.width (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ
        lamVec x = 0 →
      ∀ j : Fin (EL.ω.width + 1),
      LetterFree S ((neutralHead EL.ω EL.R p a *ᵥ lamVec x) j +
        (castMat (MarkedInner.width_rotate EL.ω)
          (neutralHead (EL.turn hLc').ω (EL.turn hLc').R p a) *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1) *ᵥ lamVec x) j -
        (castMat hK (childOf hf (Sum.inr T.toTermData : EndData p a ⊕ TermData fpr p a)).Bm *ᵥ lamVec x) j)) :
    AgreesOnR0 (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)
      (adj (Operators.gram EL.ω.width
        (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
        (castMat hK (childOf hf (Sum.inr T.toTermData : EndData p a ⊕ TermData fpr p a)).Bm))
      (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1))   := by
  have hwK : T.ω.width = EL.ω.width := (childOf_n hf (Sum.inr T.toTermData : EndData p a ⊕ TermData fpr p a)).symm.trans hK
  exact free_action_final_strip_gridded hf hfe hc hcS hr hSf EL (Sum.inr T.toTermData : EndData p a ⊕ TermData fpr p a) hK hLc' hm
    hS hw hLH h0H lH cH hLowL hLowK hspan hloc hnb hl hlN hS1 hmod hreg hχdef hG
    (hgrid.mono (le_max_left _ _))
    (fun x hx => hY_inr hf T EL hwK hmT (hgrid.mono (le_max_right _ _)) hregT (lamVec x) hx)
    hfree

end SkewRestorationClock.Strip
