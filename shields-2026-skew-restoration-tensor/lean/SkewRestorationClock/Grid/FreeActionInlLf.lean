/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionInlLf.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionChartLf
import SkewRestorationClock.Grid.FreeActionLocSeries
import SkewRestorationClock.Grid.FreeActionLowEnds
import SkewRestorationClock.Grid.FreeActionNative
import SkewRestorationClock.Strip.WordsGridded

/-!
# `lem:free-action` at a free head of a chart source, non-terminal child: the producers wired in

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = 1` or `a = t`).

`actionR0_of_free_action_strip_inl` is `actionR0_of_free_action_strip_lf` for a non-terminal child
`E`, with the inputs that have producers replaced by the hypotheses of the producers:

* `hLowL`, `hLowK` by `WindowsAgree` of the mate with the inner of the left source and with the
  half-turned inner of the child (the incident child is the strip of `ω_K^*`)
  (`lowEnds_of_windowsAgree`);
* `hD` by the hypotheses of `Strip.hD_of_gridded` (the regularity `hreg` of the denominators of
  `Γ_E`, the terminal value `hχdef`, the gridded ratios `hG`, `hgrid`);
* `hY` by `Strip.hY_inl` (the gridded ratio `Γ_K Γ_E⁻¹` below `N_K p + w + 1`);
* `hloc` by the cut after the head, the base heights of the three outers at `a` and
  `a p + w < S` (`hloc_of_heights`).

The producers state their conclusion for every `x`; the letter-free form needed here is the
specialization.  The inputs that remain are `hnb`, the end data `EL`, `E`, `hLc'`, the bookkeeping
`hm`, `hS`, `hspan`, `hnat` and the slot data.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

/-- **The action of a non-terminal free head on `R_0`, with the strip producers.** -/
theorem actionR0_of_free_action_strip_inl {p a l : ℕ} {fpr : Lambda} {S : ℕ+} {c r : Lambda}
    {ν M : ℕ} (P : Profile (ν + 1))
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (hSf : S ∈ fpr.vars) (EL E : EndData p a)
    (hK : (childOf hf (Sum.inl E : EndData p a ⊕ TermData fpr p a)).n = EL.ω.width)
    {Lc' : Matrix (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1))
      (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1)) LambdaField}
    (hLc' : IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate EL.A)).2) EL.c') Lc'
      (Finset.univ.image (Prof.properCol (cellProfile (rotate EL.A)).2))
      (Finset.univ.image (Prof.properRow (cellProfile (rotate EL.A)).2)))
    (hm : Prof.span (cellProfile (EL.ω.compose EL.A)).2 =
      Prof.span (cellProfile (E.ω.compose E.A)).2)
    (hS : (cellProfile (E.ω.compose E.A)).2.schur = (cellProfile (EL.ω.compose EL.A)).2.schur)
    (hw : a * p + (EL.ω.width + 1) ≤ (Prof.span P) + 1)
    (haS : a * p ≤ (S : ℕ)) (hlt : a * p + EL.ω.width < (S : ℕ)) (haM : a ≤ M)
    (hbL : heightB EL.A a = 1) (hbR : heightB (rotate EL.A) a = 1) (hbY : heightB E.A a = 1)
    (hwinL : WindowsAgree p EL.ω.E P.cells) (hwinK : WindowsAgree p E.ω.rotate.E P.cells)
    (hspan : Prof.span (cellProfile (EL.ω.compose EL.R)).2 ≤ (Prof.span P))
    (hspanK : Prof.span (cellProfile (E.ω.compose E.R)).2 ≤ (Prof.span P))
    (hnb : SmallSeries fpr (a * p + EL.ω.width)
      (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        (childOf hf (Sum.inl E : EndData p a ⊕ TermData fpr p a)).U -
        EL.signal * (EL.turn hLc').signal))
    (hl : 1 ≤ l) (hlN : l ≤ EL.N) (hS1 : l * p ≤ (S : ℕ))
    (hreg : StripGammaReg fpr EL.ω EL.R p l a (Prof.span P))
    (hχdef : coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      algebraMap Lambda LambdaField fpr / algebraMap Lambda LambdaField c)
    (hG : GriddedBelow p (Prof.span P - a * p + 1)
      (gOf (Prof.span P) jtSeries (Prof.properPaddedInverse P) *
        (gammaPair (E.ω.compose E.R))⁻¹))
    (hgrid : GriddedBelow p (max (Prof.span P - a * p + 1) (E.N * p + E.ω.width + 1))
      (gammaPair (E.ω.compose E.R) * (gammaPair (EL.ω.compose EL.R))⁻¹))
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
  have hwK : E.ω.width = EL.ω.width :=
    (childOf_n hf (Sum.inl E : EndData p a ⊕ TermData fpr p a)).symm.trans hK
  have hp0 : p ≠ 0 := by have := EL.hf2; omega
  have hM1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h] at hpos; simp at hpos
    · exact h
  have hLH := Prof.isPaddedInverse_properPaddedInverse P
  have h0H := Prof.properPadded_zero_notMem P
  have lH := Prof.properPadded_last_notMem P
  have hmod : p ∣ Prof.span P - a * p - EL.ω.width := by
    refine ⟨M - a, ?_⟩
    have : Prof.span P - a * p - EL.ω.width = (M - a) * p := by
      rw [Nat.sub_mul]; omega
    rw [this, Nat.mul_comm]
  have hLowL := lowEnds_of_windowsAgree EL.hω EL.hp EL.hf2 P hM1 hspanP.symm hwinL EL.hR
  have hLowK : LowEnds (Finset.univ.image (Prof.properCol P))
      (Finset.univ.image (Prof.properRow P))
      (childω (Sum.inl E : EndData p a ⊕ TermData fpr p a)).rotate p
      (rotate (childR (Sum.inl E : EndData p a ⊕ TermData fpr p a))) :=
    lowEnds_of_windowsAgree (MarkedInner.isLegal_rotate E.hω)
      ((MarkedInner.period_rotate _).trans E.hp) E.hf2 P hM1
      (by rw [MarkedInner.width_rotate, hwK]; exact hspanP.symm) hwinK
      (SkewGluing.isConnectedSkew_rotate E.hR)
  have hE : constantCoeff (gammaPair (EL.ω.compose EL.R)) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  have hKc : constantCoeff (gammaPair (E.ω.compose E.R)) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  have hgE : GriddedBelow p (Prof.span P - a * p + 1)
      (gammaPair (EL.ω.compose EL.R) * (gammaPair (E.ω.compose E.R))⁻¹) :=
    gammaPair_ratio_inv hp0 (BE := E.ω.compose E.R) (BK := EL.ω.compose EL.R)
      (hgrid.mono (le_max_left _ _))
  have hD := hD_of_gridded hf hfe hc hcS hr hSf EL hl hlN hS1 hw hmod hreg hLH h0H lH hLowL hχdef
    (gridded_ratio_of_ratios hp0 hE hKc hG hgE)
  have hloc := hloc_of_heights hf hfe hc hcS hr EL (Sum.inl E : EndData p a ⊕ TermData fpr p a)
    hK hLc' hLH h0H hw cH hlt hbL hbR
    (by show a < span E.A; have := E.haM; rw [E.hspA]; exact this) hbY
  have hωK : (E.ω.rotate).IsLegal := MarkedInner.isLegal_rotate E.hω
  have hpK : (E.ω.rotate).period = p := (MarkedInner.period_rotate _).trans E.hp
  have hR'' : IsConnectedSkew (rotate E.R) := SkewGluing.isConnectedSkew_rotate E.hR
  have hspR'' : span (rotate E.R) = E.N := by rw [SkewGluing.span_rotate]; exact E.hspR
  have haN : a < E.N := by have := E.haM; have := E.hMN; omega
  have hwK' : E.ω.rotate.width = EL.ω.width := (MarkedInner.width_rotate E.ω).trans hwK
  have hW := W_low_eq_of_lowEnds hLH h0H lH hωK hpK E.hf2 hR'' (by omega) hLowK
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
      adj (gram EL.ω.width (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
          unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries))
        (castMat hK (childOf hf (Sum.inl E : EndData p a ⊕ TermData fpr p a)).Bm) =
      projOpOf L₁ jtSeries (unitU EL.ω.width (endBoardInit P EL.ω.width) jtSeries) := by
    obtain ⟨L₁, hL₁, hEq⟩ := hnat_core (a := a) (N := E.N) (K := M) (ωK := E.ω.rotate)
      (ωE := E.ω) (R'' := rotate E.R) (RE := E.R) P hωK hpK E.hf2 hR'' hspR''
      (wordY_rotate_row E.hR E.hspR E.hRrow) E.ha haN
      (MarkedInner.rotate_rotate _).symm SkewGluing.rotate_rotate.symm hwK' hwK hM1
      hspanP hwinK hcut1 (fun n hn => hW n (by rw [MarkedInner.width_rotate, hwK]; exact hn))
      hbase hI hT
    exact ⟨L₁, hL₁, hEq⟩
  exact actionR0_of_free_action_strip_lf P hf hfe hc hcS hr EL
    (Sum.inl E : EndData p a ⊕ TermData fpr p a) hK hLc' hm hS hw haS hLowL hLowK hspan hloc hnb
    (fun x _ hx => hD x hx)
    (fun x _ hx D hv => hY_inl hf E EL hwK (hgrid.mono (le_max_right _ _)) hspanK (lamVec x) hx D hv)
    hbase hspanP hpos hcut1 hcut2 c1 cH hI hT hnat L₀ h₀

end SkewRestorationClock.Grid
