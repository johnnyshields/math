/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionChildEr2.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionClosedEr2
import SkewRestorationClock.Grid.FreeActionChildLf
import SkewRestorationClock.Grid.FreeActionSumsSwap
import SkewRestorationClock.Grid.FreeActionGammaLow
import SkewRestorationClock.Grid.FreeActionChartAssembly

/-!
# `lem:free-action` at a free head of a chart source, any orientation of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`).

`actionR0_of_free_action_strip_child_er2` is `actionR0_of_free_action_strip_child_er` with two
changes.  `LowEnds` of the board against the left strip is not used: the Gram agreement `hWL` is
derived from the child's windows and the gridded ratio `hgrid` (`hWL_of_gridded`), and `hD` is
produced from it by `direction_of_strip_gridded`.  The common initial sums are proved in either
orientation: `hori` says that the boards of the source ends and of the child have the end windows of
the mate (`hsum_unequal`) or the source ends have those of the half-turned mate and the child's
strip those of the mate (`hsum_swapped`); the second case is the half-turn of the
source.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

/-- **The action of a free head on `R_0`, for any incident child and independent source ends.** -/
theorem actionR0_of_free_action_strip_child_er2 {p a l : ℕ} {fpr : Lambda} {S : ℕ+} {c r : Lambda}
    {ν M : ℕ} (P : Profile (ν + 1))
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) (hSf : S ∈ fpr.vars) (EL : EndData p a)
    (EY : EndData p a ⊕ TermData fpr p a) (hK : (childOf hf EY).n = EL.ω.width)
    (ER : EndData p a) (hERω : ER.ω = EL.ω.rotate) (hERR : ER.R = rotate EL.R)
    (hR : ER.ω.width = EL.ω.width)
    (hw : a * p + (EL.ω.width + 1) ≤ (Prof.span P) + 1)
    (haS : a * p ≤ (S : ℕ)) (hlt : a * p + EL.ω.width < (S : ℕ)) (haM : a ≤ M)
    (hbL : heightB EL.A a = 1) (hbR : heightB ER.A a = 1)
    (hlocY : LocSeries fpr (a * p + EL.ω.width) (childOf hf EY).U)
    (hori : (LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
        EL.ω p EL.A ∧
      LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
        EL.ω p (rotate ER.A) ∧
      LowEnds (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P))
        (childω EY).rotate p (rotate (childA EY))) ∨
      (LowEnds (Finset.univ.image (Prof.properCol P.rotate))
        (Finset.univ.image (Prof.properRow P.rotate)) EL.ω p EL.A ∧
      LowEnds (Finset.univ.image (Prof.properCol P.rotate))
        (Finset.univ.image (Prof.properRow P.rotate)) EL.ω p (rotate ER.A) ∧
      LowEnds (Finset.univ.image (Prof.properCol P.rotate))
        (Finset.univ.image (Prof.properRow P.rotate)) (childω EY) p (childA EY)))
    (hwinK : WindowsAgree p (childω EY).rotate.E P.cells)
    (hspan : Prof.span (cellProfile (EL.ω.compose EL.R)).2 ≤ (Prof.span P))
    (hnb : SmallSeries fpr (a * p + EL.ω.width)
      (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries * (childOf hf EY).U -
        EL.signal * ER.signal))
    (hl : 1 ≤ l) (hlN : l ≤ EL.N) (hS1 : l * p ≤ (S : ℕ))
    (hreg : StripGammaReg fpr EL.ω EL.R p l a (Prof.span P))
    (hχdef : coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      algebraMap Lambda LambdaField fpr / algebraMap Lambda LambdaField c)
    (hG : GriddedBelow p (Prof.span P - a * p + 1)
      (gOf (Prof.span P) jtSeries (Prof.properPaddedInverse P) *
        (gammaPair ((childω EY).compose (childR EY)))⁻¹))
    (hgrid : GriddedBelow p (Prof.span P - a * p + 1)
      (gammaPair ((childω EY).compose (childR EY)) * (gammaPair (EL.ω.compose EL.R))⁻¹))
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
  obtain ⟨sK, tK, NK, hωK, hpK, hf2K, hphK, hAK, hRK, hspK, hRrowK, ha1K, haNK⟩ := childStrip EY
  have hwK : (childω EY).width = EL.ω.width := (childOf_n hf EY).symm.trans hK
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
  have hLowK : LowEnds (Finset.univ.image (Prof.properCol P))
      (Finset.univ.image (Prof.properRow P)) (childω EY).rotate p (rotate (childR EY)) :=
    lowEnds_of_windowsAgree (MarkedInner.isLegal_rotate hωK)
      ((MarkedInner.period_rotate _).trans hpK) hf2K P hM1
      (by rw [MarkedInner.width_rotate, hwK]; exact hspanP.symm) hwinK
      (SkewGluing.isConnectedSkew_rotate hRK)
  have hE : constantCoeff (gammaPair (EL.ω.compose EL.R)) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  have hKc : constantCoeff (gammaPair ((childω EY).compose (childR EY))) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  have hgE : GriddedBelow p (Prof.span P - a * p + 1)
      (gammaPair (EL.ω.compose EL.R) * (gammaPair ((childω EY).compose (childR EY)))⁻¹) :=
    gammaPair_ratio_inv hp0 (BE := (childω EY).compose (childR EY)) (BK := EL.ω.compose EL.R)
      hgrid
  have hloc : LocSeries fpr (a * p + EL.ω.width)
        (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ∧
      LocSeries fpr (a * p + EL.ω.width) (childOf hf EY).U ∧
      LocSeries fpr (a * p + EL.ω.width) EL.signal ∧
      LocSeries fpr (a * p + EL.ω.width) ER.signal := by
    refine ⟨locSeries_board_head hf hfe hc hcS hr hLH h0H hw cH hlt, hlocY, ?_, ?_⟩
    · exact locSeries_diagU_head hf hfe hc hcS hr EL.hω EL.hp EL.hf2 EL.hA
        (by have := EL.haM; rw [EL.hspA]; exact this) hbL hlt
    · have := locSeries_diagU_head hf hfe hc hcS hr ER.hω ER.hp ER.hf2 ER.hA
        (by have := ER.haM; rw [ER.hspA]; exact this) hbR (by rw [hR]; exact hlt)
      rwa [hR] at this
  have hωK' : ((childω EY).rotate).IsLegal := MarkedInner.isLegal_rotate hωK
  have hpK' : ((childω EY).rotate).period = p := (MarkedInner.period_rotate _).trans hpK
  have hR'' : IsConnectedSkew (rotate (childR EY)) := SkewGluing.isConnectedSkew_rotate hRK
  have hspR'' : span (rotate (childR EY)) = NK := by rw [SkewGluing.span_rotate]; exact hspK
  have hwK' : (childω EY).rotate.width = EL.ω.width := (MarkedInner.width_rotate _).trans hwK
  have hW := W_low_eq_of_lowEnds hLH h0H lH hωK' hpK' hf2K hR'' (by omega) hLowK
  have hWK : ∀ n ≤ EL.ω.width,
      coeff n (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) =
        coeff n (jtSeries * gammaPair ((childω EY).compose (childR EY))) := fun n hn => by
    have := hW n (by rw [MarkedInner.width_rotate, hwK]; exact hn)
    rwa [MarkedInner.rotate_compose hRK.2.1 (childω EY),
      gammaPair_rotate (hωK.isConnectedSkew_compose hRK)] at this
  have hww : EL.ω.width < p := width_lt_of_legal EL.hω EL.hp
  have hWL := hWL_of_gridded hww (constantCoeff_gammaPair _) (constantCoeff_gammaPair _)
    (hgrid.mono (by omega)) hWK
  have hD := fun (x : Fin (EL.ω.width + 1) → Lambda)
      (hρ : rhoRow EL.ω.width (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) ⬝ᵥ lamVec x = 0) =>
    direction_of_strip_gridded EL.hω EL.hp EL.hf2 EL.hR EL.hspR EL.hRrow hl hlN hww hS1 EL.ha hWL
      x hf hfe hc hcS hr hSf (Prof.span P) (by omega) hmod hreg hLH hχdef
      (gridded_ratio_of_ratios hp0 hE hKc hG hgE) hρ
  have hBm : castMat hK (childOf hf EY).Bm =
      castMat hwK (neutralHead (childω EY) (childR EY) p a) := by
    rw [← childOf_Bm hf EY, castMat_castMat]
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
        (castMat hK (childOf hf EY).Bm) =
      projOpOf L₁ jtSeries (unitU EL.ω.width (endBoardInit P EL.ω.width) jtSeries) := by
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
      neutralHead EL.ω EL.A p 0 + castMat hR (neutralHead ER.ω ER.A p 0) := by
    rcases hori with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hsum_unequal (P := P) (ωL := EL.ω) (ωK := (childω EY).rotate) (ωE := childω EY)
        (ωR := ER.ω) (DL := EL.A) (DR := rotate ER.A) (AK := rotate (childA EY))
        (AE := childA EY) (AR := ER.A) EL.hω EL.hp EL.hf2 hωK' hpK' EL.hA
        (SkewGluing.isConnectedSkew_rotate ER.hA) (SkewGluing.isConnectedSkew_rotate hAK)
        (MarkedInner.rotate_rotate _).symm SkewGluing.rotate_rotate.symm hERω
        SkewGluing.rotate_rotate.symm hwK hR hwK' h1 h2 h3
    · exact hsum_swapped (P := P) (ωL := EL.ω) (ωK := (childω EY).rotate) (ωE := childω EY)
        (ωR := ER.ω) (DL := EL.A) (DR := rotate ER.A) (AK := rotate (childA EY))
        (AE := childA EY) (AR := ER.A) EL.hω EL.hp EL.hf2 hωK' hpK' EL.hA
        (SkewGluing.isConnectedSkew_rotate ER.hA) (SkewGluing.isConnectedSkew_rotate hAK)
        (MarkedInner.rotate_rotate _).symm SkewGluing.rotate_rotate.symm hERω
        SkewGluing.rotate_rotate.symm hwK hR hwK' h1 h2
        (by rw [MarkedInner.rotate_rotate, SkewGluing.rotate_rotate]; exact h3)
  obtain ⟨L₁, hL₁, hA⟩ := hnat
  have hfin := free_action_final_strip_closed_er2 hf hfe hc hcS hr EL EY hK ER hERω hERR hR hsum hw
    hLH h0H lH c1 cH haS hWL hLowK hspan hloc hnb (fun x _ hx => hD x hx) hY
  rw [hA] at hfin
  exact actionR0_of_agreesOnR0 P hbase hspanP hpos hcut1 hcut2 c1 cH hw hI hT L₁ hL₁ hfin L₀ h₀

end SkewRestorationClock.Grid
