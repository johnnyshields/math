/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedLiveMatePole
import SkewRestorationBash.Exit.MixedLiveCapAssembly

/-!
# The residue branch of the two mate windows at a live pin

Both mate reads of a live pin carry, between square cuts, the words of a connected board of span
`w` with the Schur function of the mark.  Each window is then the image of a matrix with a
connected marked pole at the selected root (`mixed_live_mate_pole`), and the cleared residue of
each is `-coframeTensor w (g⁻¹ r) (l g)` with `g` its own cap gauge residue.  Given the cleared
residue of the source pair, the two windows form the second branch of `LiveCapResidueBranch`: the
product `r l` of each pole is the paired coframe product of the mark through degree `w`, which is
the common series `S`, and the window pair sum is the source pair sum.

The cap gauges are returned unspecified, and no equation between a pole coframe and a coframe of
the mark is used or produced.

Sorry-free.
-/

open scoped Matrix Polynomial

open Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (span CohField)

section TwoBranch

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "inc" => positiveRawEmbedding
local notation "incl" => algebraMap (markedCapLowerField w) PhysicalCoframeField

/-- **The monic of the mark from its top-quotient root.**  The root equation in the form
`topQuotientOf … = physicalCoframeLetters w - α` is the root equation of the monic of the
panel. -/
theorem mixed_live_monic_of_top_quotient {r : ℕ} (P : Profile r) (α : Low)
    (h : SkewCoframeRigidity.Coframe.topQuotientOf physicalCoframeLetters (profileBetaDiagram P) =
      physicalCoframeLetters w - algebraMap Low PhysicalCoframeField α) :
    noTailTopEval w (X - C α) = noTailPanelMonic P := by
  rw [← ordinary_one_tail_original_monic_physical P, h]
  change positiveRawEmbedding (markedCapRawEval w (X - C α)) = _
  exact congrArg positiveRawEmbedding (by
    rw [map_sub]
    exact (congrArg₂ (· - ·) (Polynomial.aeval_X _) (Polynomial.aeval_C _ _)))

set_option maxHeartbeats 3200000 in
-- Two mate poles, their ranks and the branch data are assembled in one context.
/-- **The second residue branch for the two mate windows of a live pin.**  `D σ` are the mate
reads at the pin `j` and `A σ` actual caps of their diagrams `Dg σ`; `U' σ` is a connected board of
span `w` with the Schur function of the connected diagram `W` whose words the window of `D σ`
carries between square cuts; `α` is a root of the monic of `W`; `S` has the paired coframe product
of `W` through degree `w` as coefficients; `Fpair` has the cleared residue of the source pair, and
its window is the sum of the two mate windows.  Then the mate windows have connected marked poles
with the common index of `W`, constant coefficient of `S` is one, and `Fpair` is the sum of the
mate windows, which form the branch with two live heads. -/
theorem mixed_live_two_branch_data_flags {N M p : ℕ} (D : Bool → NoTailRead N)
    (hD : ∀ σ, IsConnectedSkew (D σ).diagram) (hN : M * p ≤ N + 1) (hw : 0 < w) (hp : w < p)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (cuts : ∀ σ, TtsPinCuts (D σ).diagram p w j)
    {Dg : Bool → Diagram} (hDg : ∀ σ, (D σ).diagram = Dg σ)
    (A : ∀ σ, OneTailActualCap (Dg σ) w)
    {U' : Bool → Diagram} {W : Diagram} (hU' : ∀ σ, IsConnectedSkew (U' σ))
    (hWc : IsConnectedSkew W) (hspU : ∀ σ, span (U' σ) = w) (hspW : span W = w)
    (hS : ∀ σ, cellSchur (U' σ) = cellSchur W)
    (hword : ∀ σ (k : ℕ), k ≤ w → Xw (D σ).diagram ((j * p + k : ℕ) : ℤ) = Xw (U' σ) k ∧
      Yw (D σ).diagram ((j * p + k : ℕ) : ℤ) = Yw (U' σ) k)
    (α : Low) (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile W).2)
    (hJ : j * p + (w + 1) ≤ N + 1) (S : PowerSeries Low)
    (hS0 : ∀ k : ℕ, k ≤ w → incl (PowerSeries.coeff k S) =
      (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff k)
    (Fpair : Matrix Seat Seat PhysicalCoframeField)
    (hpair : oneTailBand (D false) p w j + oneTailBand (D true) p w j = Fpair.map inc) :
    ∃ (E : Bool → BetaDiagram ((cellProfile W).1 + 1)) (R : Bool → PowerSeries Low)
      (Hhead : Bool → Matrix Seat Seat PhysicalCoframeField) (v : Bool → PowerSeries Low),
      (∀ σ, (E σ).Connected) ∧ (∀ σ, span (E σ) = w) ∧ PowerSeries.constantCoeff S = 1 ∧
      (∀ σ (i : Seat), incl (PowerSeries.coeff i.val (R σ)) =
        (physicalCoframe (E σ)).coeff i.val) ∧
      (∀ σ, (Hhead σ).map inc = oneTailBand (D σ) p w j) ∧
      Fpair = Hhead false + Hhead true ∧
      (∀ σ, HasClearedLiveMatrix (markedCapRawEval w) α (Hhead σ)
        (-coframeTensor w ((↑(liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero)⁻¹ :
          PowerSeries Low) * R σ) (v σ))) ∧
      (∀ σ, PowerSeries.constantCoeff (v σ) = 1) ∧
      (∀ σ, PowerSeries.trunc (w + 1)
        (((↑(liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero)⁻¹ : PowerSeries Low) *
          R σ) * v σ) = PowerSeries.trunc (w + 1) S) ∧
      (∀ σ, (∀ x : ℕ, x ∈ insert w (SkewCoframeRigidity.Coframe.rowSet (E σ)) ↔
          (x : ℤ) ∈ SkewRibbonPeriod.betaX (U' σ)) ∧
        (∀ y : ℕ, y ∈ insert 0 (SkewCoframeRigidity.Coframe.colSet (E σ)) ↔
          (y : ℤ) ∈ SkewRibbonPeriod.betaY (U' σ))) := by
  classical
  have key : ∀ σ, ∃ (P : Matrix Seat Seat PhysicalCoframeField)
      (E : BetaDiagram ((cellProfile W).1 + 1))
      (Pole : ConnectedMarkedPole (w := w) E
        (liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero) α P),
      P.map inc = oneTailBand (D σ) p w j ∧
      (∀ k : ℕ, k ≤ w → incl (PowerSeries.coeff k (Pole.right * Pole.left)) =
        (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff k) ∧
      (∀ x : ℕ, x ∈ insert w (SkewCoframeRigidity.Coframe.rowSet E) ↔
        (x : ℤ) ∈ SkewRibbonPeriod.betaX (U' σ)) ∧
      (∀ y : ℕ, y ∈ insert 0 (SkewCoframeRigidity.Coframe.colSet E) ↔
        (y : ℤ) ∈ SkewRibbonPeriod.betaY (U' σ)) := fun σ =>
    mixed_live_mate_pole_flags (D σ) (hD σ) hN hw hp hj hjM (cuts σ) (hDg σ) (A σ) (hU' σ) hWc
      (hspU σ) hspW (hS σ) (hword σ) α hα hJ
  choose P E Pole hP hcoef hfx hfy using key
  have hlow : ∀ σ, PowerSeries.constantCoeff (Pole σ).left = 1 := fun σ => by
    apply (incl : Low →+* PhysicalCoframeField).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using (Pole σ).left_coeff 0
  have hrow : ∀ σ, PowerSeries.constantCoeff (Pole σ).right = 1 := fun σ => by
    apply (incl : Low →+* PhysicalCoframeField).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using (Pole σ).right_coeff 0
  have hS1 : PowerSeries.constantCoeff S = 1 := by
    have h : incl (PowerSeries.coeff 0 S) =
        incl (PowerSeries.coeff 0 ((Pole false).right * (Pole false).left)) :=
      (hS0 0 (Nat.zero_le _)).trans (hcoef false 0 (Nat.zero_le _)).symm
    have h' := (incl : Low →+* PhysicalCoframeField).injective h
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hrow, hlow, mul_one] at h'
    exact h'
  have hprod : ∀ σ, PowerSeries.trunc (w + 1)
      (((↑(liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero)⁻¹ : PowerSeries Low) *
        (Pole σ).right) * ((Pole σ).left *
          (liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero : PowerSeries Low))) =
      PowerSeries.trunc (w + 1) S := fun σ => by
    have hg := Units.inv_mul (liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero)
    have e : ((↑(liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero)⁻¹ : PowerSeries Low) *
        (Pole σ).right) * ((Pole σ).left *
          (liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero : PowerSeries Low)) =
        (Pole σ).right * (Pole σ).left := by
      calc _ = ((↑(liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero)⁻¹ : PowerSeries Low) *
            (liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero : PowerSeries Low)) *
            ((Pole σ).right * (Pole σ).left) := by ring
        _ = _ := by rw [hg, one_mul]
    rw [e]
    apply Polynomial.ext
    intro k
    by_cases hk : k < w + 1
    · simp only [PowerSeries.coeff_trunc, hk, ite_true]
      exact (incl : Low →+* PhysicalCoframeField).injective
        ((hcoef σ k (by omega)).trans (hS0 k (by omega)).symm)
    · simp only [PowerSeries.coeff_trunc, hk, ite_false]
  have hpr : Fpair = P false + P true := by
    apply Matrix.map_injective positiveRawEmbedding.injective
    ext i k
    have h := congrFun (congrFun hpair i) k
    rw [← hP false, ← hP true] at h
    simp only [Matrix.add_apply, Matrix.map_apply, map_add] at h ⊢
    exact h.symm
  refine ⟨E, fun σ => (Pole σ).right, P, fun σ => (Pole σ).left *
      (liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero : PowerSeries Low),
    fun σ => (Pole σ).connected, fun σ => (Pole σ).width, hS1,
    fun σ i => (Pole σ).right_coeff i, hP, hpr, fun σ => (Pole σ).residue, fun σ => ?_, hprod,
    fun σ => ⟨hfx σ, hfy σ⟩⟩
  rw [map_mul, hlow, liveCapGaugeResidue_const', mul_one]

/-- **The second residue branch for the two mate windows of a live pin.**  `D σ` are the mate
reads at the pin `j` and `A σ` actual caps of their diagrams `Dg σ`; `U' σ` is a connected board of
span `w` with the Schur function of the connected diagram `W` whose words the window of `D σ`
carries between square cuts; `α` is a root of the monic of `W`; `S` has the paired coframe product
of `W` through degree `w` as coefficients; `Fpair` has the cleared residue of the source pair, and
its window is the sum of the two mate windows.  Then the mate windows have connected marked poles
with the common index of `W`, constant coefficient of `S` is one, and `Fpair` is the sum of the
mate windows, which form the branch with two live heads. -/
theorem mixed_live_two_branch_data {N M p : ℕ} (D : Bool → NoTailRead N)
    (hD : ∀ σ, IsConnectedSkew (D σ).diagram) (hN : M * p ≤ N + 1) (hw : 0 < w) (hp : w < p)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (cuts : ∀ σ, TtsPinCuts (D σ).diagram p w j)
    {Dg : Bool → Diagram} (hDg : ∀ σ, (D σ).diagram = Dg σ)
    (A : ∀ σ, OneTailActualCap (Dg σ) w)
    {U' : Bool → Diagram} {W : Diagram} (hU' : ∀ σ, IsConnectedSkew (U' σ))
    (hWc : IsConnectedSkew W) (hspU : ∀ σ, span (U' σ) = w) (hspW : span W = w)
    (hS : ∀ σ, cellSchur (U' σ) = cellSchur W)
    (hword : ∀ σ (k : ℕ), k ≤ w → Xw (D σ).diagram ((j * p + k : ℕ) : ℤ) = Xw (U' σ) k ∧
      Yw (D σ).diagram ((j * p + k : ℕ) : ℤ) = Yw (U' σ) k)
    (α : Low) (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile W).2)
    (hJ : j * p + (w + 1) ≤ N + 1) (S : PowerSeries Low)
    (hS0 : ∀ k : ℕ, k ≤ w → incl (PowerSeries.coeff k S) =
      (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff k)
    (Fpair : Matrix Seat Seat PhysicalCoframeField)
    (hpair : oneTailBand (D false) p w j + oneTailBand (D true) p w j = Fpair.map inc) :
    ∃ (E : Bool → BetaDiagram ((cellProfile W).1 + 1)) (R : Bool → PowerSeries Low)
      (Hhead : Bool → Matrix Seat Seat PhysicalCoframeField) (v : Bool → PowerSeries Low),
      (∀ σ, (E σ).Connected) ∧ (∀ σ, span (E σ) = w) ∧ PowerSeries.constantCoeff S = 1 ∧
      (∀ σ (i : Seat), incl (PowerSeries.coeff i.val (R σ)) =
        (physicalCoframe (E σ)).coeff i.val) ∧
      (∀ σ, (Hhead σ).map inc = oneTailBand (D σ) p w j) ∧
      Fpair = Hhead false + Hhead true ∧
      (∀ σ, HasClearedLiveMatrix (markedCapRawEval w) α (Hhead σ)
        (-coframeTensor w ((↑(liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero)⁻¹ :
          PowerSeries Low) * R σ) (v σ))) ∧
      (∀ σ, PowerSeries.constantCoeff (v σ) = 1) ∧
      (∀ σ, PowerSeries.trunc (w + 1)
        (((↑(liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero)⁻¹ : PowerSeries Low) *
          R σ) * v σ) = PowerSeries.trunc (w + 1) S) := by
  obtain ⟨E, R, Hhead, v, hE, hEw, hS1, hCoe, hP, hPair, h, hv, hprod, -⟩ :=
    mixed_live_two_branch_data_flags D hD hN hw hp hj hjM cuts hDg A hU' hWc hspU hspW hS hword α
      hα hJ S hS0 Fpair hpair
  exact ⟨E, R, Hhead, v, hE, hEw, hS1, hCoe, hP, hPair, h, hv, hprod⟩

/-- **The second residue branch for the two mate windows of a live pin.**  The same data as
`mixed_live_two_branch_data`, packaged as the second constructor of `LiveCapResidueBranch`. -/
theorem mixed_live_two_branch {N M p : ℕ} (D : Bool → NoTailRead N)
    (hD : ∀ σ, IsConnectedSkew (D σ).diagram) (hN : M * p ≤ N + 1) (hw : 0 < w) (hp : w < p)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (cuts : ∀ σ, TtsPinCuts (D σ).diagram p w j)
    {Dg : Bool → Diagram} (hDg : ∀ σ, (D σ).diagram = Dg σ)
    (A : ∀ σ, OneTailActualCap (Dg σ) w)
    {U' : Bool → Diagram} {W : Diagram} (hU' : ∀ σ, IsConnectedSkew (U' σ))
    (hWc : IsConnectedSkew W) (hspU : ∀ σ, span (U' σ) = w) (hspW : span W = w)
    (hS : ∀ σ, cellSchur (U' σ) = cellSchur W)
    (hword : ∀ σ (k : ℕ), k ≤ w → Xw (D σ).diagram ((j * p + k : ℕ) : ℤ) = Xw (U' σ) k ∧
      Yw (D σ).diagram ((j * p + k : ℕ) : ℤ) = Yw (U' σ) k)
    (α : Low) (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile W).2)
    (hJ : j * p + (w + 1) ≤ N + 1) (S : PowerSeries Low)
    (hS0 : ∀ k : ℕ, k ≤ w → incl (PowerSeries.coeff k S) =
      (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff k)
    (Fpair : Matrix Seat Seat PhysicalCoframeField)
    (hF : HasClearedLiveMatrix (markedCapRawEval w) α Fpair
      (-(coframeTensor w 1 S + coframeTensor w 1 S)))
    (hpair : oneTailBand (D false) p w j + oneTailBand (D true) p w j = Fpair.map inc) :
    ∃ (E : Bool → BetaDiagram ((cellProfile W).1 + 1)) (R : Bool → PowerSeries Low)
      (Hhead : Bool → Matrix Seat Seat PhysicalCoframeField),
      (∀ σ, (E σ).Connected) ∧ (∀ σ, span (E σ) = w) ∧ PowerSeries.constantCoeff S = 1 ∧
      (∀ σ (i : Seat), incl (PowerSeries.coeff i.val (R σ)) =
        (physicalCoframe (E σ)).coeff i.val) ∧
      (∀ σ, (Hhead σ).map inc = oneTailBand (D σ) p w j) ∧
      Fpair = Hhead false + Hhead true ∧
      LiveCapResidueBranch (markedCapRawEval w) α Fpair Hhead
        (fun σ => liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero) R S := by
  obtain ⟨E, R, Hhead, v, hE, hEw, hS1, hCoe, hP, hPair, h, hv, hprod⟩ :=
    mixed_live_two_branch_data D hD hN hw hp hj hjM cuts hDg A hU' hWc hspU hspW hS hword α hα hJ
      S hS0 Fpair hpair
  exact ⟨E, R, Hhead, hE, hEw, hS1, hCoe, hP, hPair,
    .two (v false) (v true) hF (h false) (h true) (hv false) (hv true) (hprod false)
      (hprod true)⟩

end TwoBranch

end SkewRestorationBash
