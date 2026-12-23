/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedLiveTwoBranch
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSZero

/-!
# The source pair of a live pin

Each of the two source windows at a live pin carries the words of a connected board of span `w`
with the Schur function of the mark.  Its cleared residue is the source tensor of that board
(`tts_source_window_tensor`), and the paired coframe product of such a board through degree `w` is
that of the mark, because the monic of a connected board of span `w` is determined by its Schur
function.  So both windows have the tensor of one series `S`, and their sum has the doubled tensor.
This is the `Fpair` hypothesis of `mixed_live_two_branch`.

Sorry-free.
-/

open scoped Matrix Polynomial

open Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (span)

section SourcePair

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "inc" => positiveRawEmbedding
local notation "incl" => algebraMap (markedCapLowerField w) PhysicalCoframeField

set_option maxHeartbeats 3200000 in
-- Both source tensors, the common root and the doubled tensor are assembled in one context.
/-- **The cleared residue of the source pair at a live pin.**  For two source reads `Ds σ` whose
windows at the pin carry the words of connected boards `U σ` of span `w` with the Schur function
of the connected diagram `W` (and whose caps are included in the window words as in
`tts_source_window_tensor`), and a root `α` of the monic of `W`, there are a series `S` with the
paired coframe product of `W` through degree `w` as coefficients and a matrix `Fpair`, the sum of
the two source windows, with the doubled tensor of `S` as cleared residue.  The window pair sum of
any reads with the same band pair sum is `Fpair`. -/
theorem mixed_live_source_pair {N M p : ℕ} (Ds D : Bool → NoTailRead N)
    (hDs : ∀ σ, IsConnectedSkew (Ds σ).diagram) (hN : M * p ≤ N + 1) (hw : 0 < w) (hp : w < p)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (cuts : ∀ σ, TtsPinCuts (Ds σ).diagram p w j)
    (cap : ∀ σ, OneTailActualCap (Ds σ).diagram w)
    {U : Bool → Diagram} {W : Diagram} (hU : ∀ σ, IsConnectedSkew (U σ))
    (hWc : IsConnectedSkew W) (hspU : ∀ σ, span (U σ) = w) (hspW : span W = w)
    (hS : ∀ σ, cellSchur (U σ) = cellSchur W)
    (hword : ∀ σ (k : ℕ), k ≤ w → Xw (Ds σ).diagram ((j * p + k : ℕ) : ℤ) = Xw (U σ) k ∧
      Yw (Ds σ).diagram ((j * p + k : ℕ) : ℤ) = Yw (U σ) k)
    (hcapX : ∀ σ (x : ℕ), 1 ≤ x → x ≤ w → Xw (Ds σ).diagram (x : ℤ) = 1 →
      Xw (Ds σ).diagram ((j * p + x : ℕ) : ℤ) = 1)
    (hcapY : ∀ σ (y : ℕ), 1 ≤ y → y ≤ w → Yw (Ds σ).diagram ((j * p + y : ℕ) : ℤ) = 1 →
      Yw (Ds σ).diagram (y : ℤ) = 1)
    (α : Low) (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile W).2)
    (hband : oneTailBand (D false) p w j + oneTailBand (D true) p w j =
      oneTailBand (Ds false) p w j + oneTailBand (Ds true) p w j) :
    ∃ (S : PowerSeries Low) (Fpair : Matrix Seat Seat PhysicalCoframeField),
      (∀ k : ℕ, k ≤ w → incl (PowerSeries.coeff k S) =
        (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff k) ∧
      HasClearedLiveMatrix (markedCapRawEval w) α Fpair
        (-(coframeTensor w 1 S + coframeTensor w 1 S)) ∧
      oneTailBand (D false) p w j + oneTailBand (D true) p w j = Fpair.map inc := by
  classical
  have hinj : Function.Injective (noTailTopEval w) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have key : ∀ σ, ∃ (P : Matrix Seat Seat PhysicalCoframeField) (r l : PowerSeries Low),
      P.map inc = oneTailBand (Ds σ) p w j ∧
      (∀ k : ℕ, k ≤ w → incl (PowerSeries.coeff k (r * l)) =
        (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff k) ∧
      HasClearedLiveMatrix (markedCapRawEval w) α P (-coframeTensor w 1 (r * l)) := fun σ => by
    obtain ⟨β, P, r, l, hβ, hP, hrl, hres⟩ := tts_source_window_tensor (Ds σ) (hDs σ) hN hw hp
      hj hjM (cuts σ) (cap σ) (hU σ) (hspU σ) (hword σ) (hcapX σ) (hcapY σ)
    have hmon : noTailPanelMonic (cellProfile (U σ)).2 = noTailPanelMonic (cellProfile W).2 :=
      ordinary_one_tail_monic_of_whole (hU σ) hWc (hS σ)
    have hαβ : β = α := by
      have h := hinj (hβ.trans (hmon.trans hα.symm))
      have h' := sub_right_injective h
      exact Polynomial.C_injective h'.symm |>.symm
    subst hαβ
    refine ⟨P, r, l, hP, fun k hk => (hrl k hk).trans
      (ordinary_no_tail_same_monic_inclusive (hU σ) hWc hw (hspU σ) hspW hmon k hk), hres⟩
  choose P r l hP hcoef hres using key
  have hT : coframeTensor w 1 (r false * l false) = coframeTensor w 1 (r true * l true) :=
    coframeTensor_one_eq_of_image_eq (K := PhysicalCoframeField)
      (algebraMap Low PhysicalCoframeField).injective
      (fun k => (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff k)
      (hcoef false) (hcoef true)
  refine ⟨r false * l false, P false + P true, hcoef false, ?_, ?_⟩
  · have h := cleared_live_matrix_add (markedCapRawEval w) α (hres false) (hres true)
    rw [← hT, ← neg_add] at h
    exact h
  · rw [hband]
    apply Matrix.ext
    intro i k
    have h := congrFun (congrFun (hP false) i) k
    have h' := congrFun (congrFun (hP true) i) k
    simp only [Matrix.add_apply, Matrix.map_apply, map_add] at h h' ⊢
    rw [h, h']

set_option maxHeartbeats 3200000 in
-- The source pair and the mate branch are composed in one context.
/-- **The branch data of a live pin from its source pair and mate windows.**  The source pair
(`mixed_live_source_pair`) supplies `S` and `Fpair`, and the mate windows
(`mixed_live_two_branch`) then give connected heads `E σ` of the index of `W` with their coframe
series `R σ`, window matrices `Hhead σ` and the second branch of `LiveCapResidueBranch` for the
cap gauge residues of the mate caps `A σ`. -/
theorem mixed_live_pin_branch_data_flags {N M p : ℕ} (Ds D : Bool → NoTailRead N)
    (hDs : ∀ σ, IsConnectedSkew (Ds σ).diagram) (hD : ∀ σ, IsConnectedSkew (D σ).diagram)
    (hN : M * p ≤ N + 1) (hw : 0 < w) (hp : w < p)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (cutsS : ∀ σ, TtsPinCuts (Ds σ).diagram p w j)
    (cuts : ∀ σ, TtsPinCuts (D σ).diagram p w j)
    (cap : ∀ σ, OneTailActualCap (Ds σ).diagram w)
    {Dg : Bool → Diagram} (hDg : ∀ σ, (D σ).diagram = Dg σ)
    (A : ∀ σ, OneTailActualCap (Dg σ) w)
    {US U' : Bool → Diagram} {W : Diagram} (hUS : ∀ σ, IsConnectedSkew (US σ))
    (hU' : ∀ σ, IsConnectedSkew (U' σ))
    (hWc : IsConnectedSkew W) (hspUS : ∀ σ, span (US σ) = w) (hspU : ∀ σ, span (U' σ) = w)
    (hspW : span W = w) (hSS : ∀ σ, cellSchur (US σ) = cellSchur W)
    (hS : ∀ σ, cellSchur (U' σ) = cellSchur W)
    (hwordS : ∀ σ (k : ℕ), k ≤ w → Xw (Ds σ).diagram ((j * p + k : ℕ) : ℤ) = Xw (US σ) k ∧
      Yw (Ds σ).diagram ((j * p + k : ℕ) : ℤ) = Yw (US σ) k)
    (hword : ∀ σ (k : ℕ), k ≤ w → Xw (D σ).diagram ((j * p + k : ℕ) : ℤ) = Xw (U' σ) k ∧
      Yw (D σ).diagram ((j * p + k : ℕ) : ℤ) = Yw (U' σ) k)
    (hcapX : ∀ σ (x : ℕ), 1 ≤ x → x ≤ w → Xw (Ds σ).diagram (x : ℤ) = 1 →
      Xw (Ds σ).diagram ((j * p + x : ℕ) : ℤ) = 1)
    (hcapY : ∀ σ (y : ℕ), 1 ≤ y → y ≤ w → Yw (Ds σ).diagram ((j * p + y : ℕ) : ℤ) = 1 →
      Yw (Ds σ).diagram (y : ℤ) = 1)
    (α : Low) (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile W).2)
    (hband : oneTailBand (D false) p w j + oneTailBand (D true) p w j =
      oneTailBand (Ds false) p w j + oneTailBand (Ds true) p w j) :
    ∃ (S : PowerSeries Low)
      (E : Bool → SkewCofactorIndependence.BetaDiagram ((cellProfile W).1 + 1))
      (R : Bool → PowerSeries Low) (Fpair : Matrix Seat Seat PhysicalCoframeField)
      (Hhead : Bool → Matrix Seat Seat PhysicalCoframeField) (v : Bool → PowerSeries Low),
      (∀ σ, (E σ).Connected) ∧ (∀ σ, span (E σ) = w) ∧ PowerSeries.constantCoeff S = 1 ∧
      (∀ σ (i : Seat), incl (PowerSeries.coeff i.val (R σ)) =
        (physicalCoframe (E σ)).coeff i.val) ∧
      Fpair = Hhead false + Hhead true ∧
      HasClearedLiveMatrix (markedCapRawEval w) α Fpair
        (-(coframeTensor w 1 S + coframeTensor w 1 S)) ∧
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
  have hJ : j * p + (w + 1) ≤ N + 1 := tts_band_bound hN hp hjM
  obtain ⟨S, Fpair, hS0, hF, hpair⟩ := mixed_live_source_pair Ds D hDs hN hw hp hj hjM cutsS cap
    hUS hWc hspUS hspW hSS hwordS hcapX hcapY α hα hband
  obtain ⟨E, R, Hhead, v, hE, hEw, hS1, hCoe, -, hPair, h, hv, hprod, hfl⟩ :=
    mixed_live_two_branch_data_flags D hD hN hw hp hj hjM cuts hDg A hU' hWc hspU hspW hS hword α hα
      hJ S hS0 Fpair hpair
  exact ⟨S, E, R, Fpair, Hhead, v, hE, hEw, hS1, hCoe, hPair, hF, h, hv, hprod,
    hfl⟩

/-- **The branch data of a live pin from its source pair and mate windows.**  The source pair
(`mixed_live_source_pair`) supplies `S` and `Fpair`, and the mate windows
(`mixed_live_two_branch`) then give connected heads `E σ` of the index of `W` with their coframe
series `R σ`, window matrices `Hhead σ` and the second branch of `LiveCapResidueBranch` for the
cap gauge residues of the mate caps `A σ`. -/
theorem mixed_live_pin_branch_data {N M p : ℕ} (Ds D : Bool → NoTailRead N)
    (hDs : ∀ σ, IsConnectedSkew (Ds σ).diagram) (hD : ∀ σ, IsConnectedSkew (D σ).diagram)
    (hN : M * p ≤ N + 1) (hw : 0 < w) (hp : w < p)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (cutsS : ∀ σ, TtsPinCuts (Ds σ).diagram p w j)
    (cuts : ∀ σ, TtsPinCuts (D σ).diagram p w j)
    (cap : ∀ σ, OneTailActualCap (Ds σ).diagram w)
    {Dg : Bool → Diagram} (hDg : ∀ σ, (D σ).diagram = Dg σ)
    (A : ∀ σ, OneTailActualCap (Dg σ) w)
    {US U' : Bool → Diagram} {W : Diagram} (hUS : ∀ σ, IsConnectedSkew (US σ))
    (hU' : ∀ σ, IsConnectedSkew (U' σ))
    (hWc : IsConnectedSkew W) (hspUS : ∀ σ, span (US σ) = w) (hspU : ∀ σ, span (U' σ) = w)
    (hspW : span W = w) (hSS : ∀ σ, cellSchur (US σ) = cellSchur W)
    (hS : ∀ σ, cellSchur (U' σ) = cellSchur W)
    (hwordS : ∀ σ (k : ℕ), k ≤ w → Xw (Ds σ).diagram ((j * p + k : ℕ) : ℤ) = Xw (US σ) k ∧
      Yw (Ds σ).diagram ((j * p + k : ℕ) : ℤ) = Yw (US σ) k)
    (hword : ∀ σ (k : ℕ), k ≤ w → Xw (D σ).diagram ((j * p + k : ℕ) : ℤ) = Xw (U' σ) k ∧
      Yw (D σ).diagram ((j * p + k : ℕ) : ℤ) = Yw (U' σ) k)
    (hcapX : ∀ σ (x : ℕ), 1 ≤ x → x ≤ w → Xw (Ds σ).diagram (x : ℤ) = 1 →
      Xw (Ds σ).diagram ((j * p + x : ℕ) : ℤ) = 1)
    (hcapY : ∀ σ (y : ℕ), 1 ≤ y → y ≤ w → Yw (Ds σ).diagram ((j * p + y : ℕ) : ℤ) = 1 →
      Yw (Ds σ).diagram (y : ℤ) = 1)
    (α : Low) (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile W).2)
    (hband : oneTailBand (D false) p w j + oneTailBand (D true) p w j =
      oneTailBand (Ds false) p w j + oneTailBand (Ds true) p w j) :
    ∃ (S : PowerSeries Low)
      (E : Bool → SkewCofactorIndependence.BetaDiagram ((cellProfile W).1 + 1))
      (R : Bool → PowerSeries Low) (Fpair : Matrix Seat Seat PhysicalCoframeField)
      (Hhead : Bool → Matrix Seat Seat PhysicalCoframeField) (v : Bool → PowerSeries Low),
      (∀ σ, (E σ).Connected) ∧ (∀ σ, span (E σ) = w) ∧ PowerSeries.constantCoeff S = 1 ∧
      (∀ σ (i : Seat), incl (PowerSeries.coeff i.val (R σ)) =
        (physicalCoframe (E σ)).coeff i.val) ∧
      Fpair = Hhead false + Hhead true ∧
      HasClearedLiveMatrix (markedCapRawEval w) α Fpair
        (-(coframeTensor w 1 S + coframeTensor w 1 S)) ∧
      (∀ σ, HasClearedLiveMatrix (markedCapRawEval w) α (Hhead σ)
        (-coframeTensor w ((↑(liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero)⁻¹ :
          PowerSeries Low) * R σ) (v σ))) ∧
      (∀ σ, PowerSeries.constantCoeff (v σ) = 1) ∧
      (∀ σ, PowerSeries.trunc (w + 1)
        (((↑(liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero)⁻¹ : PowerSeries Low) *
          R σ) * v σ) = PowerSeries.trunc (w + 1) S) := by
  obtain ⟨S, E, R, Fpair, Hhead, v, hE, hEw, hS1, hCoe, hPair, hF, h, hv, hprod, -⟩ :=
    mixed_live_pin_branch_data_flags Ds D hDs hD hN hw hp hj hjM cutsS cuts cap hDg A hUS hU' hWc
      hspUS hspU hspW hSS hS hwordS hword hcapX hcapY α hα hband
  exact ⟨S, E, R, Fpair, Hhead, v, hE, hEw, hS1, hCoe, hPair, hF, h, hv, hprod⟩

set_option maxHeartbeats 3200000 in
-- The source pair and the mate branch are composed in one context.
/-- **The residue branch of a live pin from its source pair and mate windows.**  The source pair
(`mixed_live_source_pair`) supplies `S` and `Fpair`, and the mate windows
(`mixed_live_two_branch`) then give connected heads `E σ` of the index of `W` with their coframe
series `R σ`, window matrices `Hhead σ` and the second branch of `LiveCapResidueBranch` for the
cap gauge residues of the mate caps `A σ`. -/
theorem mixed_live_pin_branch {N M p : ℕ} (Ds D : Bool → NoTailRead N)
    (hDs : ∀ σ, IsConnectedSkew (Ds σ).diagram) (hD : ∀ σ, IsConnectedSkew (D σ).diagram)
    (hN : M * p ≤ N + 1) (hw : 0 < w) (hp : w < p)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (cutsS : ∀ σ, TtsPinCuts (Ds σ).diagram p w j)
    (cuts : ∀ σ, TtsPinCuts (D σ).diagram p w j)
    (cap : ∀ σ, OneTailActualCap (Ds σ).diagram w)
    {Dg : Bool → Diagram} (hDg : ∀ σ, (D σ).diagram = Dg σ)
    (A : ∀ σ, OneTailActualCap (Dg σ) w)
    {US U' : Bool → Diagram} {W : Diagram} (hUS : ∀ σ, IsConnectedSkew (US σ))
    (hU' : ∀ σ, IsConnectedSkew (U' σ))
    (hWc : IsConnectedSkew W) (hspUS : ∀ σ, span (US σ) = w) (hspU : ∀ σ, span (U' σ) = w)
    (hspW : span W = w) (hSS : ∀ σ, cellSchur (US σ) = cellSchur W)
    (hS : ∀ σ, cellSchur (U' σ) = cellSchur W)
    (hwordS : ∀ σ (k : ℕ), k ≤ w → Xw (Ds σ).diagram ((j * p + k : ℕ) : ℤ) = Xw (US σ) k ∧
      Yw (Ds σ).diagram ((j * p + k : ℕ) : ℤ) = Yw (US σ) k)
    (hword : ∀ σ (k : ℕ), k ≤ w → Xw (D σ).diagram ((j * p + k : ℕ) : ℤ) = Xw (U' σ) k ∧
      Yw (D σ).diagram ((j * p + k : ℕ) : ℤ) = Yw (U' σ) k)
    (hcapX : ∀ σ (x : ℕ), 1 ≤ x → x ≤ w → Xw (Ds σ).diagram (x : ℤ) = 1 →
      Xw (Ds σ).diagram ((j * p + x : ℕ) : ℤ) = 1)
    (hcapY : ∀ σ (y : ℕ), 1 ≤ y → y ≤ w → Yw (Ds σ).diagram ((j * p + y : ℕ) : ℤ) = 1 →
      Yw (Ds σ).diagram (y : ℤ) = 1)
    (α : Low) (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile W).2)
    (hband : oneTailBand (D false) p w j + oneTailBand (D true) p w j =
      oneTailBand (Ds false) p w j + oneTailBand (Ds true) p w j) :
    ∃ (S : PowerSeries Low)
      (E : Bool → SkewCofactorIndependence.BetaDiagram ((cellProfile W).1 + 1))
      (R : Bool → PowerSeries Low) (Fpair : Matrix Seat Seat PhysicalCoframeField)
      (Hhead : Bool → Matrix Seat Seat PhysicalCoframeField),
      (∀ σ, (E σ).Connected) ∧ (∀ σ, span (E σ) = w) ∧ PowerSeries.constantCoeff S = 1 ∧
      (∀ σ (i : Seat), incl (PowerSeries.coeff i.val (R σ)) =
        (physicalCoframe (E σ)).coeff i.val) ∧
      Fpair = Hhead false + Hhead true ∧
      LiveCapResidueBranch (markedCapRawEval w) α Fpair Hhead
        (fun σ => liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero) R S := by
  have hJ : j * p + (w + 1) ≤ N + 1 := tts_band_bound hN hp hjM
  obtain ⟨S, Fpair, hS0, hF, hpair⟩ := mixed_live_source_pair Ds D hDs hN hw hp hj hjM cutsS cap
    hUS hWc hspUS hspW hSS hwordS hcapX hcapY α hα hband
  obtain ⟨E, R, Hhead, hE, hEw, hS1, hCoe, -, hPair, hres⟩ := mixed_live_two_branch D hD hN hw hp
    hj hjM cuts hDg A hU' hWc hspU hspW hS hword α hα hJ S hS0 Fpair hF hpair
  exact ⟨S, E, R, Fpair, Hhead, hE, hEw, hS1, hCoe, hPair, hres⟩

end SourcePair

end SkewRestorationBash
