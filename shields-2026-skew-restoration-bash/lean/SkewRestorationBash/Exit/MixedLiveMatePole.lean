/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedLiveMatePlaced
import SkewRestorationBash.Exit.TwoTailSplitSourceTensor
import SkewRestorationBash.Exit.WindowShape
import SkewRestorationBash.Exit.MixedLiveMateFlags

/-!
# The pole of each mate window at a live pin

A mate window with the words of a connected board `U'` of span `w` between square cuts is occupied
at the root of the monic of `U'` (`mixed_live_mate_corner`), so `tts_split_head_read` gives its
connected pole at that root with the cap gauge of the mate read left unspecified: the
residue of the normalized window is `-coframeTensor w (g⁻¹ r) (l g)` with `g` the cap gauge
residue.  No inclusion between the cap and the board is used, which is what separates a mate
window from a source window.  The root is common to both readings and to the mark because the
monic of a connected board of span `w` is determined by its Schur function
(`ordinary_one_tail_monic_of_whole`).

Sorry-free.
-/

open Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField)

section Pole

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "inc" => positiveRawEmbedding

set_option maxHeartbeats 3200000 in
-- The proof assembles the corner, the monic of the placed board and the head read in one context.
/-- **The pole of a mate window at a live pin, with the mate's own cap gauge.**  For a mate read
`D` whose window at the pin `j` carries the words of a connected board `U'` of span `w` with the
Schur function of the mark, between square cuts, and a root `α` of the monic of the mark, the
window is the image of a matrix `P` that has a connected marked pole at `α` whose gauge is the
cap gauge residue of any actual cap `A` of `D`.  The beta lists of the board `U'` are the row labels (completed by `w`) and column labels
(completed by `0`) of the head. -/
theorem mixed_live_mate_pole_flags {N M p : ℕ} (D : NoTailRead N) (hD : IsConnectedSkew D.diagram)
    (hN : M * p ≤ N + 1) (hw : 0 < w) (hp : w < p) {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (cuts : TtsPinCuts D.diagram p w j) {Dg : Diagram} (hDg : D.diagram = Dg)
    (A : OneTailActualCap Dg w)
    {U' W : Diagram} (hU' : IsConnectedSkew U') (hWc : IsConnectedSkew W)
    (hspU : span U' = w) (hspW : span W = w) (hS : cellSchur U' = cellSchur W)
    (hword : ∀ k : ℕ, k ≤ w → Xw D.diagram ((j * p + k : ℕ) : ℤ) = Xw U' k ∧
      Yw D.diagram ((j * p + k : ℕ) : ℤ) = Yw U' k)
    (α : Low) (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile W).2)
    (hJ : j * p + (w + 1) ≤ N + 1) :
    ∃ (P : Matrix Seat Seat PhysicalCoframeField) (E : BetaDiagram ((cellProfile W).1 + 1))
      (Pole : ConnectedMarkedPole (w := w) E
        (liveCapGaugeResidue α A.lowerInverse A.no_zero) α P),
      P.map inc = oneTailBand D p w j ∧
      (∀ k : ℕ, k ≤ w → algebraMap Low PhysicalCoframeField
        (PowerSeries.coeff k (Pole.right * Pole.left)) =
          (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff k) ∧
      (∀ x : ℕ, x ∈ insert w (SkewCoframeRigidity.Coframe.rowSet E) ↔
        (x : ℤ) ∈ SkewRibbonPeriod.betaX U') ∧
      (∀ y : ℕ, y ∈ insert 0 (SkewCoframeRigidity.Coframe.colSet E) ↔
        (y : ℤ) ∈ SkewRibbonPeriod.betaY U') := by
  classical
  subst hDg
  have hα' : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U').2 :=
    hα.trans (ordinary_one_tail_monic_of_whole hWc hU' hS.symm)
  have hcorner : oneTailBand D p w j 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹ := by
    rw [hα', tts_band_eq D hJ]
    have hc₁ : HasPhysicalSquareCutBefore D.diagram (j * p + (w + 1)) := by
      simpa only [Nat.add_assoc] using cuts.2.2
    exact tts_window_corner D hD (Nat.mul_pos hj (by omega)) hJ cuts.2.1 hc₁ hU' hspU hword
  obtain ⟨P, V, hP, -, hdich⟩ := tts_split_head_read D hN hw hp hj hjM cuts A α hJ
  rcases hdich with ⟨-, hne⟩ | ⟨-, -, r, E, hrng, ⟨Pole⟩, hmon, -⟩
  · exact absurd hcorner hne
  have hmE := hmon Pole.normalized Pole.connected
  have hprod := tts_head_product_identity hw Pole.connected Pole.normalized Pole.width hmE hWc
    hspW hα
  have hcoef : ∀ k : ℕ, k ≤ w → algebraMap Low PhysicalCoframeField
      (PowerSeries.coeff k (Pole.right * Pole.left)) =
        (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff k := fun k hk =>
    (window_paired_product E Pole.right Pole.left (Pole.right * Pole.left) Pole.right_coeff
      Pole.left_coeff rfl k hk).trans (hprod k hk)
  have hSchur := window_whole_eq E Pole.connected Pole.width W hWc hspW hprod
  have hr : r = (cellProfile W).1 :=
    (window_rank_eq E E Pole.connected Pole.connected W hWc hSchur hSchur).1
  have hfl := mixed_live_flags_of_window_ranges D hD hU' hspU (Nat.mul_pos hj (by omega)) hJ hword
    E Pole.normalized Pole.width (fun x => (hrng x).1) (fun x => (hrng x).2)
  subst hr
  exact ⟨P, E, Pole, hP, hcoef, hfl.1, hfl.2⟩

/-- **The pole of a mate window at a live pin, with the mate's own cap gauge.**  For a mate read
`D` whose window at the pin `j` carries the words of a connected board `U'` of span `w` with the
Schur function of the mark, between square cuts, and a root `α` of the monic of the mark, the
window is the image of a matrix `P` that has a connected marked pole at `α` whose gauge is the
cap gauge residue of any actual cap `A` of `D`. -/
theorem mixed_live_mate_pole {N M p : ℕ} (D : NoTailRead N) (hD : IsConnectedSkew D.diagram)
    (hN : M * p ≤ N + 1) (hw : 0 < w) (hp : w < p) {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (cuts : TtsPinCuts D.diagram p w j) {Dg : Diagram} (hDg : D.diagram = Dg)
    (A : OneTailActualCap Dg w)
    {U' W : Diagram} (hU' : IsConnectedSkew U') (hWc : IsConnectedSkew W)
    (hspU : span U' = w) (hspW : span W = w) (hS : cellSchur U' = cellSchur W)
    (hword : ∀ k : ℕ, k ≤ w → Xw D.diagram ((j * p + k : ℕ) : ℤ) = Xw U' k ∧
      Yw D.diagram ((j * p + k : ℕ) : ℤ) = Yw U' k)
    (α : Low) (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile W).2)
    (hJ : j * p + (w + 1) ≤ N + 1) :
    ∃ (P : Matrix Seat Seat PhysicalCoframeField) (E : BetaDiagram ((cellProfile W).1 + 1))
      (Pole : ConnectedMarkedPole (w := w) E
        (liveCapGaugeResidue α A.lowerInverse A.no_zero) α P),
      P.map inc = oneTailBand D p w j ∧
      ∀ k : ℕ, k ≤ w → algebraMap Low PhysicalCoframeField
        (PowerSeries.coeff k (Pole.right * Pole.left)) =
          (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff k := by
  obtain ⟨P, E, Pole, hP, hc, -, -⟩ := mixed_live_mate_pole_flags D hD hN hw hp hj hjM cuts hDg A
    hU' hWc hspU hspW hS hword α hα hJ
  exact ⟨P, E, Pole, hP, hc⟩

end Pole

end SkewRestorationBash
