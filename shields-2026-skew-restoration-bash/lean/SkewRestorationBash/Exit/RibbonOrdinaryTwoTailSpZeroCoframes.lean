/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpZeroSplit

/-!
# The coframes of an occupied head are the cap gauges

A connected read whose right coframe times its left coframe is the product of the two cap gauges,
and which satisfies one of the two branches of the tensor split, has right coframe the gauge of its
own cap and left coframe the gauge of the turned cap, through degree \(w\).  Hence the creation
column of each cap at the root is the coframe of the head, respectively of its rotation.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCofactorIndependence
open SkewCoframeRigidity.Coframe (CohField)

section ZeroCoframes

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low

/-- Units cancel in truncated products. -/
theorem tts_trunc_cancel (n : ℕ) {u : PSˣ} {x y : PS}
    (h : PowerSeries.trunc n ((u : PS) * x) = PowerSeries.trunc n ((u : PS) * y)) :
    PowerSeries.trunc n x = PowerSeries.trunc n y := by
  have h2 := congrArg (fun p : Polynomial Low => PowerSeries.trunc n ((↑u⁻¹ : PS) * (p : PS))) h
  simpa only [PowerSeries.trunc_mul_trunc, ← mul_assoc, Units.inv_mul, one_mul] using h2

theorem tts_trunc_mul_congr (n : ℕ) {x x' : PS} (h : PowerSeries.trunc n x = PowerSeries.trunc n x')
    (y : PS) : PowerSeries.trunc n (x * y) = PowerSeries.trunc n (x' * y) := by
  rw [← PowerSeries.trunc_trunc_mul (n := n) (f := x), h, PowerSeries.trunc_trunc_mul]

/-- A series of constant coefficient one, as a unit. -/
noncomputable def tts_oneUnit (a : PS) (h : PowerSeries.constantCoeff a = 1) : PSˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [h]; exact isUnit_one)).unit

theorem tts_oneUnit_coe (a : PS) (h : PowerSeries.constantCoeff a = 1) :
    (tts_oneUnit a h : PS) = a := rfl

open SkewAreaInduction in
/-- The truncated coframes of a connected read, from the product and the split. -/
theorem tts_zero_head_trunc {gf gt : PSˣ} {α : Low} {r : ℕ} {E : BetaDiagram (r + 1)}
    {Q : Matrix Seat Seat PhysicalCoframeField} (P : ConnectedMarkedPole (w := w) E gf α Q)
    (hprod : PowerSeries.trunc (w + 1) (P.right * P.left) =
      PowerSeries.trunc (w + 1) ((gf : PS) * (gt : PS)))
    (hbranch : PowerSeries.trunc (w + 1) (P.output (w := w)) = PowerSeries.trunc (w + 1) 1 ∨
      PowerSeries.trunc (w + 1) (P.input (w := w)) =
        PowerSeries.trunc (w + 1) ((gf : PS) * (gt : PS))) :
    PowerSeries.trunc (w + 1) P.right = PowerSeries.trunc (w + 1) (gf : PS) ∧
      PowerSeries.trunc (w + 1) P.left = PowerSeries.trunc (w + 1) (gt : PS) := by
  have hl0 : PowerSeries.constantCoeff P.left = 1 := by
    apply (algebraMap Low PhysicalCoframeField).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using P.left_coeff (0 : Seat)
  let ul := tts_oneUnit P.left hl0
  rcases hbranch with hc | hrow
  · have ha : PowerSeries.trunc (w + 1) (gf : PS) = PowerSeries.trunc (w + 1) P.right :=
      trunc_unit_of_normalized (w + 1) P.right gf hc
    refine ⟨ha.symm, ?_⟩
    apply tts_trunc_cancel (w + 1) (u := gf)
    exact (tts_trunc_mul_congr (w + 1) ha P.left).trans hprod
  · have hrow' : PowerSeries.trunc (w + 1) (P.left * (gf : PS)) =
        PowerSeries.trunc (w + 1) ((gf : PS) * (gt : PS)) := hrow
    have hb : PowerSeries.trunc (w + 1) P.left = PowerSeries.trunc (w + 1) (gt : PS) := by
      apply tts_trunc_cancel (w + 1) (u := gf)
      rw [mul_comm (gf : PS) P.left]
      exact hrow'
    refine ⟨?_, hb⟩
    apply tts_trunc_cancel (w + 1) (u := ul)
    change PowerSeries.trunc (w + 1) (P.left * P.right) =
      PowerSeries.trunc (w + 1) (P.left * (gf : PS))
    rw [mul_comm P.left P.right]
    exact hprod.trans hrow'.symm

open SkewAreaInduction in
/-- **The coframes of an occupied head, from the product and the split.** -/
theorem tts_zero_head_coframes {D₀ D₁ : Diagram} (Af : OneTailActualCap D₀ w)
    (At : OneTailActualCap D₁ w) (α : Low) {r : ℕ} {E : BetaDiagram (r + 1)}
    {Q : Matrix Seat Seat PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := w) E (liveCapGaugeResidue α Af.lowerInverse Af.no_zero) α Q)
    (hprod : PowerSeries.trunc (w + 1) (P.right * P.left) =
      PowerSeries.trunc (w + 1) ((liveCapGaugeResidue α Af.lowerInverse Af.no_zero : PS) *
        (liveCapGaugeResidue α At.lowerInverse At.no_zero : PS)))
    (hbranch : PowerSeries.trunc (w + 1) (P.output (w := w)) = PowerSeries.trunc (w + 1) 1 ∨
      PowerSeries.trunc (w + 1) (P.input (w := w)) = PowerSeries.trunc (w + 1)
        ((liveCapGaugeResidue α Af.lowerInverse Af.no_zero : PS) *
          (liveCapGaugeResidue α At.lowerInverse At.no_zero : PS))) :
    liveCapCreationAtPole (algebraMap Low PhysicalCoframeField α)
        (Af.lowerInverse.map (algebraMap Low PhysicalCoframeField)) =
      (fun i : Seat => (physicalCoframe E).coeff i.val) ∧
    liveCapCreationAtPole (algebraMap Low PhysicalCoframeField α)
        (At.lowerInverse.map (algebraMap Low PhysicalCoframeField)) =
      (fun i : Seat => (physicalCoframe E.rotation).coeff i.val) := by
  obtain ⟨hA, hB⟩ := tts_zero_head_trunc P hprod hbranch
  have hcoef (x y : PS) (h : PowerSeries.trunc (w + 1) x = PowerSeries.trunc (w + 1) y)
      (i : Seat) : PowerSeries.coeff i.val x = PowerSeries.coeff i.val y := by
    have := congrArg (fun p : Polynomial Low => p.coeff i.val) h
    simpa only [PowerSeries.coeff_trunc, ite_eq_left i.isLt] using this
  constructor
  · funext i
    rw [← P.right_coeff i, hcoef _ _ hA i]
    exact (live_cap_residue_coeff α Af.lowerInverse Af.no_zero i).symm
  · funext i
    rw [← P.left_coeff i, hcoef _ _ hB i]
    exact (live_cap_residue_coeff α At.lowerInverse At.no_zero i).symm

end ZeroCoframes

end SkewRestorationBash
