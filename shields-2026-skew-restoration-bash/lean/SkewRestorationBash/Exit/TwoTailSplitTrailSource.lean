/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitTrailMate

/-!
# The two reference residues at the trailing end block agree

At the trailing end block of a source whose two end components have the same monic, the forward
and the turned reading have the same residue tensor.  Each reading's cap gauge at the root is the
right coframe of its leading board, and the leading board of the turned reading is the half-turn
of the trailing board of the forward reading, and conversely; the product of the two coframes of
every board is the same series.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

section TrailSource

variable {B : ℕ}
local notation "Low" => markedCapLowerField B
local notation "PS" => PowerSeries Low

/-- A pole's output is normalized. -/
theorem tts_output_const {r : ℕ} {D : BetaDiagram (r + 1)} {g : PSˣ} {α : Low}
    {A : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := B) D g α A)
    (hg : PowerSeries.constantCoeff (g : PS) = 1) :
    PowerSeries.constantCoeff (P.output (w := B)) = 1 := by
  have h := tts_column_unit P hg
  simpa only [coframeColumn, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    using h

/-- A pole's input is normalized. -/
theorem tts_input_const {r : ℕ} {D : BetaDiagram (r + 1)} {g : PSˣ} {α : Low}
    {A : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := B) D g α A)
    (hg : PowerSeries.constantCoeff (g : PS) = 1) :
    PowerSeries.constantCoeff (P.input (w := B)) = 1 := by
  have h := tts_row_unit P hg
  simpa only [coframeRow, Fin.rev_last, coframeColumn, Fin.val_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] using h

/-- The residue tensor depends on its two series only through degree `B`. -/
theorem tts_coframeTensor_congr {u u' v v' : PS}
    (hu : PowerSeries.trunc (B + 1) u = PowerSeries.trunc (B + 1) u')
    (hv : PowerSeries.trunc (B + 1) v = PowerSeries.trunc (B + 1) v') :
    coframeTensor B u v = coframeTensor B u' v' := by
  have key : ∀ {x y : PS}, PowerSeries.trunc (B + 1) x = PowerSeries.trunc (B + 1) y →
      ∀ k : ℕ, k < B + 1 → PowerSeries.coeff k x = PowerSeries.coeff k y := by
    intro x y h k hk
    have := congrArg (fun p : Polynomial Low => p.coeff k) h
    simpa only [PowerSeries.coeff_trunc, ite_eq_left hk] using this
  ext i j
  simp only [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow]
  rw [key hu i.val i.isLt, key hv j.rev.val j.rev.isLt]

/-- **The two reference residues at the trailing block agree.**  `A₁`, `A₂` are the leading poles
of the forward and the turned reading and `B₁`, `B₂` their trailing poles, against the cap gauges
`gF`, `gT`. -/
theorem tts_source_tensor_eq {r₁ r₂ s₁ s₂ : ℕ} {E₁ : BetaDiagram (r₁ + 1)}
    {E₂ : BetaDiagram (r₂ + 1)} {F₁ : BetaDiagram (s₁ + 1)} {F₂ : BetaDiagram (s₂ + 1)}
    {gF gT : PSˣ} {α : Low}
    {M₁ M₂ N₁ N₂ : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField}
    (A₁ : ConnectedMarkedPole (w := B) E₁ gF α M₁) (A₂ : ConnectedMarkedPole (w := B) E₂ gT α M₂)
    (B₁ : ConnectedMarkedPole (w := B) F₁ gF α N₁)
    (B₂ : ConnectedMarkedPole (w := B) F₂ gT α N₂)
    (hgF : PowerSeries.constantCoeff (gF : PS) = 1)
    (hF : PowerSeries.trunc (B + 1) (gF : PS) = PowerSeries.trunc (B + 1) A₁.right)
    (hT : PowerSeries.trunc (B + 1) (gT : PS) = PowerSeries.trunc (B + 1) A₂.right)
    (c₁ : PowerSeries.trunc (B + 1) A₂.right = PowerSeries.trunc (B + 1) B₁.left)
    (c₂ : PowerSeries.trunc (B + 1) B₂.right = PowerSeries.trunc (B + 1) A₁.left)
    (ρ : PS)
    (pA : PowerSeries.trunc (B + 1) (A₁.right * A₁.left) = PowerSeries.trunc (B + 1) ρ)
    (p₁ : PowerSeries.trunc (B + 1) (B₁.right * B₁.left) = PowerSeries.trunc (B + 1) ρ)
    (p₂ : PowerSeries.trunc (B + 1) (B₂.right * B₂.left) = PowerSeries.trunc (B + 1) ρ) :
    B₁.tensor = B₂.tensor := by
  have hmul : ∀ {x x' : PS}, PowerSeries.trunc (B + 1) x = PowerSeries.trunc (B + 1) x' →
      ∀ y : PS, PowerSeries.trunc (B + 1) (x * y) = PowerSeries.trunc (B + 1) (x' * y) :=
    fun h y => tts_trunc_mul_congr (B + 1) h y
  have hmulr : ∀ {x x' : PS}, PowerSeries.trunc (B + 1) x = PowerSeries.trunc (B + 1) x' →
      ∀ y : PS, PowerSeries.trunc (B + 1) (y * x) = PowerSeries.trunc (B + 1) (y * x') := by
    intro x x' h y
    rw [mul_comm y x, mul_comm y x']
    exact hmul h y
  -- cross products
  have s₁ : PowerSeries.trunc (B + 1) ((gT : PS) * B₁.right) =
      PowerSeries.trunc (B + 1) ((gF : PS) * B₂.right) := by
    have e1 : PowerSeries.trunc (B + 1) ((gT : PS) * B₁.right) =
        PowerSeries.trunc (B + 1) ρ := by
      calc _ = PowerSeries.trunc (B + 1) (A₂.right * B₁.right) := hmul hT _
        _ = PowerSeries.trunc (B + 1) (B₁.left * B₁.right) := hmul c₁ _
        _ = PowerSeries.trunc (B + 1) (B₁.right * B₁.left) := by rw [mul_comm]
        _ = _ := p₁
    have e2 : PowerSeries.trunc (B + 1) ((gF : PS) * B₂.right) =
        PowerSeries.trunc (B + 1) ρ := by
      calc _ = PowerSeries.trunc (B + 1) (A₁.right * B₂.right) := hmul hF _
        _ = PowerSeries.trunc (B + 1) (A₁.right * A₁.left) := hmulr c₂ _
        _ = _ := pA
    exact e1.trans e2.symm
  have s₂ : PowerSeries.trunc (B + 1) (B₁.output (w := B)) =
      PowerSeries.trunc (B + 1) (B₂.output (w := B)) := by
    have hu : IsUnit ((gF : PS) * (gT : PS)) :=
      (Units.isUnit gF).mul (Units.isUnit gT)
    have e1 : ((gF : PS) * (gT : PS)) * B₁.output (w := B) = (gT : PS) * B₁.right := by
      have := Units.mul_inv gF
      calc _ = ((gF : PS) * (↑gF⁻¹ : PS)) * ((gT : PS) * B₁.right) := by
            simp only [ConnectedMarkedPole.output]; ring
        _ = _ := by rw [this, one_mul]
    have e2 : ((gF : PS) * (gT : PS)) * B₂.output (w := B) = (gF : PS) * B₂.right := by
      have := Units.mul_inv gT
      calc _ = ((gT : PS) * (↑gT⁻¹ : PS)) * ((gF : PS) * B₂.right) := by
            simp only [ConnectedMarkedPole.output]; ring
        _ = _ := by rw [this, one_mul]
    exact trunc_eq_of_trunc_mul_eq_of_isUnit (B + 1) hu rfl (by rw [e1, e2]; exact s₁)
  have s₃ : PowerSeries.trunc (B + 1) (B₁.input (w := B)) =
      PowerSeries.trunc (B + 1) (B₂.input (w := B)) := by
    have hu : IsUnit (B₁.output (w := B)) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [tts_output_const B₁ hgF]; exact isUnit_one)
    refine trunc_eq_of_trunc_mul_eq_of_isUnit (B + 1) hu s₂ ?_
    rw [tts_output_mul_input, tts_output_mul_input]
    exact p₁.trans p₂.symm
  exact tts_coframeTensor_congr s₂ s₃

end TrailSource

end SkewRestorationBash
