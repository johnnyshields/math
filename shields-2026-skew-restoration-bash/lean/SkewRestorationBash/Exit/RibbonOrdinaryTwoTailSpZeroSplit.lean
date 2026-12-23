/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryConnectedHeadResidues
import SkewRestorationBash.RankOnePolarization
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpHeadRead
import SkewRestorationBash.Exit.LiveCapPin

/-!
# The two connected heads of a double-zero pin share a coframe with the cap

At a pin where both mate heads are occupied at the root of the spanning zero board, the residue of
the sum of the two heads is twice the common source tensor with first column the first basis
vector.  The two normalized rank-one residues of the connected reads then have either both columns
equal to that column, which says that both right coframes are the cap gauges through degree
\(w\), or both rows equal to that row.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe
open SkewAreaInduction (PhysicalCoframeField physicalCoframe_coeff_zero)

section ZeroSplit

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low

theorem tts_column_unit {r : ℕ} {D : BetaDiagram (r + 1)} {g : PSˣ} {α : Low}
    {A : Matrix Seat Seat PhysicalCoframeField} (P : ConnectedMarkedPole (w := w) D g α A)
    (hg : PowerSeries.constantCoeff (g : PS) = 1) :
    coframeColumn (R := Low) w (P.output (w := w)) 0 = 1 := by
  have hr : PowerSeries.constantCoeff P.right = 1 := by
    apply (algebraMap (markedCapLowerField w) PhysicalCoframeField).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using P.right_coeff (0 : Seat)
  have hi : PowerSeries.constantCoeff (↑g⁻¹ : PS) = 1 := by
    simpa only [map_mul, hg, mul_one, map_one] using
      congrArg (fun p : PS => PowerSeries.constantCoeff p) (Units.inv_mul g)
  simp only [coframeColumn, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ConnectedMarkedPole.output, map_mul, hi, hr, mul_one]

theorem tts_row_unit {r : ℕ} {D : BetaDiagram (r + 1)} {g : PSˣ} {α : Low}
    {A : Matrix Seat Seat PhysicalCoframeField} (P : ConnectedMarkedPole (w := w) D g α A)
    (hg : PowerSeries.constantCoeff (g : PS) = 1) :
    coframeRow (R := Low) w (P.input (w := w)) (Fin.last w) = 1 := by
  have hl : PowerSeries.constantCoeff P.left = 1 := by
    apply (algebraMap (markedCapLowerField w) PhysicalCoframeField).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using P.left_coeff (0 : Seat)
  simp only [coframeRow, Fin.rev_last, coframeColumn, Fin.val_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, ConnectedMarkedPole.input, map_mul, hl, hg,
    mul_one]

theorem tts_trunc_of_column_eq {a b : PS} (h : coframeColumn w a = coframeColumn w b) :
    PowerSeries.trunc (w + 1) a = PowerSeries.trunc (w + 1) b := by
  apply Polynomial.ext
  intro i
  by_cases hi : i < w + 1
  · exact (by simpa only [PowerSeries.coeff_trunc, ite_eq_left hi, coframeColumn]
      using congrFun h (⟨i, hi⟩ : Seat))
  · simp only [PowerSeries.coeff_trunc, ite_eq_right hi]

theorem tts_trunc_of_row_eq {a b : PS} (h : coframeRow w a = coframeRow w b) :
    PowerSeries.trunc (w + 1) a = PowerSeries.trunc (w + 1) b := by
  apply tts_trunc_of_column_eq
  funext i
  simpa only [coframeRow, Fin.rev_rev] using congrFun h i.rev

/-- **The split of the doubled residue.**  If the residue of the sum of two connected heads is
twice `coframeTensor w 1 ρ` with `ρ` normalized, then either both normalized columns are the unit
series through degree `w`, or both normalized rows are `ρ` through degree `w`. -/
theorem tts_zero_pin_split (hw : 0 < w) {r₀ r₁ : ℕ} {D₀ : BetaDiagram (r₀ + 1)}
    {D₁ : BetaDiagram (r₁ + 1)} {g₀ g₁ : PSˣ} {α : Low}
    (hg₀ : PowerSeries.constantCoeff (g₀ : PS) = 1) (hg₁ : PowerSeries.constantCoeff (g₁ : PS) = 1)
    {A₀ A₁ : Matrix Seat Seat PhysicalCoframeField}
    (P₀ : ConnectedMarkedPole (w := w) D₀ g₀ α A₀) (P₁ : ConnectedMarkedPole (w := w) D₁ g₁ α A₁)
    (ρ : PS) (hρ : PowerSeries.constantCoeff ρ = 1)
    (hsum : HasClearedLiveMatrix (markedCapRawEval w) α (A₀ + A₁)
      (-(2 • coframeTensor w (1 : PS) ρ))) :
    (PowerSeries.trunc (w + 1) (P₀.output (w := w)) = PowerSeries.trunc (w + 1) 1 ∧
      PowerSeries.trunc (w + 1) (P₁.output (w := w)) = PowerSeries.trunc (w + 1) 1) ∨
    (PowerSeries.trunc (w + 1) (P₀.input (w := w)) = PowerSeries.trunc (w + 1) ρ ∧
      PowerSeries.trunc (w + 1) (P₁.input (w := w)) = PowerSeries.trunc (w + 1) ρ) := by
  have hT := cleared_live_matrix_unique (markedCapRawEval w) (marked_cap_raw_eval_injective hw) α
    (cleared_live_matrix_add (markedCapRawEval w) α P₀.residue P₁.residue) hsum
  have he : P₀.tensor + P₁.tensor = 2 • coframeTensor w (1 : PS) ρ := by
    rw [← neg_add] at hT
    exact neg_injective hT
  have hu : coframeColumn (R := Low) w (1 : PS) 0 = 1 := by
    simp [coframeColumn, PowerSeries.coeff_one]
  have hv : coframeRow (R := Low) w ρ (Fin.last w) = 1 := by
    simp only [coframeRow, Fin.rev_last, coframeColumn, Fin.val_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hρ]
  rcases normalized_tensor_pair_eq_two (0 : Seat) (Fin.last w)
    (tts_column_unit P₀ hg₀) (tts_column_unit P₁ hg₁) hu
    (tts_row_unit P₀ hg₀) (tts_row_unit P₁ hg₁) hv (by norm_num) he with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact Or.inl ⟨tts_trunc_of_column_eq hA, tts_trunc_of_column_eq hB⟩
  · exact Or.inr ⟨tts_trunc_of_row_eq hA, tts_trunc_of_row_eq hB⟩

open SkewGluing in
/-- **A connected read whose normalized column is the unit series has the cap creation column as
coframe.**  The gauge of the read is that of the actual cap `A` at the root `α`. -/
theorem tts_creation_of_column {D : Diagram} {r : ℕ} {E : BetaDiagram (r + 1)}
    (A : OneTailActualCap D w) (α : Low) {Q : Matrix Seat Seat PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := w) E (liveCapGaugeResidue α A.lowerInverse A.no_zero) α Q)
    (h : PowerSeries.trunc (w + 1) (P.output (w := w)) = PowerSeries.trunc (w + 1) 1) :
    liveCapCreationAtPole (algebraMap Low PhysicalCoframeField α)
        (A.lowerInverse.map (algebraMap Low PhysicalCoframeField)) =
      fun i : Seat => (SkewAreaInduction.physicalCoframe E).coeff i.val := by
  funext i
  have ht := trunc_unit_of_normalized (w + 1) P.right
    (liveCapGaugeResidue α A.lowerInverse A.no_zero) h
  have hc : PowerSeries.coeff i.val (liveCapGaugeResidue α A.lowerInverse A.no_zero : PS) =
      PowerSeries.coeff i.val P.right := by
    have := congrArg (fun p : Polynomial Low => p.coeff i.val) ht
    simpa only [PowerSeries.coeff_trunc, ite_eq_left i.isLt] using this
  rw [← P.right_coeff i, ← hc]
  exact (live_cap_residue_coeff α A.lowerInverse A.no_zero i).symm

end ZeroSplit

end SkewRestorationBash
