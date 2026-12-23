/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionCombined.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionA1Rot
import SkewRestorationClock.Grid.FreeActionAt
import SkewRestorationClock.Grid.FreeActionAtRot

/-!
# `lem:free-action` for a free head `a = 1` or `a = t`: the combined statement

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, first sentence): "In either read, if `J_a` is free with `a = 1` or `a = t`, its
principal projection agrees on `R_0` with a native neutral projection."

`FreeHeadAction P p M a w` is that statement for the board `P` of the mate: for the slot data of the
cap table and every padded inverse `L₀` of the first neutral list, the principal head block at
`a p` of the mate's projection acts on `ker ρ` as `P_{L₀}`.

`lem_free_action` proves it on a chart source and any Schur mate, for a positive large component
`[A, B]` with `B - A = t p + w`, in the cases

* `t ≥ 2`, `a = 1`: `lem_free_action_a1(_rot)`;
* `t ≥ 2`, `a = t`: `lem_free_action_at(_rot)`;
* `t = 1` (`a = t = 1`): the hypothesis `hcell`, the one-cell case.

The mark of the chart or its half-turn has the windows of the mate: `hwin`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip SkewRestorationClock.Cell PowerSeries Matrix

/-- **The free head `a` of the mate acts on `R_0` as a native neutral projection.** -/
def FreeHeadAction {n : ℕ} (P : Profile n) (p M a w : ℕ) : Prop :=
  ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R₀ C₀ : Finset ℕ), IsBase cs s₀ t₀ R₀ C₀ ∧
    ∀ (L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
      (_ : IsPaddedInverse (mulMat w jtSeries) L₀
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)),
    ∀ x, rhoRow w (endGram P w M p) ⬝ᵥ x = 0 →
      projOpOf (Operators.blk (Prof.properPaddedInverse P) (a * p) (a * p) (w + 1)) jtSeries
        (unitU w (endBoardInit P w) jtSeries) *ᵥ x =
      projOpOf L₀ jtSeries (unitU w (endBoardInit P w) jtSeries) *ᵥ x

theorem FreeHeadAction.congr_width {n : ℕ} {P : Profile n} {p M a w w' : ℕ} (h : w' = w)
    (hP : FreeHeadAction P p M a w') : FreeHeadAction P p M a w := by
  subst h; exact hP

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 8000000

/-- **`lem:free-action`, first sentence, for `a ∈ {1, t}` on a chart source and any Schur mate.** -/
theorem lem_free_action {r p w M a : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ha : a = 1 ∨ a * p + w = B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hwin : WindowsAgree p χ.ω.E P₂.cells ∨
      (WindowsAgree p χ.ω.rotate.E P₂.cells ∧ WindowsAgree p χ.ω.E P₂.rotate.cells))
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l))
    (hcell : B - A = p + w → FreeHeadAction P₂ p M a w) :
    FreeHeadAction P₂ p M a w := by
  have hω : χ.ω.IsLegal := hχ.2.2.2
  obtain ⟨-, -, -, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
  -- the multiple `t` of the component
  obtain ⟨u, hu⟩ := hch
  have hxi : P₁.xi 0 = P₂.xi 0 := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    have a1 := P₁.xi_pos 0
    have a2 := P₂.xi_pos 0
    have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
    omega
  have hP := Cell.properDet_eq_of_schur_eq hS hxi
  obtain ⟨S, -, -⟩ := setting_of_component_of_chart ⟨hχ, hper⟩ hu hwid hS hP h0 hl
  obtain ⟨t, hst⟩ := exists_t_of_setting S hl hwp
  have ht1 : 1 ≤ t := by
    by_contra h
    have : t = 0 := by omega
    subst this
    omega
  rcases Nat.lt_or_ge 1 t with ht2 | ht2
  · -- `t ≥ 2`
    have ht2' : 2 * p + w ≤ B - A := by
      have : 2 * p ≤ t * p := Nat.mul_le_mul_right p ht2
      omega
    rcases ha with rfl | hat
    · rcases hwin with hw | ⟨hw, hr⟩
      · obtain ⟨EL, hELω, hact⟩ := lem_free_action_a1 hS hχ ⟨u, hu⟩ hper hwid hspD h0 hl ht2' hIH
          hw hfree
        exact FreeHeadAction.congr_width (by rw [hELω]; exact hwid) hact
      · obtain ⟨EL, hELω, hact⟩ := lem_free_action_a1_rot hS hχ ⟨u, hu⟩ hper hwid hspD h0 hl ht2'
          hIH hw hr hfree
        exact FreeHeadAction.congr_width (by rw [hELω]; exact hwid) hact
    · have ha2 : 2 ≤ a := by
        have : 2 * p ≤ a * p := by omega
        exact Nat.le_of_mul_le_mul_right this hp0
      rcases hwin with hw | ⟨hw, hr⟩
      · obtain ⟨EL, EY, ER, -, -, -, hELω, -, -, hact⟩ := lem_free_action_at hS hχ ⟨u, hu⟩ hper
          hwid hspD h0 hl hat ha2 hIH hw hfree
        exact FreeHeadAction.congr_width (by rw [hELω]; exact hwid) hact
      · obtain ⟨EL, EY, ER, -, -, -, hELω, -, -, hact⟩ := lem_free_action_at_rot hS hχ ⟨u, hu⟩
          hper hwid hspD h0 hl hat ha2 hIH hw hr hfree
        exact FreeHeadAction.congr_width (by rw [hELω]; exact hwid) hact
  · -- `t = 1`
    have ht : t = 1 := by omega
    subst ht
    exact hcell (by omega)

end SkewRestorationClock.Grid
