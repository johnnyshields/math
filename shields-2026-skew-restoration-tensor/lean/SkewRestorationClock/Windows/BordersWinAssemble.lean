/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinAssemble.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinCells
import SkewRestorationClock.Windows.BordersWinChild
import SkewRestorationClock.Windows.AssemblyConcrete

/-!
# The windows of the large intervals from the inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Their first and last `p`-diagonal windows agree in order with those of `H`."

For a `Setting` the diagram of the large interval `k` is `Setting.cellOf k`: the whole mate `P₂` for
`k = 0` and the diagram `compProfile` of the component `[a k, e (k - 1)]` for `1 ≤ k ≤ r`.
`Setting.windowsAgree_of_inputs`: when the children have span `s ≥ p` and the mate has span at least
`p`, the equalities of the inputs below `p` (`InputsC`) give `WindowsAgree p (cellOf k) P₂.cells`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  PowerSeries

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- The diagram of the `k`-th large interval of the mate: `k = 0` is the whole mate. -/
noncomputable def cellOf : ℕ → Diagram
  | 0 => P₂.cells
  | i + 1 => if h : i < S.O₂.r then (compProfile (S.O₂.flags.comp i h)).cells else P₂.cells

theorem coeff_fwd_child {i : ℕ} (hi : i < S.O₂.r) {m : ℕ} (hm : m < p) :
    coeff m (S.fwd (i + 1)) =
      coeff m (unitU (Prof.span (compProfile (S.O₂.flags.comp i hi)))
        (Prof.properPaddedInverse (compProfile (S.O₂.flags.comp i hi))) jtSeries) := by
  unfold fwd
  rw [coeff_truncP, if_pos hm, if_neg (by omega : i + 1 ≠ 0), if_pos (by omega : i + 1 ≤ S.O₂.r),
    Nat.add_sub_cancel]
  exact congrArg (coeff m) (winFwd_child_eq S.O₂.flags hi (S.O₂.e_eq i hi))

theorem coeff_fwd_parent {m : ℕ} (hm : m < p) :
    coeff m (S.fwd 0) =
      coeff m (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) := by
  unfold fwd
  rw [coeff_truncP, if_pos hm, if_pos rfl]
  unfold winFwd
  rw [winInv_eq_proper_profile]

theorem coeff_turn_child {i : ℕ} (hi : i < S.O₂.r) {m : ℕ} (hm : m < p) :
    coeff m (S.turn (i + 1)) =
      coeff m (unitU (Prof.span (compProfile (S.O₂.flags.comp i hi)).rotate)
        (Prof.properPaddedInverse (compProfile (S.O₂.flags.comp i hi)).rotate) jtSeries) := by
  unfold turn
  rw [coeff_truncP, if_pos hm, if_neg (by omega : ¬ (i + 1 = S.O₂.r + 1)),
    if_pos (by omega : 1 ≤ i + 1 ∧ i + 1 ≤ S.O₂.r), Nat.add_sub_cancel]
  exact congrArg (coeff m) (winTurn_child_eq S.O₂.flags hi (S.O₂.e_eq i hi))

theorem coeff_turn_parent {m : ℕ} (hm : m < p) :
    coeff m (S.turn (S.O₂.r + 1)) =
      coeff m (unitU (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries) := by
  unfold turn
  rw [coeff_truncP, if_pos hm, if_pos rfl]
  unfold winTurn
  rw [winInv_eq_proper_profile]
  exact congrArg (coeff m) (Domino.unitU_rotate P₂).symm

/-- **The windows of the large intervals** from the equalities of the end inputs below `p`. -/
theorem windowsAgree_of_inputs (hps : p ≤ s) (hpP : p ≤ Prof.span P₂) (hI : S.InputsC) :
    ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells := by
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have h0 : S.cellOf 0 = P₂.cells := rfl
    rw [h0]
    exact ⟨⟨0, by rw [SkewGluing.translate_zero]⟩, ⟨0, by rw [SkewGluing.translate_zero]⟩⟩
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hi : i < S.O₂.r := by omega
    have hY : S.cellOf (i + 1) = (compProfile (S.O₂.flags.comp i hi)).cells := by
      simp only [cellOf, dif_pos hi]
    have hQ : p ≤ Prof.span (compProfile (S.O₂.flags.comp i hi)) := by
      rw [span_compProfile]
      have := S.O₂.e_eq i hi
      omega
    rw [hY]
    refine ⟨?_, ?_⟩
    · refine firstWindow_cells_of_coeffs _ _ hQ hpP (fun m hm => ?_)
      exact (S.coeff_fwd_child hi hm).symm.trans
        ((hI.1 (i + 1) hk m hm).trans (S.coeff_fwd_parent hm))
    · refine lastWindow_cells_of_coeffs _ _ hQ hpP (fun m hm => ?_)
      exact (S.coeff_turn_child hi hm).symm.trans
        ((hI.2 (i + 1) (by omega) (by omega) m hm).trans
          ((hI.2 (S.O₂.r + 1) (by omega) le_rfl m hm).symm.trans (S.coeff_turn_parent hm)))

end Setting

end SkewRestorationClock.Windows
