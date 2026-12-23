/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/BoardsEqual.lean (restored clock version)
import SkewRestorationClock.Ribbon.Letters
import SkewRestorationClock.Ribbon.Paired
import SkewRestorationClock.Operators.CornerBridge

/-!
# The paired common values for Schur-equal diagrams

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`, first assertion): "Ordinary equality gives common `G, W`
through the terminal degree, and common `P^+ + P^-`, `K^+ + K^-`."

For profiles `P_F`, `P_H` with equal Schur functions (connected diagrams with equal span) the proper
boards `L_F = properPaddedInverse P_F` and `L_H` (transported to the common span) have the same
terminal Schur complement `χ = s / ∂_{h_m} s` (`Operators.chi_eq_schur_div_pderiv`), and the
derivations `∂_{h_k}`, `∂_f` exist on `Frac Λ` (`Ribbon.Letters`).  So `Ribbon.common_G`,
`common_P_sum` and `common_K_sum` hold unconditionally.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries MvPolynomial

/-- The proper board of a profile of span `k`, with its selected seats. -/
theorem board_of_profile {r : ℕ} (P : SkewGluing.Profile (r + 1)) (L : ℕ+)
    (hL : (L : ℕ) = SkewGluing.span P.cells) (k : ℕ) (hk : Prof.span P = k) :
    ∃ C I : Finset (Fin (k + 1)),
      IsPaddedInverse (mulMat k jtSeries) (hk ▸ Prof.properPaddedInverse P) C I ∧
      (0 : Fin (k + 1)) ∉ C ∧ Fin.last k ∉ I ∧
      coeff k (valueV k (hk ▸ Prof.properPaddedInverse P) jtSeries) =
        algebraMap Lambda LambdaField P.schur /
          algebraMap Lambda LambdaField (pderiv L P.schur) := by
  subst hk
  exact ⟨_, _, Prof.isPaddedInverse_properPaddedInverse P, Prof.properPadded_zero_notMem P,
    Prof.properPadded_last_notMem P, chi_eq_schur_div_pderiv P L hL⟩

/-- **The paired common values of two Schur-equal profiles** (`lem:paired`).  With
`m = span P_F`, `L_F`, `L_H` the proper boards (the second transported along
`span P_H = span P_F`): `G`, `W`, `P^+ + P^-` and `K^+ + K^-` are common. -/
theorem common_values_of_schur_eq {r : ℕ} (PF PH : SkewGluing.Profile (r + 1))
    (hS : PF.schur = PH.schur) :
    ∃ hm : Prof.span PH = Prof.span PF,
      (∀ j, j ≤ Prof.span PF →
        coeff j (gOf (Prof.span PF) jtSeries (Prof.properPaddedInverse PF)) =
          coeff j (gOf (Prof.span PF) jtSeries (hm ▸ Prof.properPaddedInverse PH))) ∧
      projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries +
          projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries =
        projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries +
          projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries ∧
      kOp (Prof.properPaddedInverse PF)
          (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)
          (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) +
        kOp (antiT (Prof.properPaddedInverse PF))
          (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
          (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      kOp (hm ▸ Prof.properPaddedInverse PH)
          (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
          (unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) +
        kOp (antiT (hm ▸ Prof.properPaddedInverse PH))
          (unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
          (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) := by
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hm : Prof.span PH = Prof.span PF := by
    have h1 := Prof.span_cells (P := PF)
    have h2 := Prof.span_cells (P := PH)
    unfold Prof.span
    omega
  have hpos : 0 < SkewGluing.span PF.cells := by
    have := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hpos⟩ with hLdef
  obtain ⟨CF, IF, hF, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PF) rfl
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PF) hm
  have hχ : coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff (Prof.span PF) (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) := by
    rw [hχF, hχH, hS]
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hder := exists_letter_derivation (Prof.span PF)
  have hvar := exists_variation (Prof.span PF)
  refine ⟨hm, common_G hF hH hlF hlH hH0 hχ hder, ?_, ?_⟩
  · exact common_P_sum hF hH h0F h0H hlF hlH hH0 hχ hder hvar
  · exact common_K_sum hF hH h0F h0H hlF hlH hH0 hχ hder hvar

end SkewRestorationClock.Ribbon
