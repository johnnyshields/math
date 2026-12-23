/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2NeutralBoard.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Compensation.Comp2Caps
import SkewRestorationClock.Operators.UniqueEndGauge

/-!
# The neutral head is a padded-inverse board under the actual gauges

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`): "Its projection is then the corresponding neutral projection with the actual
low gauges, by `lem:windows`."

`gauged_eq_projOpOf`: for series `U`, `Uloc` of nonzero constant term that agree through degree `w`,
`M_{1/U} L M_{H U} = projOpOf L H Uloc` on `Fin (w + 1)`.  `NeutralIsCapBoard N LB CB IB U` says that
the neutral head `N` is `M_{1/U} LB M_{H U}` for a padded inverse `LB` of `M_H` on the selection
`(CB, IB)` (the lists of the neutral head of `eq:cap-table`) and the gauge `U` of the strip;
`projOp_head` and `HeadBoard.ofWindow` give this for the head block of the strip's projection.
`initialCap_of_neutralIsCapBoard`: if the strip's gauge agrees through degree `w` with that of the
initial head board `LA` (the actual low gauges) and the selections satisfy the inclusions of
`lem:include`, the neutral head agrees with the initial head off the first row.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

theorem gauged_eq_projOpOf {K : Type*} [Field K] {w : ℕ} (L : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (H U Uloc : K⟦X⟧) (hU : ∀ n ≤ w, coeff n U = coeff n Uloc) (hU0 : constantCoeff U ≠ 0) :
    mulMat w U⁻¹ * L * mulMat w (H * U) = projOpOf L H Uloc := by
  unfold projOpOf
  have e1 : mulMat w U⁻¹ = mulMat w Uloc⁻¹ := mulMat_congr (inv_coeff_congr hU hU0)
  have e2 : mulMat w (H * U) = mulMat w (H * Uloc) := mulMat_congr fun n hn =>
    coeff_mul_congr (B := w + 1) (fun _ _ => rfl) (fun k hk => hU k (by omega)) (by omega)
  rw [e1, e2]

/-- The neutral head is the gauged head of the padded inverse `LB` under the gauge `U`. -/
def NeutralIsCapBoard {K : Type*} [Field K] {w : ℕ} (H : K⟦X⟧) (N LB : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (CB IB : Finset (Fin (w + 1))) (U : K⟦X⟧) : Prop :=
  IsPaddedInverse (mulMat w H) LB CB IB ∧ N = mulMat w U⁻¹ * LB * mulMat w (H * U)

/-- **The neutral head agrees with the initial head off the first row.** -/
theorem initialCap_of_neutralIsCapBoard {K : Type*} [Field K] {w : ℕ} {H U : K⟦X⟧}
    {N LA LB : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {CA IA CB IB : Finset (Fin (w + 1))}
    (hN : NeutralIsCapBoard H N LB CB IB U) (hA : IsPaddedInverse (mulMat w H) LA CA IA)
    (hI : IA ⊆ IB) (hC : CB ⊆ insert 0 CA) (h0 : 0 ∉ CA)
    (hgauge : ∀ n ≤ w, coeff n U = coeff n (unitU w LA H)) :
    InitialCap (projOpOf LA H (unitU w LA H)) N := by
  have hU0 : constantCoeff U ≠ 0 := by
    have := hgauge 0 (Nat.zero_le _)
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_unitU _ _ (hA.row_eq_zero 0 h0)] at this
    rw [this]; exact one_ne_zero
  obtain ⟨hB, rfl⟩ := hN
  rw [gauged_eq_projOpOf LB H U _ hgauge hU0]
  exact initialCap_of_include hA hB hI hC h0

/-- **The head block of a cut board is a `NeutralIsCapBoard`** (`projOp_head`, `HeadBoard.ofWindow`):
the head of the projection at a window with cuts at its ends is the gauged head of the window board, with
the board's own gauge `U = unitU m L jtSeries`. -/
theorem neutralIsCapBoard_of_window {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C) {a w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) :
    NeutralIsCapBoard jtSeries (Operators.blk (projOp m L jtSeries) a a (w + 1))
      (HeadBoard.ofWindow he hweak hL hw hc1 hc2).L (HeadBoard.ofWindow he hweak hL hw hc1 hc2).C
      (HeadBoard.ofWindow he hweak hL hw hc1 hc2).I (unitU m L jtSeries) :=
  ⟨(HeadBoard.ofWindow he hweak hL hw hc1 hc2).hL, projOp_head he hweak hL h0 hw hc1 hc2⟩

end SkewRestorationClock.Compensation
