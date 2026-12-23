-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Core/CellCutFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/CellCutFinal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Core/CellCutFinal.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Core.TransportBridge
import SkewRibbonPeriod.CellCut.Saturation.Core.GapCount
import SkewRibbonPeriod.CellCut.Saturation.Core.ProfileChild
import SkewRibbonPeriod.CellCut.BoardMatrix
import SkewRibbonPeriod.CellCut.Saturation.Core.BridgeSaturation

/-!
# The full-unit integral cut theorem, assembled

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`).

Helpers for the assembly: the coefficients of the summed physical cuts are `m` times integers when
`V_L Q_C = m Q_0` with `Q_0` integral (`hdiv`), and the live window and its length from the vertex
count.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative

/-- The weighted derivation commutes with the board phase. -/
theorem weightDer_boardQ {s : ℕ} {L : ℕ} (X Y : Fin s → ℤ) :
    weightDer L (boardQ X Y) = (-1) ^ (s - 1) * weightDer L (boardDet X Y) := by
  unfold boardQ
  rw [Derivation.leibniz]
  have : weightDer L ((-1 : CompleteRing) ^ (s - 1)) = 0 := by
    have : ((-1 : CompleteRing) ^ (s - 1)) = (((-1 : ℤ) ^ (s - 1) : ℤ) : CompleteRing) := by
      push_cast; rfl
    rw [this, Derivation.map_intCast]
  rw [this]; simp

/-- **Integrality of the cut sum.**  If `V_L Q_C = m Q_0` with `Q_0` integral, every coefficient
of `∑_{t=1}^R N_t` is `m` times an integer. -/
theorem hdiv_of_weight {s : ℕ} {L R m : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ)
    (hY : ∀ j, 0 ≤ Y j) (hX : ∀ i, X i - L ≤ R) {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ X Y) = (m : ℚ) • Q₀) :
    ∀ e, ∃ z : ℤ, (∑ t ∈ Finset.Icc (1 : ℤ) R, physCut L X Y t).coeff e = (m : ℚ) * z := by
  intro e
  rw [← weightDer_boardDet_eq_sum_physCut hL X Y hY hX]
  obtain ⟨Pz, hPz⟩ := hQ₀
  have h1 : weightDer L (boardDet X Y) = (-1) ^ (s - 1) * ((m : ℚ) • Q₀) := by
    have h2 := weightDer_boardQ (L := L) X Y
    rw [hV] at h2
    have h3 : (-1 : CompleteRing) ^ (s - 1) * ((-1) ^ (s - 1) * weightDer L (boardDet X Y)) =
        weightDer L (boardDet X Y) := by
      rw [← mul_assoc, ← mul_pow]; simp
    rw [← h3, ← h2]
  rw [h1]
  have hc : Q₀.coeff e = (Pz.coeff e : ℚ) := by rw [← hPz]; simp [MvPolynomial.coeff_map]
  rcases neg_one_pow_eq_or CompleteRing (s - 1) with h | h
  · refine ⟨Pz.coeff e, ?_⟩
    rw [h, one_mul, MvPolynomial.coeff_smul, hc]; simp
  · refine ⟨-Pz.coeff e, ?_⟩
    rw [h, neg_one_mul, MvPolynomial.coeff_neg, MvPolynomial.coeff_smul, hc]; simp

open Classical in
/-- **`thm:cell-cut` modulo the unit-transport input.**  The conclusion of the full-unit integral cut
theorem for a gap-0/1 board in the frame `Y_last = 0`, `X_0 = L + d + 1`, with the unit-transport
input replaced by constancy of the cut degrees on the live window (`hconst`; this is where the
least-squared-cost coefficient `±1` and the divisibility `m ∣ ∑ N_t` enter).  The matching in the interior and at both strip endpoints, `f < g ≤ R`,
`g - f = m`, `hone` at `f = 0`, and the integrality of the cut sum are discharged. -/
theorem thm_cell_cut {m' : ℕ} {X Y : Fin (m' + 1) → ℤ} (hX : StrictAnti X)
    (hY : StrictAnti Y) (hr : ∀ i, Y i < X i)
    (hH : ∀ i j : Fin (m' + 1), j.val + 1 < i.val → X i < Y j)
    (hg : ∀ j k : Fin (m' + 1), k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d)
    (hY0 : Y ⟨m', Nat.lt_succ_self m'⟩ = 0)
    (hspan : X ⟨0, Nat.succ_pos m'⟩ - Y ⟨(m' + 1) - 1, by omega⟩ = L + d + 1)
    (hlast : m' + 1 = 1 → ∀ i : Fin (m' + 1), Y i + 2 ≤ X i)
    {m : ℕ} (hm : 0 < m) {α : ℤ} {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ X Y) = (m : ℚ) • Q₀)
    (hδ : hallDer L (boardQ X Y) = (α : ℚ) • Q₀)
    (hder : MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) Q₀ =
      (MvPolynomial.X 1 : CompleteRing) ^ (gapOne X Y).card)
    (hconst : ∀ t : ℤ, (endF (RetVal X Y (Nat.succ_pos m')) L : ℤ) < t →
      t ≤ (endG (RetVal X Y (Nat.succ_pos m')) d : ℤ) →
      (m' + 1) - (windowRows L X Y t).card =
        (m' + 1) - (windowRows L X Y ((endF (RetVal X Y (Nat.succ_pos m')) L : ℤ) + 1)).card)
    (hvars : ∀ k : ℕ+, (d + 1) < (k : ℕ) → MvPolynomial.degreeOf k Q₀ = 0)
    (r : ℕ) (hval1 : (MvPolynomial.X 1 : Lam) ^ r ∣ Q₀)
    (hval2 : ¬ (MvPolynomial.X 1 : Lam) ^ (r + 1) ∣ Q₀) :
    ∃ (n : ℕ) (J : SkewGluing.Profile n),
      Q₀ = (MvPolynomial.X 1 : Lam) ^ r * ((-1) ^ n * J.schur) ∧
      MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) ((-1) ^ n * J.schur) =
        (MvPolynomial.X 1 : Lam) ^ ((gapOne X Y).card - r) ∧ r ≤ (gapOne X Y).card ∧
      J.xi 0 - J.zeta (Fin.last n) = ((Nat.toPNat (d + 1) (by omega) : ℕ+) : ℕ) := by
  refine cell_cut_of_saturation hX hY hr hH hg hL hd hY0 hspan hlast hm hQ₀ hV hδ hder ?_
    hvars r hval1 hval2
  intro e hfe heg
  exact zeroEdge_transport (by omega) hX hr hH hconst
    (fun t => by have := Finset.card_le_univ (windowRows L X Y t); simpa using this) e hfe heg

end SkewRibbonPeriod
