-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/CreationGates.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/CreationGates.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/CreationGates.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Contraction.Contract

/-!
# The creation zero and integrality of the contracted current

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), `eq:ribbon-vertex-gates`.

Let `Q` have no contracted layer below `c + 1` (`ψ_d Q = 0` for `d ≤ c`), and let the two whole
currents be `V_L Q = m Q₀` and `δ_L Q = α Q₀` with `m ≠ 0` and `Q₀` integral.  At the minimum layer
the contraction identities `eq:cut-creation` give the creation zero
`∂_{H_{L-1}} ψ_{c+1} Q = 0` and `W := (V_L^H + δ_L^H) ψ_{c+1} Q = m ψ_{c+1} Q₀`, so `W / m` has
integer coefficients.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative MvPolynomial Polynomial

/-- A polynomial of the complete-generator ring with integer coefficients. -/
def IsInt (P : CompleteRing) : Prop :=
  ∃ Pz : MvPolynomial ℕ+ ℤ, MvPolynomial.map (Int.castRingHom ℚ) Pz = P

theorem IsInt.add {P Q : CompleteRing} (hP : IsInt P) (hQ : IsInt Q) : IsInt (P + Q) := by
  obtain ⟨p, rfl⟩ := hP
  obtain ⟨q, rfl⟩ := hQ
  exact ⟨p + q, map_add _ _ _⟩

theorem IsInt.mul {P Q : CompleteRing} (hP : IsInt P) (hQ : IsInt Q) : IsInt (P * Q) := by
  obtain ⟨p, rfl⟩ := hP
  obtain ⟨q, rfl⟩ := hQ
  exact ⟨p * q, map_mul _ _ _⟩

theorem IsInt.zero : IsInt (0 : CompleteRing) := ⟨0, map_zero _⟩

theorem isInt_complete (a : ℤ) : IsInt (complete a) := by
  exact ⟨Base.complete a, rfl⟩

theorem psi_map_int (Pz : MvPolynomial ℕ+ ℤ) (d : ℕ) :
    IsInt (psi d (MvPolynomial.map (Int.castRingHom ℚ) Pz)) := by
  induction Pz using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [MvPolynomial.map_C]
    unfold psi
    have e : (MvPolynomial.C ((Int.castRingHom ℚ) a) : CompleteRing) = MvPolynomial.C (a : ℚ) := by
      simp
    rw [e, contr_C, Polynomial.coeff_C]
    split_ifs
    · exact ⟨MvPolynomial.C a, by simp⟩
    · exact IsInt.zero
  | add p q hp hq =>
    rw [map_add]
    unfold psi at hp hq ⊢
    rw [map_add, Polynomial.coeff_add]
    exact (hp d).add (hq d)
  | mul_X p k hp =>
    rw [map_mul, MvPolynomial.map_X]
    unfold psi at hp ⊢
    rw [map_mul, contr_X]
    have e : contr (MvPolynomial.map (Int.castRingHom ℚ) p) *
        (Polynomial.X * Polynomial.C (complete ((k : ℤ) - 1))) =
        (contr (MvPolynomial.map (Int.castRingHom ℚ) p) *
          Polynomial.C (complete ((k : ℤ) - 1))) * Polynomial.X := by ring
    rw [e]
    cases d with
    | zero => rw [Polynomial.coeff_mul_X_zero]; exact IsInt.zero
    | succ d =>
      rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      exact (hp d).mul (isInt_complete _)

theorem psi_smul (d : ℕ) (a : ℚ) (P : CompleteRing) : psi d (a • P) = a • psi d P := by
  unfold psi
  rw [map_smul, Polynomial.coeff_smul]

theorem psi_isInt {P : CompleteRing} (hP : IsInt P) (d : ℕ) : IsInt (psi d P) := by
  obtain ⟨Pz, rfl⟩ := hP
  exact psi_map_int Pz d

/-- **Creation zero and integrality at the minimum layer** (`eq:ribbon-vertex-gates`). -/
theorem creation_gates {L : ℕ} (hL : 2 ≤ L) {Q Q₀ : CompleteRing} {c : ℕ} {m α : ℤ}
    (hm : m ≠ 0) (hlow : ∀ d ≤ c, psi d Q = 0) (hQ₀ : IsInt Q₀)
    (hV : weightDer L Q = (m : ℚ) • Q₀) (hδ : hallDer L Q = (α : ℚ) • Q₀) :
    MvPolynomial.pderiv (Nat.toPNat (L - 1) (by omega)) (psi (c + 1) Q) = 0 ∧
      ∃ W' : CompleteRing, IsInt W' ∧
        (weightDer L + hallDer L) (psi (c + 1) Q) = (m : ℚ) • W' := by
  have hc : psi c Q = 0 := hlow c le_rfl
  have h1 : psi c (weightDer L Q) = 0 := by
    rw [psi_weightDer (by omega), hc, map_zero]
  rw [hV, psi_smul] at h1
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hQc : psi c Q₀ = 0 := by
    rcases smul_eq_zero.mp h1 with h | h
    · exact absurd h hm'
    · exact h
  refine ⟨?_, psi (c + 1) Q₀, psi_isInt hQ₀ _, ?_⟩
  · have h2 := psi_hallDer hL c Q
    rw [hδ, psi_smul, hQc, hc, smul_zero, map_zero, zero_add] at h2
    exact h2.symm
  · rw [← psi_weightDer (by omega), hV, psi_smul]

end SkewRibbonPeriod
