-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/Contract.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/Contract.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/Contract.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Operators
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Unit contraction of the complete-generator ring

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the contraction `ψ_d` and the whole contraction
identities `eq:cut-creation`.

The substitution `h_i = t H_{i-1}` for `i > 0`, `h_0 = 1` is the algebra map `contr` into
`CompleteRing[t]` (the `H`-variables are the generators of a second copy of the ring).  For a
polynomial of ordinary degree `d` the coefficient `ψ_d` of `t^d` is the paper's `ψ_d`.  Both
identities of `eq:cut-creation` hold for every polynomial.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative MvPolynomial Polynomial

/-- The derivation on `A[X]` acting on each coefficient. -/
noncomputable def liftDer (D : Derivation ℚ CompleteRing CompleteRing) :
    Derivation ℚ (Polynomial CompleteRing) (Polynomial CompleteRing) :=
  PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs

set_option backward.defeqAttrib.useBackward true in
theorem liftDer_coeff (D : Derivation ℚ CompleteRing CompleteRing) (p : Polynomial CompleteRing)
    (i : ℕ) : (liftDer D p).coeff i = D (p.coeff i) := rfl

theorem liftDer_X (D : Derivation ℚ CompleteRing CompleteRing) :
    liftDer D (Polynomial.X : Polynomial CompleteRing) = 0 := by
  ext i
  rw [liftDer_coeff, Polynomial.coeff_X]
  split_ifs <;> simp

theorem liftDer_C (D : Derivation ℚ CompleteRing CompleteRing) (a : CompleteRing) :
    liftDer D (Polynomial.C a) = Polynomial.C (D a) := by
  ext i
  rw [liftDer_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

/-- The substitution `h_i ↦ t H_{i-1}`, with `h_0 = 1`. -/
noncomputable def contr : CompleteRing →ₐ[ℚ] Polynomial CompleteRing :=
  MvPolynomial.aeval fun k : ℕ+ => Polynomial.X * Polynomial.C (complete ((k : ℤ) - 1))

/-- The contraction `ψ_d`: the coefficient of `t^d` in the substitution. -/
noncomputable def psi (d : ℕ) (P : CompleteRing) : CompleteRing := (contr P).coeff d

theorem contr_complete (a : ℤ) :
    contr (complete a) =
      Polynomial.X * Polynomial.C (complete (a - 1)) + if a = 0 then 1 else 0 := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [complete_of_neg h, complete_of_neg (by omega : a - 1 < 0)]; simp [h.ne]
  · simp [complete_zero]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
    have hn : 0 < n := by omega
    have : complete (n : ℤ) = X (Nat.toPNat n hn) := complete_nat (Nat.toPNat n hn)
    rw [this]
    rw [ite_eq_right (by omega : (n : ℤ) ≠ 0), add_zero, contr, MvPolynomial.aeval_X]
    simp [Nat.toPNat]

theorem contr_C (a : ℚ) : contr (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
  simp [contr]

/-- Both sides of a derivation identity through `contr` hold once they hold on generators. -/
theorem contr_deriv_ext (D1 D3 : Derivation ℚ CompleteRing CompleteRing)
    (D2 : Derivation ℚ (Polynomial CompleteRing) (Polynomial CompleteRing))
    (h : ∀ k : ℕ+, contr (D1 (X k)) = D2 (contr (X k)) + contr (D3 (X k))) (P : CompleteRing) :
    contr (D1 P) = D2 (contr P) + contr (D3 P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : (MvPolynomial.C a : CompleteRing) = algebraMap ℚ CompleteRing a := rfl
    rw [e, Derivation.map_algebraMap, Derivation.map_algebraMap, AlgHom.commutes,
      Derivation.map_algebraMap]
    simp
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, map_add, map_add, hp, hq]; ring
  | mul_X p k hp =>
    have hk := h k
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at hp hk ⊢
    rw [hp, hk]
    ring

/-- `contr` intertwines the weighted derivation with `V_L + δ_L` on the `H`-side. -/
theorem contr_weightDer {L : ℕ} (hL : 1 ≤ L) (P : CompleteRing) :
    contr (weightDer L P) = liftDer (weightDer L + hallDer L) (contr P) := by
  have := contr_deriv_ext (weightDer L) 0 (liftDer (weightDer L + hallDer L)) ?_ P
  · simpa using this
  intro k
  have hk : (X k : CompleteRing) = complete (k : ℤ) := (complete_nat k).symm ▸ rfl
  have hc : contr (X k) = Polynomial.X * Polynomial.C (complete ((k : ℤ) - 1)) := by
    rw [contr, MvPolynomial.aeval_X]
  rw [hc, hk, weightDer_complete hL]
  simp only [Derivation.leibniz, liftDer_X, liftDer_C, smul_eq_mul,
    Derivation.add_apply, weightDer_complete hL, hallDer_complete hL]
  rw [map_smul, contr_complete]
  have e : (k : ℤ) - 1 - L = ((k : ℤ) - L) - 1 := by ring
  rw [e]
  by_cases h0 : (k : ℤ) - L = 0
  · rw [h0]; simp
  · rw [ite_eq_right h0, add_zero]
    simp only [Derivation.zero_apply, map_zero, mul_zero, add_zero]
    generalize (k : ℤ) - L = m at *
    have e2 : (((m - 1 : ℤ) : ℚ)) • complete (m - 1) + complete (m - 1) =
        ((m : ℤ) : ℚ) • complete (m - 1) := by
      push_cast; rw [sub_smul, one_smul, sub_add_cancel]
    rw [e2, ← Polynomial.smul_C, mul_smul_comm]

theorem complete_toPNat (n : ℕ) (hn : 0 < n) :
    complete (n : ℤ) = X (Nat.toPNat n hn) := complete_nat (Nat.toPNat n hn)

theorem contr_X (k : ℕ+) :
    contr (X k) = Polynomial.X * Polynomial.C (complete ((k : ℤ) - 1)) := by
  rw [contr, MvPolynomial.aeval_X]

/-- The Hall derivation `δ_L` on the `H`-side, with the creation term from `h_L`. -/
theorem contr_hallDer {L : ℕ} (hL : 1 ≤ L) (P : CompleteRing) :
    contr (hallDer L P) = liftDer (hallDer L) (contr P) +
      contr (MvPolynomial.pderiv (Nat.toPNat L hL) P) := by
  refine contr_deriv_ext (hallDer L) (MvPolynomial.pderiv (Nat.toPNat L hL)) _ ?_ P
  intro k
  rw [contr_X, hallDer_X, Derivation.leibniz, liftDer_X, liftDer_C, hallDer_complete hL,
    MvPolynomial.pderiv_X, contr_complete]
  simp only [smul_eq_mul, Derivation.leibniz]
  by_cases h : (k : ℤ) = L
  · have hk : k = Nat.toPNat L hL := by
      apply PNat.eq; simp [Nat.toPNat]; omega
    subst hk
    simp [Pi.single_eq_same, contr_complete, complete_zero]
    rw [h, sub_self, if_pos rfl, show (L : ℤ) - 1 - L = 0 - 1 by ring]
  · have hk : k ≠ Nat.toPNat L hL := by
      intro hk; apply h; rw [hk]; simp [Nat.toPNat]
    simp [Pi.single_eq_of_ne hk, h, contr_complete]
    rw [ite_eq_right (sub_ne_zero.mpr h), show (k : ℤ) - L - 1 = k - 1 - L by ring, add_zero]

/-- Chain rule through `contr`: a derivation of the target agrees with `c` times the pulled-back
derivation once it does on generators. -/
theorem contr_chain_ext (c : Polynomial CompleteRing) (D3 : Derivation ℚ CompleteRing CompleteRing)
    (D2 : Derivation ℚ (Polynomial CompleteRing) (Polynomial CompleteRing))
    (h : ∀ k : ℕ+, D2 (contr (X k)) = c * contr (D3 (X k))) (P : CompleteRing) :
    D2 (contr P) = c * contr (D3 P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : (MvPolynomial.C a : CompleteRing) = algebraMap ℚ CompleteRing a := rfl
    rw [e, AlgHom.commutes, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp
  | add p q hp hq =>
    simp only [map_add, Derivation.map_add, mul_add]
    rw [hp, hq]
  | mul_X p k hp =>
    have hk := h k
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at hp hk ⊢
    rw [hp, hk]
    ring

/-- The pulled-back creation derivative: `∂_{H_{L-1}} ∘ contr = t · contr ∘ ∂_{h_L}`. -/
theorem liftDer_pderiv_contr {L : ℕ} (hL : 2 ≤ L) (P : CompleteRing) :
    liftDer (MvPolynomial.pderiv (Nat.toPNat (L - 1) (by omega))) (contr P) =
      Polynomial.X * contr (MvPolynomial.pderiv (Nat.toPNat L (by omega)) P) := by
  refine contr_chain_ext _ _ _ ?_ P
  intro k
  rw [contr_X, Derivation.leibniz, liftDer_X, liftDer_C, MvPolynomial.pderiv_X]
  simp only [smul_eq_mul, mul_zero, zero_add]
  congr 1
  by_cases h : (k : ℤ) = L
  · have hk : k = Nat.toPNat L (by omega) := by
      apply PNat.eq; simp [Nat.toPNat]; omega
    have hc : complete ((k : ℤ) - 1) = X (Nat.toPNat (L - 1) (by omega)) := by
      rw [h, show (L : ℤ) - 1 = ((L - 1 : ℕ) : ℤ) by omega]
      exact complete_toPNat _ _
    rw [hc, MvPolynomial.pderiv_X]
    simp [Pi.single_apply, hk]
  · have hk : k ≠ Nat.toPNat L (by omega) := by
      intro hk; apply h; rw [hk]; simp [Nat.toPNat]
    rw [Pi.single_eq_of_ne hk, map_zero]
    rcases Nat.lt_or_ge (k : ℕ) 2 with h2 | h2
    · have : (k : ℕ) = 1 := by have := k.pos; omega
      rw [show ((k : ℕ+) : ℤ) - 1 = 0 by omega, complete_zero]; simp
    · have : complete ((k : ℤ) - 1) = X (Nat.toPNat (k - 1) (by omega)) := by
        rw [show (k : ℤ) - 1 = (((k : ℕ) - 1 : ℕ) : ℤ) by omega]
        exact complete_toPNat _ _
      rw [this, MvPolynomial.pderiv_X]
      have hne : Nat.toPNat (k - 1) (by omega) ≠ Nat.toPNat (L - 1) (by omega) := by
        intro he; apply h
        have := congrArg (fun x : ℕ+ => (x : ℕ)) he
        simp [Nat.toPNat] at this
        omega
      simp [Pi.single_eq_of_ne hne]

/-- `eq:cut-creation`, first formula: `ψ_d(V_L Q) = (V_L + δ_L) ψ_d Q`. -/
theorem psi_weightDer {L : ℕ} (hL : 1 ≤ L) (d : ℕ) (P : CompleteRing) :
    psi d (weightDer L P) = (weightDer L + hallDer L) (psi d P) := by
  unfold psi
  rw [contr_weightDer hL, liftDer_coeff]

/-- `eq:cut-creation`, second formula: `ψ_d(δ_L Q) = δ_L ψ_d Q + ∂_{H_{L-1}} ψ_{d+1} Q`. -/
theorem psi_hallDer {L : ℕ} (hL : 2 ≤ L) (d : ℕ) (P : CompleteRing) :
    psi d (hallDer L P) = hallDer L (psi d P) +
      MvPolynomial.pderiv (Nat.toPNat (L - 1) (by omega)) (psi (d + 1) P) := by
  have h1 : MvPolynomial.pderiv (Nat.toPNat (L - 1) (by omega)) ((contr P).coeff (d + 1)) =
      (contr (MvPolynomial.pderiv (Nat.toPNat L (by omega)) P)).coeff d := by
    rw [← liftDer_coeff, liftDer_pderiv_contr hL, Polynomial.coeff_X_mul]
  unfold psi
  rw [contr_hallDer (by omega), Polynomial.coeff_add, liftDer_coeff, h1]

end SkewRibbonPeriod
