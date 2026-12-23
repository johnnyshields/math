-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/TopSign.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/TopSign.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/TopSign.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Factorization

/-!
# The sign of the top derivative of a connected Schur function

Supports `thm:cell-cut` in `shields-2026-skew-ribbon-period.tex` (`app:cell-cut`): the paper's
normalization `Q_J = (-1)^{r(J)-1} s_J` is the one with `κ(J) = ∂_{h_R} Q_J` a Schur function with
positive leading coefficient.  If `∂_{h_R} s_J = ε h_1^a` for a connected profile `J` with `n + 1`
rows and span `R`, then `ε = (-1)^n`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing MvPolynomial

/-- The top derivative of the Schur function of a connected profile is the signed minor, and the
sign is `(-1)^n`. -/
theorem pderiv_top_schur_sign {n : ℕ} (P : Profile n) (R : ℕ+)
    (hR : ((R : ℕ) : ℤ) = P.xi 0 - P.zeta (Fin.last n)) (a : ℕ) (ε : ℚ)
    (h : pderiv R P.schur = C ε * X 1 ^ a) : ε = (-1) ^ n := by
  rcases n with _ | m
  · have hs : P.schur = X R := by
      rw [schur_eq_det_jtMatrix, Matrix.det_fin_one]
      simp only [jtMatrix, Matrix.of_apply]
      have h0 : P.xi 0 - P.zeta 0 = ((R : ℕ) : ℤ) := by simpa using hR.symm
      rw [h0, hh_pnat]
    rw [hs, pderiv_X_self] at h
    have h1 := congrArg (fun f : Lam => f.coeff 0) h
    simp only [coeff_one, if_true, coeff_C_mul, coeff_X_pow] at h1
    by_cases ha : a = 0
    · subst ha; simpa using h1.symm
    · simp [Ne.symm ha, ha] at h1
  · obtain ⟨r, hr, hdet⟩ := det_jtMatrix_decomp (m := m) (ξ := P.xi) (ζ := P.zeta)
      P.xi_strictAnti P.zeta_strictAnti R hR
    have hM : (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det ∈
        supported ℚ {k : ℕ+ | k ≠ R} := by
      refine det_mem_subalgebra _ _ fun i j => ?_
      refine hh_mem_supported _ R ?_
      simp only [Function.comp_apply]
      have h1 : P.xi (Fin.succ i) < P.xi 0 := P.xi_strictAnti (Fin.succ_pos i)
      have h2 := P.zeta_strictAnti.antitone (Fin.le_last (Fin.castSucc j))
      omega
    have hA : ((-1 : Lam) ^ (m + 1) * (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det) ∈
        supported ℚ {k : ℕ+ | k ≠ R} :=
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
        hM
    have hd : pderiv R P.schur =
        (-1 : Lam) ^ (m + 1) * (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := by
      rw [schur_eq_det_jtMatrix, hdet, map_add, Derivation.leibniz,
        pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hr),
        pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hA), pderiv_X_self]
      simp
    rw [hd] at h
    have hext := (betaDet_extremal
      (ξ := fun i : Fin (m + 1) => P.xi i.succ) (ζ := fun i : Fin (m + 1) => P.zeta i.castSucc)
      P.minor_strictAnti.1 P.minor_strictAnti.2 (fun i => P.zeta_le_xi_succ i)).1
    have hMeq : (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det =
        betaDet (fun i : Fin (m + 1) => P.xi i.succ) (fun i : Fin (m + 1) => P.zeta i.castSucc) :=
      rfl
    have h1 := congrArg (fun f : Lam => f.coeff
      (betaMon (fun i : Fin (m + 1) => P.xi i.succ)
        (fun i : Fin (m + 1) => P.zeta i.castSucc))) h
    simp only [coeff_C_mul, coeff_X_pow, hMeq, hext] at h1
    have hneg : (-1 : Lam) ^ (m + 1) = C ((-1 : ℚ) ^ (m + 1)) := by simp
    rw [hneg, coeff_C_mul, hext] at h1
    by_cases hm : Finsupp.single 1 a = betaMon (fun i : Fin (m + 1) => P.xi i.succ)
        (fun i : Fin (m + 1) => P.zeta i.castSucc)
    · rw [if_pos hm] at h1
      simpa using h1.symm
    · rw [if_neg hm] at h1
      simp at h1

/-- **Connected predecessor.**  If `Q₀ = δ det` for a board with strictly decreasing beta lists,
`δ = ±1`, span `R ≥ 2`, `∂_{h_R} Q₀ = h_1^c` and exact `h_1`-valuation `r`, then
`Q₀ = h_1^r Q_J` with `Q_J = (-1)^n s_J` of a connected profile `J` of span `R`, and
`∂_{h_R} Q_J = h_1^{c-r}`. -/
theorem cell_cut_connected_predecessor {m : ℕ} (ξ ζ : Fin (m + 1) → ℤ) (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hnn : ∀ i, ζ i ≤ ξ i) (R : ℕ+) (hR2 : 2 ≤ (R : ℕ))
    (c r : ℕ) (δ : ℚ) (hδ : δ = 1 ∨ δ = -1)
    (Q₀ : Lam) (hQ : Q₀ = C δ * boardDet ξ ζ)
    (hvars : ∀ k : ℕ+, (R : ℕ) < (k : ℕ) → degreeOf k Q₀ = 0) (hder : pderiv R Q₀ = X 1 ^ c)
    (hval1 : (X 1 : Lam) ^ r ∣ Q₀) (hval2 : ¬ (X 1 : Lam) ^ (r + 1) ∣ Q₀) :
    ∃ (n : ℕ) (J : Profile n), Q₀ = X 1 ^ r * ((-1) ^ n * J.schur) ∧
      pderiv R ((-1) ^ n * J.schur) = X 1 ^ (c - r) ∧ r ≤ c ∧
      J.xi 0 - J.zeta (Fin.last n) = (R : ℕ) := by
  have hδ0 : δ ≠ 0 := by rcases hδ with h | h <;> simp [h]
  have hδδ : δ * δ = 1 := by rcases hδ with h | h <;> simp [h]
  have hu : IsUnit (C δ : Lam) := (isUnit_iff_eq_C_of_isReduced).mpr ⟨δ, Ne.isUnit hδ0, rfl⟩
  have hFq : boardDet ξ ζ = C δ * Q₀ := by
    rw [hQ, ← mul_assoc, ← C_mul, hδδ, C_1, one_mul]
  have hderF : pderiv R (boardDet ξ ζ) = C δ * X 1 ^ c := by
    rw [hFq, Derivation.leibniz, hder]
    simp [pderiv_eq_zero_of_notMem_vars (f := (C δ : Lam)) (by simp)]
  have hv1 : (X 1 : Lam) ^ r ∣ boardDet ξ ζ := by
    rw [hFq]; exact hval1.mul_left _
  have hv2 : ¬ (X 1 : Lam) ^ (r + 1) ∣ boardDet ξ ζ := by
    intro hd
    apply hval2
    rw [hFq] at hd
    exact (IsUnit.dvd_mul_left hu).mp hd
  have hvF : ∀ k : ℕ+, (R : ℕ) < (k : ℕ) → degreeOf k (boardDet ξ ζ) = 0 := by
    intro k hk
    have := degreeOf_C_mul_le Q₀ k δ
    rw [hFq]
    have h0 := hvars k hk
    rw [mul_comm]
    exact Nat.le_zero.mp (h0 ▸ degreeOf_mul_C_le Q₀ k δ)
  obtain ⟨n, J, hF, hJd, hrc, hspan⟩ := boardDet_factorization ξ ζ hξ hζ hnn R hR2 hvF c r δ hδ0
    hderF hv1 hv2
  have hsgn : δ = (-1) ^ n := pderiv_top_schur_sign J R (by rw [hspan]) (c - r) δ hJd
  refine ⟨n, J, ?_, ?_, hrc, hspan⟩
  · rw [hQ, hF, hsgn]
    simp only [map_pow, map_neg, map_one]
    ring
  · rw [Derivation.leibniz, hJd, hsgn]
    simp only [map_pow, map_neg, map_one, smul_eq_mul]
    have h0 : pderiv R ((-1 : Lam) ^ n) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      have : ((-1 : Lam) ^ n) = C ((-1 : ℚ) ^ n) := by simp
      rw [this, MvPolynomial.vars_C]; simp
    rw [h0]
    have : ((-1 : Lam) ^ n) * ((-1) ^ n * X 1 ^ (c - r)) = X 1 ^ (c - r) := by
      rw [← mul_assoc, ← mul_pow]; simp
    simpa using this

end SkewRibbonPeriod
