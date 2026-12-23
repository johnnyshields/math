-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/KappaLead.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/KappaLead.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/KappaLead.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.LeadingTerm
import SkewRibbonPeriod.Empty.WeightedPeeling

/-!
# The top derivative of a connected Schur function is a minor determinant

Supports `prop:empty-exit` in `shields-2026-skew-ribbon-period.tex` (`app:empty`):
`κ(X) = ∂_{h_d} Q_X` is the Jacobi--Trudi determinant of the minor omitting the top row and last
column, so it has a lightest monomial of coefficient one, and `κ(X)^μ = κ(Y)^μ` gives
`κ(X) = κ(Y)`.

Sorry-free.

**Differs from the paper's route.**  The paper compares positive associates through positivity on
a positive alphabet; here the unique lightest monomial of each determinant (coefficient one, from
the extremal-monomial argument) does the same job directly in the `h`-variables.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan MvPolynomial

/-- `∂_{h_R} s_P = (-1)^n det(minor)` for `R` the span of a profile with `n + 1` rows. -/
theorem pderiv_schur_top {n : ℕ} (P : Profile n) (R : ℕ+)
    (hR : ((R : ℕ) : ℤ) = P.xi 0 - P.zeta (Fin.last n)) :
    pderiv R P.schur = (-1 : Lambda) ^ n *
      betaDet (fun i : Fin n => P.xi i.succ) (fun i : Fin n => P.zeta i.castSucc) := by
  rcases n with _ | m
  · have hs : P.schur = X R := by
      rw [schur_eq_det_jtMatrix, Matrix.det_fin_one]
      simp only [jtMatrix, Matrix.of_apply]
      have h0 : P.xi 0 - P.zeta 0 = ((R : ℕ) : ℤ) := by simpa using hR.symm
      rw [h0, hh_pnat]
    rw [hs, pderiv_X_self]
    simp [betaDet]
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
    have hA : ((-1 : Lambda) ^ (m + 1) * (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det)
        ∈ supported ℚ {k : ℕ+ | k ≠ R} :=
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
        hM
    rw [schur_eq_det_jtMatrix, hdet, map_add, Derivation.leibniz,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hr),
      pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hA), pderiv_X_self]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    rfl

theorem leadC_betaDet {k : ℕ} {ξ ζ : Fin k → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hle : ∀ i, ζ i ≤ ξ i) : LeadC (betaDet ξ ζ) (betaMon ξ ζ) 1 := by
  obtain ⟨h1, h2⟩ := betaDet_extremal hξ hζ hle
  exact ⟨h1, fun m' h hne => h2 m' h hne⟩

/-- `κ(X) = ∂_{h_d} Q_X` has a lightest monomial of coefficient one. -/
theorem kappa_leadC {X : Diagram} (hX : IsConnectedSkew X) (d : ℕ+) (hd : (d : ℕ) = span X) :
    ∃ m, LeadC (pderiv d (QN X)) m 1 := by
  obtain ⟨hn, -, -⟩ := cellProfile_spec hX
  set P := (cellProfile X).2 with hP
  have hsp : (span X : ℤ) = P.xi 0 := by
    obtain ⟨v, hv⟩ := hX.exists_translate_cells
    have h1 := congrArg span hv
    rw [span_translate] at h1
    rw [h1]; exact Profile.span_cells _
  have hQ : QN X = (-1 : Lambda) ^ (cellProfile X).1 * P.schur := by
    unfold QN
    rw [cellSchur_of_isConnectedSkew hX]
    congr 2; omega
  have hR : ((d : ℕ) : ℤ) = P.xi 0 - P.zeta (Fin.last (cellProfile X).1) := by
    rw [Profile.zeta_last, hd, hsp]; ring
  have hc : ((-1 : Lambda) ^ (cellProfile X).1) = C ((-1 : ℚ) ^ (cellProfile X).1) := by simp
  have hder : pderiv d (QN X) = betaDet (fun i : Fin (cellProfile X).1 => P.xi i.succ)
      (fun i : Fin (cellProfile X).1 => P.zeta i.castSucc) := by
    rw [hQ, hc, derivation_C_mul' (pderiv d), pderiv_schur_top P d hR, ← mul_assoc, ← hc,
      ← mul_pow]
    simp
  rw [hder]
  exact ⟨_, leadC_betaDet P.minor_strictAnti.1 P.minor_strictAnti.2
    (fun i => P.zeta_le_xi_succ i)⟩

/-- **Positive-associate step**: `κ(X)^μ = κ(Y)^μ` gives `κ(X) = κ(Y)`. -/
theorem kappa_eq_of_pow_eq {X Y : Diagram} (hX : IsConnectedSkew X) (hY : IsConnectedSkew Y)
    (d e : ℕ+) (hd : (d : ℕ) = span X) (he : (e : ℕ) = span Y) {μ : ℕ} (hμ : 1 ≤ μ)
    (h : pderiv d (QN X) ^ μ = pderiv e (QN Y) ^ μ) : pderiv d (QN X) = pderiv e (QN Y) := by
  obtain ⟨m, hm⟩ := kappa_leadC hX d hd
  obtain ⟨m', hm'⟩ := kappa_leadC hY e he
  exact eq_of_pow_eq_of_leadC hm hm' hμ h

end SkewRibbonPeriod
