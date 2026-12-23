-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveGradientTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveGradientTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveGradientTop.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveChain
import SkewRibbonPeriod.Empty.SrcAnnihilator

/-!
# The top pivot derivative of a row probe, evaluated at a series

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:phi`, `eq:exact-corner-transport`).

For a legal mark `η` and `j ≥ 1`, the derivative of `Φ_η(h_j) = A^{j-1} s_{Row_j ∘_η E}` in the top
pivot, evaluated at any series `H`, is `(-1)^n A(H)^{j-1}` times the determinant of the evaluated
Jacobi–Trudi matrix of the probe without its top row and its last column
(`evalSeries_pderiv_top`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing SkewMarkedFactor MvPolynomial SkewGluing.MarkedInner

variable {K : Type} [Field K] [CharZero K]

theorem evalSeries_pderiv_top {η : MarkedInner} (hη : η.IsLegal) (j : ℕ+) (H : K⟦X⟧) :
    evalSeries H (pderiv (pv (periodPNat η hη) η.width j) (compositionMap η (MvPolynomial.X j))) =
      (-1 : K) ^ (cellProfile (η.compose (rowCells 0 (j : ℤ)))).1 *
        (evalSeries H (normalizerRow η)) ^ ((j : ℕ) - 1) *
        (((jtMatrix (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.xi
            (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.zeta).map (evalSeries H)).submatrix
          (0 : Fin ((cellProfile (η.compose (rowCells 0 (j : ℤ)))).1 + 1)).succAbove
          (Fin.last _).succAbove).det := by
  set L := pv (periodPNat η hη) η.width j with hLdef
  have hLn : (L : ℕ) = (j : ℕ) * η.period.toNat + η.width := by
    simp [hLdef, pv_coe, periodPNat_coe]
  obtain ⟨hcon, hspan⟩ := rowComposite_connected hη j
  have hLspan : (L : ℕ) = span (rowComposite η j) := hLn.trans hspan.symm
  have hconn : IsConnectedSkew (η.compose (rowCells 0 (j : ℤ))) := by
    rw [← rowComposite_eq_rowCells]; exact hcon
  obtain ⟨hn, -, -⟩ := cellProfile_spec hconn
  set P := (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2 with hP
  have hsp : (span (η.compose (rowCells 0 (j : ℤ))) : ℤ) = P.xi 0 := by
    obtain ⟨v, hv⟩ := hconn.exists_translate_cells
    have h1 := congrArg span hv
    rw [span_translate] at h1
    rw [h1]; exact Profile.span_cells _
  have hR : ((L : ℕ) : ℤ) = P.xi 0 := by
    rw [hLspan, rowComposite_eq_rowCells]; exact hsp
  have hAL : normalizerRow η ^ ((j : ℕ) - 1) ∈ supported ℚ {k : ℕ+ | k ≠ L} := by
    have hAb : IsBelow η.period.toNat (normalizerRow η) := (normalizers_mem_supported hη).1
    refine supported_mono (fun k hk => ?_) (hAb.pow _)
    intro hkL
    subst hkL
    have hj := j.pos
    have hp := hη.period_pos
    simp only [Set.mem_ofPred_eq] at hk
    have : η.period.toNat ≤ (j : ℕ) * η.period.toNat := Nat.le_mul_of_pos_left _ j.pos
    omega
  have hmain : pderiv L (compositionMap η (MvPolynomial.X j)) =
      normalizerRow η ^ ((j : ℕ) - 1) * ((-1 : Lambda) ^ (cellProfile (η.compose (rowCells 0 (j : ℤ)))).1 *
        (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det) := by
    rw [compositionMap_X]
    unfold modifiedGen
    rw [Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hAL)]
    rw [rowComposite_eq_rowCells, cellSchur_of_isConnectedSkew hconn, schur_eq_det_jtMatrix]
    rw [Response.pderiv_det_top P.xi P.zeta P.xi_strictAnti P.zeta_strictAnti P.zeta_last L hR]
    simp only [smul_eq_mul, mul_zero, add_zero]
  rw [hmain, map_mul, map_mul, map_pow, map_pow, map_neg, map_one]
  have hmat : (evalSeries H).mapMatrix (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)) =
      ((jtMatrix P.xi P.zeta).map (evalSeries H)).submatrix (0 : Fin _).succAbove
        (Fin.last _).succAbove := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, jtMatrix,
      Matrix.of_apply, Function.comp_apply, Fin.succAbove_zero, Fin.succAbove_last]
  rw [RingHom.map_det, hmat]
  ring

end SkewRibbonPeriod
