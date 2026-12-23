-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionCoframe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionCoframe.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionCoframe.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.SectionVanishing
import SkewRibbonPeriod.Aligned.LiftSection.SourceLists

/-!
# The coframe of the section diagram at a specialization

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`): "Choose now `S` to be the complete coframe of the actual
`J`.  Its denominator is the actual proper coefficient `κ(J)` and omits `Y_R`."

For a profile `P` of span `R`, the coefficient of `h_R` in `s_P` is `(-1)^n det A`, the signed proper
determinant.  A specialization `φ` killing `s_P` and not this coefficient therefore has a complete
coframe `c` with last coordinate one solving every proper row and, since `φ(s_P) = 0`, the top row.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

/-- **The top coefficient of a profile.**  `s_P = (-1)^n det A · h_L + r`, with `r` free of `h_L`,
`L = ξ_0 - ζ_last`. -/
theorem profile_top_coeff {n : ℕ} (P : Profile n) (L : ℕ+)
    (hL : ((L : ℕ) : ℤ) = P.xi 0 - P.zeta (Fin.last n)) :
    ∃ r : Lambda, r ∈ supported ℚ {k : ℕ+ | k ≠ L} ∧
      P.schur = ((-1) ^ n * (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det) * X L + r := by
  rcases n with _ | m
  · refine ⟨0, Subalgebra.zero_mem _, ?_⟩
    rw [schur_eq_det_jtMatrix, Matrix.det_fin_one]
    simp only [jtMatrix, Matrix.of_apply]
    have h0 : P.xi 0 - P.zeta 0 = ((L : ℕ) : ℤ) := by simpa using hL.symm
    rw [h0, hh_pnat]
    simp
  · obtain ⟨r, hr, hdet⟩ := det_jtMatrix_decomp (m := m) (ξ := P.xi) (ζ := P.zeta)
      P.xi_strictAnti P.zeta_strictAnti L hL
    exact ⟨r, hr, by rw [schur_eq_det_jtMatrix, hdet]⟩

/-- The coefficient of `h_L` is determined by the decomposition. -/
theorem coeff_unique_of_decomp {L : ℕ+} {c r : Lambda} (hc : c ∈ supported ℚ {k : ℕ+ | k ≠ L})
    (hr : r ∈ supported ℚ {k : ℕ+ | k ≠ L}) : pderiv L (c * X L + r) = c := by
  have h1 : pderiv L c = 0 := pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hc)
  have h2 : pderiv L r = 0 := pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hr)
  simp [h1, h2]

variable {K : Type} [Field K]

/-- **The coframe of the section diagram.**  If `φ` kills the Schur function of the connected
diagram `J` of span `R` and not the coefficient `c` of `h_R`, then `J` has a complete coframe at
`φ` solving all its rows, the top row included, and the proper determinant is nonzero at `φ`. -/
theorem exists_section_coframe {J : Diagram} (hJ : IsConnectedSkew J) {R : ℕ+}
    (hR : (R : ℕ) = span J) {c r : Lambda} (hc : c ∈ supported ℚ {k : ℕ+ | k ≠ R})
    (hr : r ∈ supported ℚ {k : ℕ+ | k ≠ R}) (hs : cellSchur J = c * X R + r)
    (φ : Lambda →+* K) (h0 : φ (cellSchur J) = 0) (hφc : φ c ≠ 0) :
    ((jtMatrix ((cellProfile J).2.xi ∘ Fin.succ) ((cellProfile J).2.zeta ∘ Fin.castSucc)).map φ).det
        ≠ 0 ∧
      ∃ cJ : Fin ((cellProfile J).1 + 1) → K, cJ (Fin.last _) = 1 ∧
        (∀ i : Fin (cellProfile J).1,
          ∑ j, cJ j * φ (hh ((cellProfile J).2.xi i.succ - (cellProfile J).2.zeta j)) = 0) ∧
        ∑ j, cJ j * φ (hh ((cellProfile J).2.xi 0 - (cellProfile J).2.zeta j)) = 0 := by
  set P := (cellProfile J).2 with hP
  have hL : ((R : ℕ) : ℤ) = P.xi 0 - P.zeta (Fin.last _) := by
    rw [P.zeta_last, hP, xi_zero_eq_span hJ, hR]; simp
  obtain ⟨r0, hr0, hs0⟩ := profile_top_coeff P R hL
  have hsJ : cellSchur J = P.schur := cellSchur_of_isConnectedSkew hJ
  have hc : c = (-1) ^ (cellProfile J).1 *
      (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := by
    have e1 := coeff_unique_of_decomp hc hr
    rw [← hs, hsJ, hs0, coeff_unique_of_decomp] at e1
    · exact e1.symm
    · exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
        (det_mem_subalgebra _ _ fun i j => by
          refine hh_mem_supported _ R ?_
          simp only [Function.comp_apply]
          have h1 : P.xi (Fin.succ i) < P.xi 0 := P.xi_strictAnti (Fin.succ_pos i)
          have h2 := P.zeta_strictAnti.antitone (Fin.le_last (Fin.castSucc j))
          omega)
    · exact hr0
  have hdet : ((jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).map φ).det ≠ 0 := by
    have hmap : ((jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).map φ).det =
        φ (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det :=
      (RingHom.map_det φ _).symm
    rw [hmap]
    intro h
    apply hφc
    rw [hc, map_mul, h, mul_zero]
  refine ⟨hdet, ?_⟩
  obtain ⟨cJ, hlast, hrows⟩ := exists_coframe P φ hdet
  refine ⟨cJ, hlast, hrows, ?_⟩
  have := eval_schur_eq_of_coframe P φ cJ hlast hrows
  rw [← hsJ, h0] at this
  have hne : ((-1 : K)) ^ (cellProfile J).1 *
      ((jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).map φ).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hdet
  exact (mul_eq_zero.1 this.symm).resolve_left hne

/-- A nonzero element of `Λ` does not vanish at some point of any field of characteristic zero. -/
theorem exists_specialization_ne_zero [CharZero K] {D : Lambda} (hD : D ≠ 0) :
    ∃ φ₀ : Lambda →+* K, φ₀ D ≠ 0 := by
  have hinj : Function.Injective (MvPolynomial.map (algebraMap ℚ K) : Lambda → MvPolynomial ℕ+ K) :=
    MvPolynomial.map_injective _ (algebraMap ℚ K).injective
  have hne : MvPolynomial.map (algebraMap ℚ K) D ≠ 0 := by
    intro h; exact hD (hinj (by rw [h, map_zero]))
  by_contra hall
  push_neg at hall
  apply hne
  refine MvPolynomial.funext fun x => ?_
  have := hall (MvPolynomial.eval₂Hom (algebraMap ℚ K) x)
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq_eval_map] at this
  simpa using this

end SkewRibbonPeriod
