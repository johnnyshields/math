-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/AlignedFactor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/AlignedFactor.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/AlignedFactor.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.FactorFlat
import SkewRibbonPeriod.Aligned.Conormal.WholeCap
import SkewRibbonPeriod.Empty.CornerKappa

/-!
# High factors of a whole parent and of its proper corner have aligned span

Formalizes the span step of `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex`
(`app:aligned`) for the whole parent: "These two identities express `s_F` and its complete proper
product as polynomials in the `y_j` over the low fraction field, independent of the high
spectators.  Degree additivity in each spectator makes every connected factor of the proper
product independent of it as well", followed by the aligned-span conclusion.

For a legal mark `η` of period `q` and width `u`, and a connected `C` of span `K`, the image
`Φ_η(s_C) = 𝓝_η(C) s_{C ∘_η U}` lies in the flat algebra of the mark's pivot system
(`compositionMap_mem_flatAlg`), and so does its derivative in the top pivot `h_{Kq+u}`.  A factor
`G` of `s_{C ∘_η U}` (`whole_parent_factor_aligned`) or of its proper corner
`s_{(C ∘_η U)^-} = ±∂_{h_{Kq+u}} s_{C ∘_η U}` (`whole_parent_corner_factor_aligned`) whose top
label `d ≥ q` occurs has `d = jq + u` for some `j ≥ 1`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response

/-- The fine row map sends a polynomial in `h_1, …, h_K` into the flat algebra of the mark's pivot
system below `K + 1`. -/
theorem compositionMap_mem_flatAlg {η : MarkedInner} (hη : η.IsLegal) {K : ℕ} {f : Lambda}
    (hf : f ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ K}) :
    compositionMap η f ∈ (pivotSystemOfMark hη).flatAlg (K + 1) := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    simp only [Set.mem_ofPred_eq] at hk
    have hy := pivotSystemOfMark_y hη (k : ℕ) k.pos
    refine Algebra.subset_adjoin (Or.inr ⟨k, k.pos, by omega, ?_⟩)
    exact hy.symm
  | algebraMap a => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ a
  | add f g _ _ hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
  | mul f g _ _ hf hg => rw [map_mul]; exact Subalgebra.mul_mem _ hf hg

theorem pivotSystemOfMark_x {η : MarkedInner} (hη : η.IsLegal) {j : ℕ} (hj : 1 ≤ j) :
    (((pivotSystemOfMark hη).x j : ℕ+) : ℕ) = j * η.period.toNat + η.width := by
  simp only [pivotSystemOfMark, hj, dite_true]
  exact pv_coe_mk hη j hj

/-- **Aligned span of a whole-parent factor.**  A factor of `s_{C ∘_η U}` whose top label
`h_d`, `d ≥ q`, occurs has `d = jq + u`. -/
theorem whole_parent_factor_aligned {η : MarkedInner} (hη : η.IsLegal) {C : Diagram}
    (hC : IsConnectedSkew C) {G : Lambda} (hG : G ∣ cellSchur (η.compose C)) {d : ℕ+}
    (hdq : η.period.toNat ≤ (d : ℕ)) (hvars : ∀ k ∈ G.vars, (k : ℕ) ≤ d)
    (htop : pderiv d G ≠ 0) : ∃ j, 1 ≤ j ∧ (d : ℕ) = j * η.period.toNat + η.width := by
  have hF := compositionMap_mem_flatAlg hη (cellSchur_mem_smallGens hC.1)
  have hF0 : compositionMap η (cellSchur C) ≠ 0 := by
    rw [compositionMap_cellSchur hη hC]
    exact mul_ne_zero (fullNormalizer_ne_zero hη C)
      (Plan.cellSchur_ne_zero_of_connected (hη.isConnectedSkew_compose hC))
  have hGF : G ∣ compositionMap η (cellSchur C) := by
    rw [compositionMap_cellSchur hη hC]; exact Dvd.dvd.mul_left hG _
  obtain ⟨j, hj, hdj⟩ := PivotSystem.aligned_span_of_dvd (P := pivotSystemOfMark hη) hdq hF hF0
    hGF hvars htop
  exact ⟨j, hj, by rw [hdj, pivotSystemOfMark_x hη hj]⟩

/-- **Aligned span of a proper-corner factor.**  A factor of the proper corner
`s_{(C ∘_η U)^-}` whose top label `h_d`, `d ≥ q`, occurs has `d = jq + u`. -/
theorem whole_parent_corner_factor_aligned {η : MarkedInner} (hη : η.IsLegal) {C : Diagram}
    (hC : IsConnectedSkew C) {G : Lambda}
    (hG : G ∣ CornerGluing.cellSchur (CornerGluing.diagramInterior (η.compose C))
      (CornerGluing.IsSkew.interior (hη.isConnectedSkew_compose hC).1)) {d : ℕ+}
    (hdq : η.period.toNat ≤ (d : ℕ)) (hvars : ∀ k ∈ G.vars, (k : ℕ) ≤ d)
    (htop : pderiv d G ≠ 0) : ∃ j, 1 ≤ j ∧ (d : ℕ) = j * η.period.toNat + η.width := by
  set P := pivotSystemOfMark hη with hP
  have hCne : 1 ≤ span C := by have := SkewGluing.span_pos hC; omega
  have hGc := hη.isConnectedSkew_compose hC
  set K := span C with hK
  have hspan : span (η.compose C) = ((P.x K : ℕ+) : ℕ) := by
    rw [hP, pivotSystemOfMark_x hη hCne]
    have := MarkedInner.span_compose hC hη
    have hq := hη.period_pos
    have : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg hq.le
    zify; nlinarith
  have hF := compositionMap_mem_flatAlg hη (cellSchur_mem_smallGens hC.1)
  have hF' := PivotSystem.pderiv_pivot_mem_flatAlg (P := P) hCne hF
  have hNlow : pderiv (P.x K) (fullNormalizer η C) = 0 := by
    apply pderiv_eq_zero_of_mem_below (fullNormalizer_mem_supported hη C)
    have := P.q_le K hCne
    exact this
  have hder : pderiv (P.x K) (compositionMap η (cellSchur C)) =
      fullNormalizer η C * pderiv (P.x K) (cellSchur (η.compose C)) := by
    rw [compositionMap_cellSchur hη hC, Derivation.leibniz, hNlow, smul_zero, add_zero,
      smul_eq_mul]
  have hkap := kappa_eq_interior hGc (P.x K) hspan.symm
  have hQN : pderiv (P.x K) (QN (η.compose C)) =
      (-1 : Lambda) ^ (numRows (η.compose C) - 1) * pderiv (P.x K) (cellSchur (η.compose C)) := by
    unfold QN
    have hc : ((-1 : Lambda) ^ (numRows (η.compose C) - 1)) =
        MvPolynomial.C ((-1 : ℚ) ^ (numRows (η.compose C) - 1)) := by simp
    rw [hc, derivation_C_mul' (pderiv (P.x K))]
  have hsq : ((-1 : Lambda) ^ (numRows (η.compose C) - 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  have hcorner : pderiv (P.x K) (cellSchur (η.compose C)) =
      (-1 : Lambda) ^ (numRows (η.compose C) - 1) *
        CornerGluing.cellSchur (CornerGluing.diagramInterior (η.compose C))
          (CornerGluing.IsSkew.interior hGc.1) := by
    rw [← hkap, hQN, ← mul_assoc, ← sq, hsq, one_mul]
  have hF0 : pderiv (P.x K) (compositionMap η (cellSchur C)) ≠ 0 := by
    rw [hder, hcorner]
    exact mul_ne_zero (fullNormalizer_ne_zero hη C)
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
        (CornerGluing.cellSchur_ne_zero _ _))
  have hGF : G ∣ pderiv (P.x K) (compositionMap η (cellSchur C)) := by
    rw [hder, hcorner]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hG _) _
  obtain ⟨j, hj, hdj⟩ := PivotSystem.aligned_span_of_dvd hdq hF' hF0 hGF hvars htop
  exact ⟨j, hj, by rw [hdj, hP, pivotSystemOfMark_x hη hj]⟩

end SkewRibbonPeriod
