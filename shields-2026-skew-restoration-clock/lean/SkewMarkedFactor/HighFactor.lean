-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/HighFactor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/HighFactor.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewMarkedFactor.GeneratorSpan
import SkewMarkedFactor.MixedReadout

/-!
# Cancellation of low-generator multipliers

«Discrete interiors at a common period» (`sec:discrete`, `lem:high-factor`) of
`shields-2026-skew-marked-factor.tex`.
-/

namespace SkewMarkedFactor
open SkewGluing SkewGluing.Plan MvPolynomial

/-- The complete-homogeneous generator indexed by the span occurs in the Schur function. -/
theorem span_mem_cellSchur_vars {D : Diagram} (hD : IsConnectedSkew D) :
    ∃ k ∈ (cellSchur D).vars, (k : ℕ) = span D := by
  classical
  let P := (cellProfile D).2
  have hspan : (span D : ℤ) = P.xi 0 := by
    obtain ⟨v, hv⟩ := hD.exists_translate_cells
    have hs := congrArg span hv
    rw [span_translate] at hs
    rw [hs]
    exact P.span_cells
  refine ⟨P.topVar, ?_, by exact_mod_cast P.topVar_coe.trans hspan.symm⟩
  by_contra hn
  have hz := pderiv_eq_zero_of_notMem_vars hn
  rw [cellSchur_of_isConnectedSkew hD] at hz
  change pderiv P.topVar P.schur = 0 at hz
  rw [P.pderiv_schur_top] at hz
  exact mul_ne_zero (pow_ne_zero _ (by simp : (-1 : Lambda) ≠ 0)) P.minor_ne_zero hz

/-- Low-generator factors cannot obstruct recovery of the connected high factor. -/
theorem high_factor_eq {p : ℕ} {D D' : Diagram} {L L' : Lambda}
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') (hp : p ≤ span D)
    (hL' : L' ∈ supported ℚ {k : ℕ+ | (k : ℕ) < p}) (hL'0 : L' ≠ 0)
    (he : L * cellSchur D = L' * cellSchur D') : cellSchur D = cellSchur D' := by
  classical
  have hI : Irreducible (cellSchur D) := by
    rw [cellSchur_of_isConnectedSkew hD]
    exact irreducible_schur _ _
  have hI' : Irreducible (cellSchur D') := by
    rw [cellSchur_of_isConnectedSkew hD']
    exact irreducible_schur _ _
  have hdvd : cellSchur D ∣ L' * cellSchur D' := by rw [← he]; exact dvd_mul_left _ _
  have hnot : ¬ cellSchur D ∣ L' := by
    obtain ⟨k, hk, hks⟩ := span_mem_cellSchur_vars hD
    have hk' : k ∉ L'.vars := fun h =>
      (not_lt_of_ge (hks ▸ hp)) (mem_supported.mp hL' (Finset.mem_coe.mpr h))
    intro h
    obtain ⟨G, hG⟩ := h
    have d0 : L'.degreeOf k = 0 := by
      by_contra hn
      exact hk' (mem_vars_iff_degreeOf_ne_zero.mpr hn)
    have hG0 : G ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hG
      exact hL'0 hG
    have hdeg := degreeOf_mul_eq (n := k) hI.ne_zero hG0
    rw [← hG, d0] at hdeg
    exact (mem_vars_iff_degreeOf_ne_zero.mp hk) (by omega)
  have hdvd' := ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hI).dvd_or_dvd hdvd)
    |>.resolve_left hnot
  obtain ⟨a, ha, h⟩ := scalar_of_associated (hI.associated_of_dvd hI' hdvd')
  calc
    cellSchur D = primitive (cellSchur D) := by
      simpa using (primitive_cellSchur_scalar hD.1 1 one_ne_zero).symm
    _ = primitive (a • cellSchur D') := congrArg primitive h
    _ = cellSchur D' := primitive_cellSchur_scalar hD'.1 a ha

/-- The row and column normalizers involve only generators strictly below the period. -/
theorem readout_probe_factors_low {η : MarkedInner} (hη : η.IsReadoutLegal) :
    normalizerRow η ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat} ∧
      normalizerColumn η ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat} := by
  rcases hη with hl | ⟨_, he⟩
  · have hp := hl.period_pos
    have hw : (span η.W : ℤ) < η.period := hl.2.2.1.2
    have hc := MarkedInner.span_hatMarkFin_le η
    have he : span η.W = η.width := rfl
    have hp' : 0 < η.period.toNat := readout_period_pos hl.readoutLegal
    have hset : {k : ℕ+ | (k : ℕ) ≤ η.period.toNat - 1} =
        {k : ℕ+ | (k : ℕ) < η.period.toNat} := by
      ext k
      change ((k : ℕ) ≤ η.period.toNat - 1) ↔ ((k : ℕ) < η.period.toNat)
      omega
    have hA := smallGens_mono (N := span η.W) (N' := η.period.toNat - 1) (by omega)
      (cellSchur_mem_smallGens hl.isSkew_W)
    have hB := smallGens_mono (N := span (hatMarkFin η)) (N' := η.period.toNat - 1) (by omega)
      (cellSchur_mem_smallGens hl.isSkew_hatMarkFin)
    simpa only [normalizerRow, normalizerColumn, smallGens, hset] using And.intro hA hB
  · have hW : η.W = ∅ := congrArg MarkedInner.W he
    have hA : normalizerRow η = 1 := by rw [normalizerRow, hW, cellSchur_empty]
    have hB : normalizerColumn η = 1 := by
      rw [normalizerColumn, Plan.EsDiff.hatMarkFin_empty hW, cellSchur_empty]
    rw [hA, hB]
    exact ⟨Subalgebra.one_mem _, Subalgebra.one_mem _⟩

end SkewMarkedFactor
