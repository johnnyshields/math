-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/CapResidue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/CapResidue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/CapResidue.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.PoleOrder

/-!
# The cap coefficients as minors

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "Each actual internal block has one simple `φ` pole,
whose residue is its endpoint rank-one adjugate ... At this prime the cap contact coefficient at
`τ` is `φ` divided by a nonzero cap minor".

For a block `M` of determinant `ε`, `ε M⁻¹` is the adjugate, so

* `eps_row_inv`: `ε ∑_p r_p (M⁻¹)_{p j₀}` is the determinant of `M` with row `j₀` replaced by `r`;
* `eps_col_inv`: `ε ∑_q (M⁻¹)_{k₀ q} c_q` is the determinant of `M` with column `k₀` replaced
  by `c`;
* `eps_port_inv`: `ε (M⁻¹)_{k₀ j₀}` is the determinant of `M` with row `j₀` replaced by the unit
  row at `k₀`, the port cofactor.

When the replaced matrix has all its entries in `F` (the cap rows and the port cofactor omit the
one label `h_u` carrying the pole), its determinant is a constant, so it is regular with residue
itself (`resAt_det_const`).  These are the hypotheses `hκR`, `hκL`, `hρa` of
`stair_clock_shifted`, read as the nonvanishing of the cap minors and the port cofactor.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace PoleOrder

open Matrix Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {ε : K}
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `ε M⁻¹` is the adjugate when `det M = ε ≠ 0`. -/
theorem eps_inv {M : Matrix n n K} (hdet : M.det = ε) (hε : ε ≠ 0) (i j : n) :
    ε * M⁻¹ i j = M.adjugate i j := by
  rw [Matrix.inv_def, hdet, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hε, one_mul]

/-- **`ε M⁻¹` against a row**: the determinant with that row put in place of row `j₀`. -/
theorem eps_row_inv {M : Matrix n n K} (hdet : M.det = ε) (hε : ε ≠ 0) (r : n → K) (j0 : n) :
    ε * ∑ p, r p * M⁻¹ p j0 = (M.updateRow j0 r).det := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose, mul_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine sum_congr rfl fun p _ => ?_
  rw [← eps_inv hdet hε]; ring

/-- **`ε M⁻¹` against a column**: the determinant with that column put in place of column
`k₀`. -/
theorem eps_col_inv {M : Matrix n n K} (hdet : M.det = ε) (hε : ε ≠ 0) (c : n → K) (k0 : n) :
    ε * ∑ q, M⁻¹ k0 q * c q = (M.updateCol k0 c).det := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, mul_sum]
  simp only [Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun q _ => ?_
  rw [← eps_inv hdet hε]; ring

/-- **The port entry of `ε M⁻¹`** is the port cofactor. -/
theorem eps_port_inv {M : Matrix n n K} (hdet : M.det = ε) (hε : ε ≠ 0) (j0 k0 : n) :
    ε * M⁻¹ k0 j0 = (M.updateRow j0 (Pi.single k0 1)).det := by
  rw [eps_inv hdet hε, Matrix.adjugate_apply]

/-- **A constant determinant is its own residue.** -/
theorem resAt_det_const (hε : Transcendental F ε) (N : Matrix n n F) :
    IsRegAt (F := F) ε ((N.map (algebraMap F K)).det) ∧
      resAt (F := F) ε ((N.map (algebraMap F K)).det) = N.det := by
  have e : (N.map (algebraMap F K)).det = algebraMap F K N.det := (RingHom.map_det _ N).symm
  rw [e]
  exact ⟨isRegAt_algebraMap _, resAt_algebraMap hε _⟩

end PoleOrder

end SkewRibbonPeriod
