/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellGridCuts
import SkewRestorationBash.Exit.CellsKerEdge
import SkewRestorationBash.CentralLaurentEnergy

/-!
# The terminal block of an ending cell, on the kernel of its input row

For a full cell occupying `c + [0, S]`, `S = p + w`, the diagonal block of the normalized whole
inverse on its terminal head `c + p + [0, w]` is the block of the normalized proper inverse minus
`χ⁻¹` times the rank-one term `(g⁻¹ R)_{p+i} (L g)_{w-j}` (`eq:terminal-high-blocks-H4`, with
`ρ_j = [z^{w-j}](L g)`).  On a vector `v` with `ρ v = 0` the rank-one term vanishes, so the block acts as
the normalized proper block.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

private theorem normalized_sub_cell {N : ℕ} (G : (Matrix (Fin N) (Fin N) CohField)ˣ)
    (P T : Matrix (Fin N) (Fin N) CohField) :
    normalizedInverse G (P - T) = normalizedInverse G P - normalizedInverse G T := by
  simp only [normalizedInverse, Matrix.mul_sub, Matrix.sub_mul]

/-- **`eq:terminal-high-blocks-H4`, entrywise.**  The terminal block of the normalized whole inverse of a
read at a full cell on `c + [0, p + w]` is the normalized proper block minus `χ⁻¹` times the rank-one
product `(g⁻¹ R)_{p+i} (L g)_{w-j}`. -/
theorem end_block_entry {N c p w l : ℕ} (hw : c + (p + w + 1) ≤ N)
    {P : Matrix (Fin N) (Fin N) CohField} {R L : PowerSeries CohField} {χ : CohField}
    (B : CellBorderWindow (l := l) hw P R L χ)
    (G : (Matrix (Fin N) (Fin N) CohField)ˣ) (g : (PowerSeries CohField)ˣ)
    (hG : (G : Matrix (Fin N) (Fin N) CohField).IsLowerTriangular)
    (hgauge : regularWindowGauge hw G hG = Units.map (powerSeriesToeplitz (p + w)).toMonoidHom g)
    (i j : Fin (w + 1)) :
    normalizedInverse G P ⟨c + p + i.val, by omega⟩ ⟨c + p + j.val, by omega⟩ =
      normalizedInverse (Units.map (powerSeriesToeplitz (p + w)).toMonoidHom g) B.proper
          ⟨p + i.val, by omega⟩ ⟨p + j.val, by omega⟩ -
        χ⁻¹ * (PowerSeries.coeff (p + i.val) ((↑g⁻¹ : PowerSeries CohField) * R) *
          PowerSeries.coeff (w - j.val) (L * (g : PowerSeries CohField))) := by
  set U := Units.map (powerSeriesToeplitz (p + w)).toMonoidHom g with hU
  have hlocal := normalized_regular_window hw G P hG B.before B.after
  rw [B.border, hgauge, normalized_sub_cell] at hlocal
  have hscale : normalizedInverse U (χ⁻¹ • coframeTensor (p + w) R L) =
      χ⁻¹ • normalizedInverse U (coframeTensor (p + w) R L) := by
    simp only [normalizedInverse, Matrix.mul_smul, Matrix.smul_mul]
  have htens : normalizedInverse U (coframeTensor (p + w) R L) =
      coframeTensor (p + w) ((↑g⁻¹ : PowerSeries CohField) * R) (L * (g : PowerSeries CohField)) :=
    power_series_toeplitz_mul_coframe_tensor (p + w) (↑g⁻¹ : PowerSeries CohField) R L ↑g
  have h := congrArg (fun A : Matrix (Fin (p + w + 1)) (Fin (p + w + 1)) CohField =>
    A ⟨p + i.val, by omega⟩ ⟨p + j.val, by omega⟩) hlocal
  simp only [Matrix.submatrix_apply] at h
  rw [Matrix.sub_apply, hscale, htens, Matrix.smul_apply, smul_eq_mul, coframeTensor,
    Matrix.vecMulVec_apply, coframeColumn, coframeRow, coframeColumn] at h
  have e : p + w + 1 - (p + j.val + 1) = w - j.val := by omega
  simp only [Fin.val_rev] at h
  rw [e] at h
  have e1 : strideWindow hw (⟨p + i.val, by omega⟩ : Fin (p + w + 1)) =
      (⟨c + p + i.val, by omega⟩ : Fin N) := Fin.ext (by simp only [strideWindow]; omega)
  have e2 : strideWindow hw (⟨p + j.val, by omega⟩ : Fin (p + w + 1)) =
      (⟨c + p + j.val, by omega⟩ : Fin N) := Fin.ext (by simp only [strideWindow]; omega)
  rw [e1, e2] at h
  exact h


theorem end_block_ker {N c p w l : ℕ} (hw : c + (p + w + 1) ≤ N)
    {P : Matrix (Fin N) (Fin N) CohField} {R L : PowerSeries CohField} {χ : CohField}
    (B : CellBorderWindow (l := l) hw P R L χ)
    (G : (Matrix (Fin N) (Fin N) CohField)ˣ) (g : (PowerSeries CohField)ˣ)
    (hG : (G : Matrix (Fin N) (Fin N) CohField).IsLowerTriangular)
    (hgauge : regularWindowGauge hw G hG = Units.map (powerSeriesToeplitz (p + w)).toMonoidHom g)
    (v : Fin (w + 1) → CohField)
    (hρ : ∑ j : Fin (w + 1), PowerSeries.coeff (w - j.val) (L * (g : PowerSeries CohField)) * v j = 0)
    (i : Fin (w + 1)) :
    ∑ j : Fin (w + 1), normalizedInverse G P ⟨c + p + i.val, by omega⟩ ⟨c + p + j.val, by omega⟩ * v j =
      ∑ j : Fin (w + 1), normalizedInverse
        (Units.map (powerSeriesToeplitz (p + w)).toMonoidHom g) B.proper
          ⟨p + i.val, by omega⟩ ⟨p + j.val, by omega⟩ * v j := by
  set U := Units.map (powerSeriesToeplitz (p + w)).toMonoidHom g with hU
  have hlocal := normalized_regular_window hw G P hG B.before B.after
  rw [B.border, hgauge, normalized_sub_cell] at hlocal
  have hscale : normalizedInverse U (χ⁻¹ • coframeTensor (p + w) R L) =
      χ⁻¹ • normalizedInverse U (coframeTensor (p + w) R L) := by
    simp only [normalizedInverse, Matrix.mul_smul, Matrix.smul_mul]
  have htens : normalizedInverse U (coframeTensor (p + w) R L) =
      coframeTensor (p + w) ((↑g⁻¹ : PowerSeries CohField) * R) (L * (g : PowerSeries CohField)) :=
    power_series_toeplitz_mul_coframe_tensor (p + w) (↑g⁻¹ : PowerSeries CohField) R L ↑g
  have hent : ∀ j : Fin (w + 1),
      normalizedInverse G P ⟨c + p + i.val, by omega⟩ ⟨c + p + j.val, by omega⟩ =
        normalizedInverse U B.proper ⟨p + i.val, by omega⟩ ⟨p + j.val, by omega⟩ -
          χ⁻¹ * (PowerSeries.coeff (p + i.val) ((↑g⁻¹ : PowerSeries CohField) * R) *
            PowerSeries.coeff (w - j.val) (L * (g : PowerSeries CohField))) :=
    fun j => end_block_entry hw B G g hG hgauge i j
  simp only [hent, sub_mul, Finset.sum_sub_distrib]
  have : ∑ j : Fin (w + 1), χ⁻¹ * (PowerSeries.coeff (p + i.val) ((↑g⁻¹ : PowerSeries CohField) * R) *
      PowerSeries.coeff (w - j.val) (L * (g : PowerSeries CohField))) * v j = 0 := by
    have : ∀ j : Fin (w + 1), χ⁻¹ * (PowerSeries.coeff (p + i.val) ((↑g⁻¹ : PowerSeries CohField) * R) *
        PowerSeries.coeff (w - j.val) (L * (g : PowerSeries CohField))) * v j =
        (χ⁻¹ * PowerSeries.coeff (p + i.val) ((↑g⁻¹ : PowerSeries CohField) * R)) *
          (PowerSeries.coeff (w - j.val) (L * (g : PowerSeries CohField)) * v j) := by
      intro j; ring
    simp only [this, ← Finset.mul_sum, hρ, mul_zero]
  rw [this, sub_zero]

/-- **Regularity of the terminal block at `χ = ∞`.**  If the normalized proper block, the coefficients
of the two rank-one factors and the gauge entries omit the selected raw, and the cell's top quotient
`χ` has `|χ⁻¹| ≤ 1` there, then every entry of the terminal block of the normalized whole inverse is
regular at the selected raw. -/
theorem end_block_regular {N c p w l S : ℕ} (hw : c + (p + w + 1) ≤ N)
    {P : Matrix (Fin N) (Fin N) CohField} {R L : PowerSeries CohField} {χ : CohField}
    (B : CellBorderWindow (l := l) hw P R L χ)
    (G : (Matrix (Fin N) (Fin N) CohField)ˣ) (g : (PowerSeries CohField)ˣ)
    (hG : (G : Matrix (Fin N) (Fin N) CohField).IsLowerTriangular)
    (hgauge : regularWindowGauge hw G hG = Units.map (powerSeriesToeplitz (p + w)).toMonoidHom g)
    (hproper : ∀ i j : Fin (w + 1),
      centralInfinity S (normalizedInverse (Units.map (powerSeriesToeplitz (p + w)).toMonoidHom g)
        B.proper ⟨p + i.val, by omega⟩ ⟨p + j.val, by omega⟩) ≤ 1)
    (hout : ∀ i : Fin (w + 1),
      centralInfinity S (PowerSeries.coeff (p + i.val) ((↑g⁻¹ : PowerSeries CohField) * R)) ≤ 1)
    (hin : ∀ j : Fin (w + 1),
      centralInfinity S (PowerSeries.coeff (w - j.val) (L * (g : PowerSeries CohField))) ≤ 1)
    (hχ : centralInfinity S χ⁻¹ ≤ 1) (i j : Fin (w + 1)) :
    centralInfinity S (normalizedInverse G P ⟨c + p + i.val, by omega⟩ ⟨c + p + j.val, by omega⟩) ≤ 1 := by
  rw [end_block_entry hw B G g hG hgauge i j]
  refine (Valuation.map_sub _ _ _).trans (max_le (hproper i j) ?_)
  rw [Valuation.map_mul, Valuation.map_mul]
  calc centralInfinity S χ⁻¹ * (centralInfinity S (PowerSeries.coeff (p + i.val)
        ((↑g⁻¹ : PowerSeries CohField) * R)) * centralInfinity S (PowerSeries.coeff (w - j.val)
        (L * (g : PowerSeries CohField)))) ≤ 1 * (1 * 1) :=
      mul_le_mul' hχ (mul_le_mul' (hout i) (hin j))
    _ = 1 := by simp

end SkewRestorationBash
