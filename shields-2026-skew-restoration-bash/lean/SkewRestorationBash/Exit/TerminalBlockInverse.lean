/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TerminalMatrixEnergy
import SkewRibbonPeriod.Response.GradientProduct

/-!
# The full inverse of a terminal block

For a connected terminal block with proper matrix `A`, border `b`, terminal row `v` and corner
`a`, the full matrix `[[a, v], [b, A]]` has negative inverse `P`.  Its terminal-input column is
`P e_S = -(1/χ) · (1, -A⁻¹ b)`, the coframe `R = 1 - Σ (A⁻¹ b)_c z^c` over the monic whole
`χ = a - v A⁻¹ b`, and its output-zero row is `e_0ᵗ P = -(1/χ) · (1, -v A⁻¹)`, the reflected
coframe over the same whole (`a13terminal:full-inverse`, `rs:terminal-matrix-energy`).  The
scalar form of the terminal energy follows entrywise.
-/

namespace SkewRestorationBash

open Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The full connected matrix of a block: corner `a`, terminal row `v`, border `b`, proper
matrix `A`, on the rows `S ⊕ I` and columns `0 ⊕ J`. -/
def blockFull (a : K) (v b : ι → K) (A : Matrix ι ι K) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) K :=
  Matrix.fromBlocks (Matrix.of fun _ _ => a) (Matrix.of fun _ j => v j)
    (Matrix.of fun i _ => b i) A

/-- The terminal-input column of the full inverse.  If `blockFull · y = -e_S`, then `y` is
`-(1/χ)` times the coframe vector `(1, -A⁻¹ b)`. -/
theorem terminal_column_solve (a : K) (v b : ι → K) (A : Matrix ι ι K) (hA : IsUnit A.det)
    (hχ : a - v ⬝ᵥ (A⁻¹ *ᵥ b) ≠ 0) (y : Unit ⊕ ι → K)
    (hy : blockFull a v b A *ᵥ y = fun s => if s = Sum.inl () then -1 else 0) :
    y (Sum.inl ()) = -1 / (a - v ⬝ᵥ (A⁻¹ *ᵥ b)) ∧
      ∀ i, y (Sum.inr i) = (A⁻¹ *ᵥ b) i / (a - v ⬝ᵥ (A⁻¹ *ᵥ b)) := by
  set y0 := y (Sum.inl ()) with hy0
  set y' : ι → K := fun i => y (Sum.inr i) with hy'
  have h1 : a * y0 + v ⬝ᵥ y' = -1 := by
    have := congrFun hy (Sum.inl ())
    simpa [blockFull, mulVec, dotProduct, Fintype.sum_sum_type, hy0, hy'] using this
  have h2 : ∀ i, b i * y0 + (A *ᵥ y') i = 0 := by
    intro i
    have := congrFun hy (Sum.inr i)
    simpa [blockFull, mulVec, dotProduct, Fintype.sum_sum_type, hy0, hy'] using this
  have h3 : A *ᵥ y' = -y0 • b := by
    funext i
    have := h2 i
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination this
  have h4 : y' = -y0 • (A⁻¹ *ᵥ b) := by
    have := congrArg (fun z => A⁻¹ *ᵥ z) h3
    simp only [mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec, mulVec_smul] at this
    simpa using this
  have h5 : y0 * (a - v ⬝ᵥ (A⁻¹ *ᵥ b)) = -1 := by
    rw [h4, dotProduct_smul] at h1
    simp only [smul_eq_mul, neg_mul] at h1
    linear_combination h1
  have h6 : y0 = -1 / (a - v ⬝ᵥ (A⁻¹ *ᵥ b)) := by
    field_simp
    linear_combination h5
  refine ⟨h6, fun i => ?_⟩
  have : y' i = -y0 * (A⁻¹ *ᵥ b) i := by rw [h4]; simp
  change y' i = _
  rw [this, h6]
  field_simp

/-- The output-zero row of the full inverse.  If `z · blockFull = -e_0ᵗ`, then `z` is `-(1/χ)`
times the reflected coframe vector `(1, -v A⁻¹)`. -/
theorem terminal_row_solve (a : K) (v b : ι → K) (A : Matrix ι ι K) (hA : IsUnit A.det)
    (hχ : a - v ⬝ᵥ (A⁻¹ *ᵥ b) ≠ 0) (z : Unit ⊕ ι → K)
    (hz : z ᵥ* blockFull a v b A = fun s => if s = Sum.inl () then -1 else 0) :
    z (Sum.inl ()) = -1 / (a - v ⬝ᵥ (A⁻¹ *ᵥ b)) ∧
      ∀ i, z (Sum.inr i) = (v ᵥ* A⁻¹) i / (a - v ⬝ᵥ (A⁻¹ *ᵥ b)) := by
  set z0 := z (Sum.inl ()) with hz0
  set z' : ι → K := fun i => z (Sum.inr i) with hz'
  have h1 : z0 * a + z' ⬝ᵥ b = -1 := by
    have := congrFun hz (Sum.inl ())
    simpa [blockFull, vecMul, dotProduct, Fintype.sum_sum_type, hz0, hz'] using this
  have h2 : ∀ j, z0 * v j + (z' ᵥ* A) j = 0 := by
    intro j
    have := congrFun hz (Sum.inr j)
    simpa [blockFull, vecMul, dotProduct, Fintype.sum_sum_type, hz0, hz'] using this
  have h3 : z' ᵥ* A = -z0 • v := by
    funext j
    have := h2 j
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination this
  have h4 : z' = -z0 • (v ᵥ* A⁻¹) := by
    have := congrArg (fun w => w ᵥ* A⁻¹) h3
    simp only [vecMul_vecMul, mul_nonsing_inv A hA, vecMul_one, smul_vecMul] at this
    simpa using this
  have h5 : z0 * (a - v ⬝ᵥ (A⁻¹ *ᵥ b)) = -1 := by
    have hb : (v ᵥ* A⁻¹) ⬝ᵥ b = v ⬝ᵥ (A⁻¹ *ᵥ b) := by
      rw [dotProduct_mulVec]
    rw [h4, smul_dotProduct, hb] at h1
    simp only [smul_eq_mul, neg_mul] at h1
    linear_combination h1
  have h6 : z0 = -1 / (a - v ⬝ᵥ (A⁻¹ *ᵥ b)) := by
    field_simp
    linear_combination h5
  refine ⟨h6, fun i => ?_⟩
  have : z' i = -z0 * (v ᵥ* A⁻¹) i := by rw [h4]; simp
  change z' i = _
  rw [this, h6]
  field_simp

/-- The terminal shift `T_L = e_L e_0ᵗ` on coordinates `0, …, L`. -/
def terminalShift (K : Type*) [Zero K] [One K] (L : ℕ) : Matrix (Fin (L + 1)) (Fin (L + 1)) K :=
  Matrix.of fun u v => if u = Fin.last L ∧ v = 0 then 1 else 0

theorem mul_terminalShift_mul {L : ℕ} (X Y : Matrix (Fin (L + 1)) (Fin (L + 1)) K)
    (a b : Fin (L + 1)) : (X * terminalShift K L * Y) a b = X a (Fin.last L) * Y 0 b := by
  have hXT : ∀ v : Fin (L + 1), (X * terminalShift K L) a v =
      X a (Fin.last L) * (if v = 0 then 1 else 0) := by
    intro v
    simp only [Matrix.mul_apply, terminalShift, Matrix.of_apply, ite_and]
    simp [mul_ite]
  simp only [Matrix.mul_apply (M := X * terminalShift K L), hXT]
  simp [mul_ite, ite_mul]

/-- **Scalar form of the terminal energy.**  If the differences of the node inverses on the
terminal block have terminal-input columns `-(g_j - g_*)/π` and output-zero rows
`-rev_L(c_j - c_*)/π`, the restricted matrix energy with `T_L = e_L e_0ᵗ` is, entry `(k, L-k)`,
the scalar energy `Σ_j (g_{j+1} - g_*)_k (c_{j+1} - c_j)_k = 0`. -/
theorem terminal_energy_scalar (L r : ℕ) (X : ℕ → Matrix (Fin (L + 1)) (Fin (L + 1)) K)
    (g c : ℕ → ℕ → K) (g' c' : ℕ → K) (p : K) (hp : p ≠ 0)
    (hcol : ∀ j (a : Fin (L + 1)), X j a (Fin.last L) = -(g j a - g' a) / p)
    (hrow : ∀ j (b : Fin (L + 1)), X j 0 b = -(c j (L - b) - c' (L - b)) / p)
    (hen : ∑ j ∈ Finset.range (r + 1),
      X (j + 1) * terminalShift K L * (X (j + 1) - X j) = 0) :
    ∀ k ≤ L, ∑ j ∈ Finset.range (r + 1), (g (j + 1) k - g' k) * (c (j + 1) k - c j k) = 0 := by
  intro k hk
  have h := congrFun (congrFun hen ⟨k, by omega⟩) ⟨L - k, by omega⟩
  rw [Matrix.sum_apply] at h
  simp only [mul_terminalShift_mul, Matrix.sub_apply, hcol, hrow, Matrix.zero_apply] at h
  have e : ∀ j ∈ Finset.range (r + 1),
      -(g (j + 1) k - g' k) / p *
        (-(c (j + 1) (L - (L - k)) - c' (L - (L - k))) / p -
          -(c j (L - (L - k)) - c' (L - (L - k))) / p) =
      (g (j + 1) k - g' k) * (c (j + 1) k - c j k) / p ^ 2 := by
    intro j _
    have : L - (L - k) = k := by omega
    simp only [this]
    field_simp
    ring
  rw [Finset.sum_congr rfl e, ← Finset.sum_div] at h
  have h2 : (∑ j ∈ Finset.range (r + 1), (g (j + 1) k - g' k) * (c (j + 1) k - c j k)) /
      p ^ 2 = 0 := h
  rcases div_eq_zero_iff.mp h2 with h3 | h3
  · exact h3
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h3) hp

/-- **Terminal components are literally native, from the matrix energy.**  Nodes `0, …, r+1` of a
board with a terminal component of monic whole `π ≠ 0` of span `L`, with node inverses on the
terminal block `P_j`, differences `X_j = P_j - P_*` having terminal-input columns
`-(g_j - g_*)/π` and output-zero rows `-rev_L(c_j - c_*)/π` (`terminal_column_solve`,
`terminal_row_solve`), a vanishing restricted matrix energy with `T_L = e_L e_0ᵗ`, equal
intrinsic products below `L`, and native exterior nodes: every node's coframes are native below
`L`, over a formally real field. -/
theorem terminal_native_of_matrix_energy [IsFormallyReal K] (L r : ℕ)
    (X : ℕ → Matrix (Fin (L + 1)) (Fin (L + 1)) K) (g c : ℕ → ℕ → K) (g' c' : ℕ → K) (p : K)
    (hp : p ≠ 0)
    (hg0 : ∀ j, g j 0 = 1) (hc0 : ∀ j, c j 0 = 1) (hg'0 : g' 0 = 1) (hc'0 : c' 0 = 1)
    (hcol : ∀ j (a : Fin (L + 1)), X j a (Fin.last L) = -(g j a - g' a) / p)
    (hrow : ∀ j (b : Fin (L + 1)), X j 0 b = -(c j (L - b) - c' (L - b)) / p)
    (hen : ∑ j ∈ Finset.range (r + 1),
      X (j + 1) * terminalShift K L * (X (j + 1) - X j) = 0)
    (hprod : ∀ j, j ≤ r + 1 → ∀ k < L,
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, g j q.1 * c j q.2 = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, g' q.1 * c' q.2)
    (hb0 : ∀ k, g 0 k = g' k) (hbr : ∀ k, g (r + 1) k = g' k) :
    ∀ k < L, ∀ j ≤ r + 1, g j k = g' k ∧ c j k = c' k :=
  terminal_components_native r L g c g' c' hg0 hc0 hg'0 hc'0 hprod
    (fun k hk => terminal_energy_scalar L r X g c g' c' p hp hcol hrow hen k hk.le) hb0 hbr

end SkewRestorationBash
