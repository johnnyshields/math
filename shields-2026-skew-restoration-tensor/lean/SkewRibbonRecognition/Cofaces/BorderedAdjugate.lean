-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/BorderedAdjugate.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/BorderedAdjugate.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/BorderedAdjugate.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The whole adjugate of a bordered matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:ordinary-two-copy`, `ph:two-copy-equation`), the linear
algebra of the two-copy solve.

* `adjugate_bordered`: in native-plus-returned order `M = [[D, b], [c, d]]` with `D` invertible,
  `v₀ = (-D⁻¹ b, 1)`, `w₀ = (-c D⁻¹, 1)`, `R = d - c D⁻¹ b` and `K` the inverse `D⁻¹` embedded by
  zero on the returned port, the whole adjugate is `adj M = det D (v₀ w₀ + R K)`.  It holds for
  every `R`, including `R = 0`.
* `det_two_copy_blocks`: the fixed matrix `D₂ = [[D₀, 0, 0], [D₁, D₀, 0], [E₂, E₁, K₀]]` of the
  ordinary two-copy solve has `det D₂ = (det D₀)² det K₀`.
* `inv_two_copy_blocks_first_row`, `inv_two_copy_blocks_last_col`: its inverse is again block
  lower triangular, so a row of the inverse in the initial block is supported on the initial block
  and a column of the inverse in the final block on the final block.
* `adjugate_records`: from `adj M = Δ (v w + f K)` with `K_{o,τ} = 0`, the complete global records
  `G/g = v/v_o + f K_{·,τ}/(v_o w_τ)` and `C/g* = w/w_τ + f K_{o,·}/(v_o w_τ)`, both compensators
  retained for every `f`; off the compensator support the record is the null vector.  The same
  form is the one-column replacement identity of `ph:two-copy-equation`.
* `ordinary_two_copy_records`: for the bordered two-copy matrix the compensator column at a
  final-block extreme vanishes on the first two periods, so there the normalized record is
  `(v₀)_x / (v₀)_o`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

section Bordered

variable {K : Type*} [Field K] {m : Type*} [Fintype m] [DecidableEq m]

/-- The bordered matrix `[[D, b], [c, d]]` with one returned port. -/
def bordered (D : Matrix m m K) (b c : m → K) (d : K) : Matrix (m ⊕ Unit) (m ⊕ Unit) K :=
  fromBlocks D (of fun i _ => b i) (of fun _ j => c j) (of fun _ _ => d)

/-- The returned scalar `R = d - c D⁻¹ b`. -/
noncomputable def borderScalar (D : Matrix m m K) (b c : m → K) (d : K) : K :=
  d - c ⬝ᵥ (D⁻¹ *ᵥ b)

/-- The right null vector `v₀ = (-D⁻¹ b, 1)`. -/
noncomputable def borderRight (D : Matrix m m K) (b : m → K) : m ⊕ Unit → K :=
  Sum.elim (-(D⁻¹ *ᵥ b)) fun _ => 1

/-- The left null vector `w₀ = (-c D⁻¹, 1)`. -/
noncomputable def borderLeft (D : Matrix m m K) (c : m → K) : m ⊕ Unit → K :=
  Sum.elim (-(c ᵥ* D⁻¹)) fun _ => 1

/-- The inverse `D⁻¹` embedded by zero on the returned port. -/
noncomputable def borderInv (D : Matrix m m K) : Matrix (m ⊕ Unit) (m ⊕ Unit) K :=
  fromBlocks D⁻¹ 0 0 0

theorem adjugate_eq_det_smul_inv' {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n K)
    (h : IsUnit A.det) : adjugate A = A.det • A⁻¹ := by
  rw [inv_def, smul_smul, Ring.mul_inverse_cancel _ h, one_smul]

/-- **The whole adjugate of the bordered matrix.**  With `D` invertible,
`adj [[D, b], [c, d]] = det D (v₀ w₀ + R K)`. -/
theorem adjugate_bordered (D : Matrix m m K) (hD : IsUnit D.det) (b c : m → K) (d : K) :
    adjugate (bordered D b c d) = D.det • (vecMulVec (borderRight D b) (borderLeft D c) +
      borderScalar D b c d • borderInv D) := by
  set u := D⁻¹ *ᵥ b with hu
  set R := borderScalar D b c d with hR
  set L : Matrix (m ⊕ Unit) (m ⊕ Unit) K := fromBlocks D 0 (of fun _ j => c j) 1 with hL
  set Dg : Matrix (m ⊕ Unit) (m ⊕ Unit) K := diagonal (Sum.elim 1 fun _ => R) with hDg
  set A : Matrix (m ⊕ Unit) (m ⊕ Unit) K := fromBlocks 1 (of fun i _ => u i) 0 1 with hA
  have hDu : ∀ i, ∑ k, D i k * u k = b i := fun i => by
    have := congrFun (Matrix.mulVec_mulVec b D D⁻¹) i
    rw [mul_nonsing_inv D hD, Matrix.one_mulVec] at this
    rw [← this]; rfl
  have hcu : ∑ k, c k * u k = c ⬝ᵥ (D⁻¹ *ᵥ b) := rfl
  have hfac : bordered D b c d = L * (Dg * A) := by
    ext (i | i) (j | j) <;>
      simp [bordered, hL, hDg, hA, Matrix.mul_apply, Fintype.sum_sum_type, diagonal_apply,
        Matrix.one_apply, hDu]
    rw [hR, borderScalar, ← hcu]; ring
  -- the three adjugates
  have hdetL : L.det = D.det := by rw [hL, det_fromBlocks_zero₁₂, det_one, mul_one]
  set Linv : Matrix (m ⊕ Unit) (m ⊕ Unit) K :=
    fromBlocks D⁻¹ 0 (-((of fun _ j => c j) * D⁻¹)) 1 with hLinv
  have hDiD : ∀ i j, ∑ k, D⁻¹ i k * D k j = (1 : Matrix m m K) i j := fun i j => by
    rw [← Matrix.mul_apply, nonsing_inv_mul D hD]
  have hLinvL : Linv * L = 1 := by
    ext (i | i) (j | j) <;>
      simp [hLinv, hL, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hDiD,
        Finset.sum_mul, Matrix.neg_apply]
    · rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, hDiD, Matrix.one_apply]
      simp
  have hadjL : adjugate L = D.det • Linv := by
    rw [adjugate_eq_det_smul_inv' L (by rw [hdetL]; exact hD), hdetL,
      inv_eq_left_inv hLinvL]
  have hdetA : A.det = 1 := by rw [hA, det_fromBlocks_zero₂₁, det_one, det_one, mul_one]
  set Ainv : Matrix (m ⊕ Unit) (m ⊕ Unit) K := fromBlocks 1 (-(of fun i _ => u i)) 0 1
    with hAinvdef
  have hAinv : Ainv * A = 1 := by
    ext (i | i) (j | j) <;>
      simp [hAinvdef, hA, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hadjA : adjugate A = Ainv := by
    rw [adjugate_eq_det_smul_inv' A (by rw [hdetA]; exact isUnit_one), hdetA, one_smul,
      inv_eq_left_inv hAinv]
  have hadjDg : adjugate Dg = diagonal (Sum.elim (fun _ => R) 1) := by
    rw [hDg, adjugate_diagonal]
    congr 1
    funext x
    rcases x with i | i
    · rw [← Finset.mul_prod_erase _ _
        (show (Sum.inr () : m ⊕ Unit) ∈ Finset.univ.erase (Sum.inl i) by simp)]
      rw [Finset.prod_eq_one]
      · simp
      · intro x hx
        rcases x with x | x
        · simp
        · simp at hx
    · rw [Finset.prod_eq_one]
      · simp
      · intro x hx
        rcases x with x | x
        · simp
        · simp at hx
  rw [hfac, adjugate_mul_distrib, adjugate_mul_distrib, hadjL, hadjA, hadjDg,
    Matrix.mul_smul]
  congr 1
  ext (i | i) (j | j) <;>
    simp [hLinv, hAinvdef, borderInv, borderRight, borderLeft, Matrix.mul_apply,
      Fintype.sum_sum_type, diagonal_apply, Matrix.one_apply, vecMulVec_apply, Matrix.vecMul,
      dotProduct, Matrix.neg_apply, hu, Finset.mul_sum]
  all_goals ring_nf

end Bordered

section TwoCopy

variable {K : Type*} [Field K] {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
  [DecidableEq k]

/-- The fixed matrix of the ordinary two-copy solve, in increasing-period order. -/
def twoCopyBlocks (D₀ D₁ : Matrix n n K) (E₂ E₁ : Matrix k n K) (K₀ : Matrix k k K) :
    Matrix ((n ⊕ n) ⊕ k) ((n ⊕ n) ⊕ k) K :=
  fromBlocks (fromBlocks D₀ 0 D₁ D₀) 0 (of fun a b => Sum.elim (E₂ a) (E₁ a) b) K₀

/-- **`det D₂ = (det D₀)² det K₀`.** -/
theorem det_two_copy_blocks (D₀ D₁ : Matrix n n K) (E₂ E₁ : Matrix k n K) (K₀ : Matrix k k K) :
    (twoCopyBlocks D₀ D₁ E₂ E₁ K₀).det = D₀.det ^ 2 * K₀.det := by
  rw [twoCopyBlocks, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂]; ring

/-- The inverse of a block lower triangular matrix with invertible diagonal blocks is block lower
triangular: its upper right block is zero. -/
theorem inv_fromBlocks_zero₁₂_toBlocks₁₂ {l o : Type*} [Fintype l] [DecidableEq l] [Fintype o]
    [DecidableEq o] (A : Matrix l l K) (C : Matrix o l K) (D : Matrix o o K)
    (hA : IsUnit A.det) (hD : IsUnit D.det) :
    (fromBlocks A 0 C D)⁻¹ = fromBlocks A⁻¹ 0 (-(D⁻¹ * C * A⁻¹)) D⁻¹ := by
  exact inv_fromBlocks_zero₁₂_of_isUnit_iff A C D
    ⟨fun _ => (isUnit_iff_isUnit_det D).mpr hD, fun _ => (isUnit_iff_isUnit_det A).mpr hA⟩

/-- **The inverse row at column zero.**  A row of `D₂⁻¹` in the initial block vanishes off the
initial block. -/
theorem inv_two_copy_blocks_first_row (D₀ D₁ : Matrix n n K) (E₂ E₁ : Matrix k n K)
    (K₀ : Matrix k k K) (h₀ : IsUnit D₀.det) (hK : IsUnit K₀.det) (a : n) :
    (∀ b, (twoCopyBlocks D₀ D₁ E₂ E₁ K₀)⁻¹ (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inr b)) = 0) ∧
      ∀ b, (twoCopyBlocks D₀ D₁ E₂ E₁ K₀)⁻¹ (Sum.inl (Sum.inl a)) (Sum.inr b) = 0 := by
  have h00 : IsUnit (fromBlocks D₀ 0 D₁ D₀).det := by
    rw [det_fromBlocks_zero₁₂]; exact h₀.mul h₀
  rw [twoCopyBlocks, inv_fromBlocks_zero₁₂_toBlocks₁₂ _ _ _ h00 hK,
    inv_fromBlocks_zero₁₂_toBlocks₁₂ _ _ _ h₀ h₀]
  exact ⟨fun b => rfl, fun b => rfl⟩

/-- **The inverse column at the top.**  A column of `D₂⁻¹` in the final block vanishes off the
final block. -/
theorem inv_two_copy_blocks_last_col (D₀ D₁ : Matrix n n K) (E₂ E₁ : Matrix k n K)
    (K₀ : Matrix k k K) (h₀ : IsUnit D₀.det) (hK : IsUnit K₀.det) (c : k) :
    ∀ a, (twoCopyBlocks D₀ D₁ E₂ E₁ K₀)⁻¹ (Sum.inl a) (Sum.inr c) = 0 := by
  have h00 : IsUnit (fromBlocks D₀ 0 D₁ D₀).det := by
    rw [det_fromBlocks_zero₁₂]; exact h₀.mul h₀
  rw [twoCopyBlocks, inv_fromBlocks_zero₁₂_toBlocks₁₂ _ _ _ h00 hK]
  exact fun a => rfl

end TwoCopy

section Records

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The complete global records, both compensators retained.**  If the adjugate of `M` has the
rank-one-plus-correction form `adj M = Δ (v w + f K)` with `K` vanishing at the extreme pair
`(o, τ)`, `v_o ≠ 0`, `w_τ ≠ 0` and `Δ ≠ 0`, then the column of `adj M` at `τ` normalized at `o` is
`v / v_o + f K_{·,τ} / (v_o w_τ)`, and the row at `o` normalized at `τ` is
`w / w_τ + f K_{o,·} / (v_o w_τ)`.  This holds for every `f`. -/
theorem adjugate_records (M : Matrix ι ι K) (Δ f : K) (v w : ι → K) (Kc : Matrix ι ι K)
    (hadj : adjugate M = Δ • (vecMulVec v w + f • Kc)) (o τ : ι) (hK : Kc o τ = 0)
    (hΔ : Δ ≠ 0) (hv : v o ≠ 0) (hw : w τ ≠ 0) :
    (∀ x, adjugate M x τ / adjugate M o τ = v x / v o + f * Kc x τ / (v o * w τ)) ∧
      ∀ y, adjugate M o y / adjugate M o τ = w y / w τ + f * Kc o y / (v o * w τ) := by
  have e : ∀ x y, adjugate M x y = Δ * (v x * w y + f * Kc x y) := fun x y => by
    rw [hadj]; simp [vecMulVec_apply]
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [e, e, hK, mul_zero, add_zero]; field_simp
  · rw [e, e, hK, mul_zero, add_zero]; field_simp

/-- **The records off the compensator support.**  Where the compensator column vanishes, the
normalized record is the normalized null vector: `(adj M)_{x,τ} / (adj M)_{o,τ} = v_x / v_o`. -/
theorem adjugate_record_off_support (M : Matrix ι ι K) (Δ f : K) (v w : ι → K)
    (Kc : Matrix ι ι K) (hadj : adjugate M = Δ • (vecMulVec v w + f • Kc)) (o τ : ι)
    (hK : Kc o τ = 0) (hΔ : Δ ≠ 0) (hv : v o ≠ 0) (hw : w τ ≠ 0) (x : ι) (hx : Kc x τ = 0) :
    adjugate M x τ / adjugate M o τ = v x / v o := by
  rw [(adjugate_records M Δ f v w Kc hadj o τ hK hΔ hv hw).1 x, hx, mul_zero, zero_div,
    add_zero]

/-- The row form of `adjugate_record_off_support`. -/
theorem adjugate_record_off_support_row (M : Matrix ι ι K) (Δ f : K) (v w : ι → K)
    (Kc : Matrix ι ι K) (hadj : adjugate M = Δ • (vecMulVec v w + f • Kc)) (o τ : ι)
    (hK : Kc o τ = 0) (hΔ : Δ ≠ 0) (hv : v o ≠ 0) (hw : w τ ≠ 0) (y : ι) (hy : Kc o y = 0) :
    adjugate M o y / adjugate M o τ = w y / w τ := by
  rw [(adjugate_records M Δ f v w Kc hadj o τ hK hΔ hv hw).2 y, hy, mul_zero, zero_div,
    add_zero]

end Records

/-! ### The ordinary two-copy solve -/

section OrdinaryTwoCopy

variable {K : Type*} [Field K] {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
  [DecidableEq k]

/-- **`ph:ordinary-two-copy`, the block structure.**  For the two-copy fixed matrix
`D₂ = [[D₀, 0, 0], [D₁, D₀, 0], [E₂, E₁, K₀]]` bordered by the returned port, the whole adjugate is
`det D₂ (v₀ w₀ + R₂ K)` with `det D₂ = (det D₀)² det K₀`, and the compensator `K` vanishes between
every initial-block index `a` and every non-final-block index, in both directions, so at the
initial-block extreme `o = a` and every first- or second-period index `x` the normalized record
is `(v₀)_x / (v₀)_o`. -/
theorem ordinary_two_copy_records (D₀ D₁ : Matrix n n K) (E₂ E₁ : Matrix k n K)
    (K₀ : Matrix k k K) (h₀ : IsUnit D₀.det) (hK : IsUnit K₀.det)
    (b c : (n ⊕ n) ⊕ k → K) (d : K) (a : n) (τ : k)
    (hv : borderRight (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) b (Sum.inl (Sum.inl (Sum.inl a))) ≠ 0)
    (hw : borderLeft (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) c (Sum.inl (Sum.inr τ)) ≠ 0) :
    (twoCopyBlocks D₀ D₁ E₂ E₁ K₀).det = D₀.det ^ 2 * K₀.det ∧
      ∀ x : n ⊕ n,
        adjugate (bordered (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) b c d) (Sum.inl (Sum.inl x))
            (Sum.inl (Sum.inr τ)) /
          adjugate (bordered (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) b c d)
            (Sum.inl (Sum.inl (Sum.inl a))) (Sum.inl (Sum.inr τ)) =
          borderRight (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) b (Sum.inl (Sum.inl x)) /
            borderRight (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) b (Sum.inl (Sum.inl (Sum.inl a))) := by
  set D₂ := twoCopyBlocks D₀ D₁ E₂ E₁ K₀
  have hdet := det_two_copy_blocks D₀ D₁ E₂ E₁ K₀
  have hD₂ : IsUnit D₂.det := by rw [hdet]; exact (h₀.pow 2).mul hK
  refine ⟨hdet, fun x => ?_⟩
  have hcol := inv_two_copy_blocks_last_col D₀ D₁ E₂ E₁ K₀ h₀ hK τ
  exact adjugate_record_off_support _ _ _ _ _ _ (adjugate_bordered D₂ hD₂ b c d) _ _
    (by simp [borderInv]; exact hcol _) (isUnit_iff_ne_zero.mp hD₂) hv hw _
    (by simp [borderInv]; exact hcol _)

end OrdinaryTwoCopy

end SkewRibbonRecognition
