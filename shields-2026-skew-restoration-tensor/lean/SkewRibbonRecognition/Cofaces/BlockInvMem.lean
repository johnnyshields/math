-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/BlockInvMem.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/BlockInvMem.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/BlockInvMem.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.BaseSupport

/-!
# Entries of an inverse over a subfield

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): the inverse of a matrix whose entries lie
in a subfield `F` has entries in `F`, and the contact row of the inverse of a block lower
triangular matrix, read on the mark rows, has entries in `F` as soon as the mark block does.

* `matrix_inv_mem`: the inverse of an `F`-matrix has entries in `F`.
* `inv_entry_mem_of_block`: the block statement.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

/-- **The inverse of a matrix with entries in a subfield has entries in it.** -/
theorem matrix_inv_mem {K : Type*} [Field K] (F : Subfield K) {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ F) (hdet : M.det ≠ 0) (i j : n) :
    M⁻¹ i j ∈ F := by
  set M' : Matrix n n F := fun i j => ⟨M i j, hM i j⟩ with hM'
  have hmap : M'.map F.subtype = M := by ext i j; rfl
  have hdet' : M.det = F.subtype M'.det := by rw [← hmap, RingHom.map_det]; rfl
  have hadj : M.adjugate = M'.adjugate.map F.subtype := by
    rw [← hmap]; exact (F.subtype.map_adjugate M').symm
  rw [Matrix.inv_def, Matrix.smul_apply, hadj, Ring.inverse_eq_inv', smul_eq_mul, hdet']
  rw [← map_inv₀]
  exact F.mul_mem (M'.det⁻¹).2 (M'.adjugate i j).2

/-- **The mark block of the contact row of a block lower triangular inverse lies in a subfield.**
Let `D` be invertible, with `D_{β j} = 0` when `β ∉ p` and `j ∈ q`, `p` and `q` of equal size, and
with the `¬p × ¬q` block in `F`.  For `σ ∉ q` and `β ∉ p`, `(D⁻¹)_{σ β} ∈ F`. -/
theorem inv_entry_mem_of_block {K : Type*} [Field K] (F : Subfield K) {k : ℕ}
    (D : Matrix (Fin k) (Fin k) K) (hD : D.det ≠ 0) (p q : Fin k → Prop) [DecidablePred p]
    [DecidablePred q] (hcard : Fintype.card {β // p β} = Fintype.card {j // q j})
    (hz : ∀ β j, ¬ p β → q j → D β j = 0) (hF : ∀ β j, ¬ p β → ¬ q j → D β j ∈ F) {σ : Fin k}
    (hσ : ¬ q σ) {β : Fin k} (hβ : ¬ p β) : D⁻¹ σ β ∈ F := by
  classical
  have hcard' : Fintype.card {β // ¬ p β} = Fintype.card {j // ¬ q j} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard]
  set e : {j // ¬ q j} ≃ {b // ¬ p b} := Fintype.equivOfCardEq hcard'.symm
  set A : Matrix {b // ¬ p b} {b // ¬ p b} K := fun b b' => D b (e.symm b') with hAdef
  have hAF : ∀ b b', A b b' ∈ F := fun b b' => hF _ _ b.2 (e.symm b').2
  have hsplit : ∀ (f : Fin k → K), ∑ i, f i = ∑ i : {i // ¬ p i}, f i + ∑ i : {i // p i}, f i :=
    fun f => by
      rw [add_comm]; exact (Fintype.sum_subtype_add_sum_subtype p f).symm
  have hDu : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det]; exact isUnit_iff_ne_zero.mpr hD
  -- the block `A` is invertible: a left kernel vector extends by zero to one of `D`
  have hA : IsUnit A := by
    rw [← vecMul_injective_iff_isUnit]
    intro w₁ w₂ hw
    set w := w₁ - w₂ with hwdef
    have hw' : w₁ ᵥ* A = w₂ ᵥ* A := hw
    have hw0 : w ᵥ* A = 0 := by rw [hwdef, sub_vecMul, hw', sub_self]
    set W : Fin k → K := fun b => if h : ¬ p b then w ⟨b, h⟩ else 0 with hW
    have hWD : W ᵥ* D = 0 := by
      funext j
      simp only [vecMul, dotProduct, Pi.zero_apply]
      rw [hsplit]
      have h2 : ∑ i : {i // p i}, W i * D i j = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hW, i.2]
      rw [h2, add_zero]
      by_cases hj : q j
      · exact Finset.sum_eq_zero fun i _ => by rw [hz i j i.2 hj, mul_zero]
      · have := congrFun hw0 (e ⟨j, hj⟩)
        simp only [vecMul, dotProduct, hAdef, Pi.zero_apply, Equiv.symm_apply_apply] at this
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hW, i.2]
    have hW0 : W = 0 := (vecMul_injective_iff_isUnit.mpr hDu) (hWD.trans (zero_vecMul D).symm)
    have : w = 0 := by
      funext b
      have := congrFun hW0 b
      simpa [hW, b.2] using this
    exact sub_eq_zero.mp this
  have hAdet : A.det ≠ 0 := by
    have := (Matrix.isUnit_iff_isUnit_det A).mp hA
    exact isUnit_iff_ne_zero.mp this
  -- the contact row of `D⁻¹` on the mark rows solves `u A = e`
  set u : {b // ¬ p b} → K := fun b => D⁻¹ σ b with hu
  set v : {b // ¬ p b} → K := fun b' => if σ = (e.symm b').1 then 1 else 0 with hv
  have huA : u ᵥ* A = v := by
    funext b'
    have hj := (e.symm b').2
    have h1 : (D⁻¹ * D) σ (e.symm b') = if σ = (e.symm b').1 then 1 else 0 := by
      rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD), one_apply]
    rw [mul_apply, hsplit] at h1
    have h2 : ∑ i : {i // p i}, D⁻¹ σ i * D i (e.symm b') = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [inv_entry_eq_zero_of_block D hD p q hcard hz hσ i.2, zero_mul]
    rw [h2, add_zero] at h1
    simpa only [vecMul, dotProduct, hAdef, hu, hv] using h1
  have hu' : u = v ᵥ* A⁻¹ := by
    rw [← huA, vecMul_vecMul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hAdet), vecMul_one]
  have hmem : u ⟨β, hβ⟩ ∈ F := by
    rw [hu']
    simp only [vecMul, dotProduct, hv]
    refine F.sum_mem fun b' _ => ?_
    split_ifs
    · simpa using matrix_inv_mem F A hAF hAdet b' ⟨β, hβ⟩
    · simp
  exact hmem

end SkewRibbonRecognition
