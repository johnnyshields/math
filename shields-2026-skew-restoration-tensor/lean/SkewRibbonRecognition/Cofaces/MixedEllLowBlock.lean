-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedEllLowBlock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedEllLowBlock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedEllLowBlock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.TwoCopyMatrix
import SkewRibbonRecognition.Cofaces.CofaceGeneric
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The inverse of the low block of a block-triangular Jacobi-Trudi matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation` (the identification
`ℓ_v(0) = η`): when `D₀ = (h(B₀ b - C₀ c))` has vanishing low-row/high-column block, the low-low
block `A` of `D₀⁻¹` is the inverse of the low-low block of `D₀`, and that block, read in the
decreasing enumerations of the low rows and the low columns, is the Jacobi-Trudi matrix of those
values.

* `jtG_lowBlock_inv`: the entry of `JT(ρ', κ')⁻¹` at the column `C₀ σ` and the row `B₀ b` is
  `(D₀⁻¹)_{σ b}`.
* `lowRows_card`, `lowCols_card`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {K : Type*} [Field K] {k : ℕ}

/-- The low row values of `B₀` at the threshold `v`. -/
def lowVals (B₀ : Fin k → ℤ) (v : ℤ) : Finset ℤ :=
  (Finset.univ.filter fun b => B₀ b ≤ v).image B₀

theorem mem_lowVals (B₀ : Fin k → ℤ) (v x : ℤ) :
    x ∈ lowVals B₀ v ↔ ∃ b, B₀ b = x ∧ B₀ b ≤ v := by
  simp only [lowVals, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨a, h1, h2⟩ <;> exact ⟨a, h2, h1⟩

theorem lowVals_card (B₀ : Fin k → ℤ) (hB : Function.Injective B₀) (v : ℤ) :
    (lowVals B₀ v).card = Fintype.card {b // B₀ b ≤ v} := by
  unfold lowVals
  rw [Finset.card_image_of_injective _ hB, Fintype.card_subtype]

/-- **The low block of the inverse.** -/
theorem jtG_lowBlock_inv (h : ℤ → K) (B₀ C₀ : Fin k → ℤ) (hB : Function.Injective B₀)
    (hC : Function.Injective C₀) (v : ℤ) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hzero : ∀ b c, B₀ b ≤ v → ¬ C₀ c ≤ v → h (B₀ b - C₀ c) = 0)
    (hdet : (jtG h B₀ C₀).det ≠ 0)
    {n : ℕ} (hnr : (lowVals B₀ v).card = n) (hnc : (lowVals C₀ v).card = n)
    (σ b : Fin k) (hσ : C₀ σ ≤ v) (hb : B₀ b ≤ v) (i j : Fin n)
    (hi : decEnum (lowVals B₀ v) hnr i = B₀ b) (hj : decEnum (lowVals C₀ v) hnc j = C₀ σ) :
    (jtG h (decEnum (lowVals B₀ v) hnr) (decEnum (lowVals C₀ v) hnc))⁻¹ j i =
      (jtG h B₀ C₀)⁻¹ σ b := by
  classical
  set D0 := jtG h B₀ C₀ with hD0
  letI : Invertible D0 := Matrix.invertibleOfIsUnitDet D0 (isUnit_iff_ne_zero.mpr hdet)
  let f : Fin k → ℕ := fun x => if B₀ x ≤ v then 1 else 0
  have htri : Matrix.BlockTriangular D0 f := by
    intro x y hxy
    simp only [f] at hxy
    by_cases hy : B₀ y ≤ v
    · rw [if_pos hy] at hxy; split_ifs at hxy <;> omega
    · by_cases hx : B₀ x ≤ v
      · simp only [hD0, jtG, Matrix.of_apply]; exact hzero x y hx ((hlo y).not.mp hy |> fun h' => by
          intro h''; exact hy ((hlo y).mpr h''))
      · rw [if_neg hy, if_neg hx] at hxy; omega
  have hinvtri := Matrix.blockTriangular_inv_of_blockTriangular htri
  have hz : ∀ x y : Fin k, B₀ x ≤ v → ¬ B₀ y ≤ v → D0⁻¹ x y = 0 := by
    intro x y hx hy
    apply hinvtri
    simp only [f]; rw [if_neg hy, if_pos hx]; exact Nat.zero_lt_one
  -- the low blocks
  let Lo := {b : Fin k // B₀ b ≤ v}
  let A : Matrix Lo Lo K := fun x y => D0 x.1 y.1
  let L : Matrix Lo Lo K := fun x y => D0⁻¹ x.1 y.1
  have hLA : L * A = 1 := by
    ext x y
    rw [Matrix.mul_apply]
    have h1 : (D0⁻¹ * D0) x.1 y.1 = (1 : Matrix (Fin k) (Fin k) K) x.1 y.1 := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
    rw [Matrix.mul_apply] at h1
    have h2 : ∑ z : Fin k, D0⁻¹ x.1 z * D0 z y.1 = ∑ z : Lo, L x z * A z y := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun z : Fin k => B₀ z ≤ v)]
      rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {z : Fin k // ¬ B₀ z ≤ v}))
        (fun z _ => by rw [hz x.1 z.1 x.2 z.2, zero_mul]), add_zero]
    rw [← h2, h1]
    simp only [Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_neg hxy, if_neg (fun e => hxy (Subtype.ext e))]
  have hAL : A * L = 1 := mul_eq_one_comm.mp hLA
  have hAinv : A⁻¹ = L := Matrix.inv_eq_right_inv hAL
  -- the enumerations
  have hrow : ∀ x, x ∈ lowVals B₀ v → ∃ y : Lo, B₀ y.1 = x := fun x hx =>
    let ⟨y, hy1, hy2⟩ := (mem_lowVals B₀ v x).mp hx; ⟨⟨y, hy2⟩, hy1⟩
  have hcol : ∀ x, x ∈ lowVals C₀ v → ∃ y : Lo, C₀ y.1 = x := fun x hx =>
    let ⟨y, hy1, hy2⟩ := (mem_lowVals C₀ v x).mp hx; ⟨⟨y, (hlo y).mpr hy2⟩, hy1⟩
  let er : Fin n → Lo := fun i => (hrow _ (decEnum_mem _ hnr i)).choose
  let ec : Fin n → Lo := fun j => (hcol _ (decEnum_mem _ hnc j)).choose
  have her : ∀ i, B₀ (er i).1 = decEnum (lowVals B₀ v) hnr i := fun i =>
    (hrow _ (decEnum_mem _ hnr i)).choose_spec
  have hec : ∀ j, C₀ (ec j).1 = decEnum (lowVals C₀ v) hnc j := fun j =>
    (hcol _ (decEnum_mem _ hnc j)).choose_spec
  have her_inj : Function.Injective er := fun i i' hii => by
    have := her i; rw [hii, her i'] at this
    exact (decEnum_strictAnti _ hnr).injective this.symm
  have hec_inj : Function.Injective ec := fun i i' hii => by
    have := hec i; rw [hii, hec i'] at this
    exact (decEnum_strictAnti _ hnc).injective this.symm
  have hcardLo : Fintype.card Lo = n := by
    rw [← hnr, lowVals_card B₀ hB]
  have her_bij : Function.Bijective er := by
    refine (Fintype.bijective_iff_injective_and_card er).mpr ⟨her_inj, ?_⟩
    rw [Fintype.card_fin, hcardLo]
  have hec_bij : Function.Bijective ec := by
    refine (Fintype.bijective_iff_injective_and_card ec).mpr ⟨hec_inj, ?_⟩
    rw [Fintype.card_fin, hcardLo]
  let Er := Equiv.ofBijective er her_bij
  let Ec := Equiv.ofBijective ec hec_bij
  have hJT : jtG h (decEnum (lowVals B₀ v) hnr) (decEnum (lowVals C₀ v) hnc) =
      A.submatrix Er Ec := by
    ext x y
    simp only [jtG, Matrix.of_apply]
    change _ = h (B₀ (er x).1 - C₀ (ec y).1)
    rw [her, hec]
  rw [hJT, Matrix.inv_submatrix_equiv, Matrix.submatrix_apply, hAinv]
  have e1 : Er i = ⟨b, hb⟩ := by
    apply Subtype.ext
    apply hB
    change B₀ (er i).1 = B₀ b
    rw [her, hi]
  have e2 : Ec j = ⟨σ, (hlo σ).mpr hσ⟩ := by
    apply Subtype.ext
    apply hC
    change C₀ (ec j).1 = C₀ σ
    rw [hec, hj]
  rw [e1, e2]

end SkewRibbonRecognition
