-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/BlockMinors.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/BlockMinors.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/BlockMinors.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.EpsilonDet

/-!
# The lowest-order term of the block determinant

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "First responses and the unshifted
defect" (`app:physical`, `ph:first-grade`).

For a block matrix `[[A, U], [V, T]]` over cores `Fin q` and units `Fin m`, the matrix
`ε [[A, U], [V, T]] + ρ [[0, 0], [0, I]]` has, by `det_smul_add_smul`, determinant a sum over the
sets `S` of columns taken from `ρ I`; these lie among the units, so `ε`-degree at least `q`, and the
only term of degree `q` is `S = units`, whose mixed determinant is `det A`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open Finset Equiv Matrix

variable {R : Type*} [CommRing R] {q m : ℕ}

/-- The units `inr j` of the index type `Fin q ⊕ Fin m`. -/
def unitsSet (q m : ℕ) : Finset (Fin q ⊕ Fin m) := Finset.univ.image Sum.inr

/-- The `ρ`-part of the block matrix: the identity on the units, zero on the cores. -/
def unitDiag (R : Type*) [CommRing R] (q m : ℕ) : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R :=
  fromBlocks 0 0 0 1

theorem mixedDet_not_subset (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (S : Finset (Fin q ⊕ Fin m))
    (hS : ¬ S ⊆ unitsSet q m) : mixedDet M (unitDiag R q m) S = 0 := by
  unfold mixedDet
  refine Finset.sum_eq_zero fun σ _ => ?_
  have : ∏ i ∈ S, unitDiag R q m (σ i) i = 0 := by
    obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp hS
    refine Finset.prod_eq_zero hi ?_
    rcases i with i | j
    · unfold unitDiag
      rcases hσ : σ (Sum.inl i) with a | b <;> simp [hσ]
    · exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) hn
  rw [this]; simp

theorem mem_unitsSet {x : Fin q ⊕ Fin m} : x ∈ unitsSet q m ↔ ∃ j, x = Sum.inr j := by
  unfold unitsSet
  simp [eq_comm]

/-- **The mixed determinant over the units is the determinant of the core block.** -/
theorem mixedDet_units (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) :
    mixedDet M (unitDiag R q m) (unitsSet q m) = (M.toBlocks₁₁).det := by
  have hF : (fromBlocks M.toBlocks₁₁ 0 0 (1 : Matrix (Fin m) (Fin m) R)).det = M.toBlocks₁₁.det := by
    rw [det_fromBlocks_zero₂₁]; simp
  rw [← hF, Matrix.det_apply]
  unfold mixedDet
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  set T := unitsSet q m with hT
  set F : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R := fromBlocks M.toBlocks₁₁ 0 0 1 with hFdef
  have hTT : ∏ i ∈ T, F (σ i) i = ∏ i ∈ T, unitDiag R q m (σ i) i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨j, rfl⟩ := mem_unitsSet.mp hi
    rcases hσ : σ (Sum.inr j) with a | b <;> simp [hFdef, unitDiag, hσ]
  rw [← Finset.prod_mul_prod_compl T (fun i => F (σ i) i), hTT]
  by_cases hB : ∏ i ∈ T, unitDiag R q m (σ i) i = 0
  · rw [hB]; simp
  · congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hiT : i ∉ T := by simpa using hi
    have hcore : ∃ a, i = Sum.inl a := by
      rcases i with a | j
      · exact ⟨a, rfl⟩
      · exact absurd (mem_unitsSet.mpr ⟨j, rfl⟩) hiT
    obtain ⟨a, rfl⟩ := hcore
    -- `σ` fixes every unit, so it sends a core to a core
    have hfix : ∀ j, σ (Sum.inr j) = Sum.inr j := by
      intro j
      by_contra hne
      apply hB
      refine Finset.prod_eq_zero (mem_unitsSet.mpr ⟨j, rfl⟩) ?_
      rcases hσ : σ (Sum.inr j) with c | b
      · simp [unitDiag, hσ]
      · have : b ≠ j := fun h => hne (by rw [hσ, h])
        simp [unitDiag, hσ, this, Matrix.one_apply]
    rcases hσ : σ (Sum.inl a) with c | b
    · simp [hFdef, hσ, Matrix.toBlocks₁₁]
    · exfalso
      have := hfix b
      have h2 : σ (Sum.inr b) = σ (Sum.inl a) := by rw [this, hσ]
      exact Sum.inr_ne_inl (σ.injective h2)

open Polynomial in
/-- The block matrix `ε M + ρ [[0, 0], [0, I]]` over `R[ε]`. -/
noncomputable def epsBlock (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (ρ : R) :
    Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R[X] :=
  (X : R[X]) • M.map Polynomial.C + Polynomial.C ρ • unitDiag R[X] q m

open Polynomial in
theorem mixedDet_map_C (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (S : Finset (Fin q ⊕ Fin m)) :
    mixedDet (M.map Polynomial.C) (unitDiag R[X] q m) S =
      Polynomial.C (mixedDet M (unitDiag R q m) S) := by
  have hU : unitDiag R[X] q m = (unitDiag R q m).map Polynomial.C := by
    unfold unitDiag
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply, Matrix.fromBlocks]
  unfold mixedDet
  rw [hU, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [zsmul_eq_mul, map_mul, map_prod, map_intCast, Matrix.map_apply]

theorem card_unitsSet : (unitsSet q m).card = m := by
  unfold unitsSet
  rw [Finset.card_image_of_injective _ Sum.inr_injective]; simp

open Polynomial in
theorem coeff_det_epsBlock (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (ρ : R) (k : ℕ) :
    (epsBlock M ρ).det.coeff k =
      ∑ S : Finset (Fin q ⊕ Fin m),
        if k = q + m - S.card then ρ ^ S.card * mixedDet M (unitDiag R q m) S else 0 := by
  unfold epsBlock
  rw [det_smul_add_smul, Polynomial.finset_sum_coeff]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mixedDet_map_C, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have e : (X : R[X]) ^ (q + m - S.card) * Polynomial.C ρ ^ S.card *
      Polynomial.C (mixedDet M (unitDiag R q m) S) =
      Polynomial.C (ρ ^ S.card * mixedDet M (unitDiag R q m) S) * X ^ (q + m - S.card) := by
    simp only [map_mul, map_pow]; ring
  rw [e, Polynomial.coeff_C_mul_X_pow]

open Polynomial in
/-- **Below degree `q` the block determinant vanishes.** -/
theorem coeff_det_epsBlock_lt (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (ρ : R) {k : ℕ}
    (hk : k < q) : (epsBlock M ρ).det.coeff k = 0 := by
  rw [coeff_det_epsBlock]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : S ⊆ unitsSet q m
  · have := Finset.card_le_card hS
    rw [card_unitsSet] at this
    rw [if_neg (by omega)]
  · rw [mixedDet_not_subset M S hS]; simp

open Polynomial in
/-- **The degree `q` coefficient of the block determinant is `ρ^m det A`.** -/
theorem coeff_det_epsBlock_q (M : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) R) (ρ : R) :
    (epsBlock M ρ).det.coeff q = ρ ^ m * (M.toBlocks₁₁).det := by
  rw [coeff_det_epsBlock]
  rw [Finset.sum_eq_single (unitsSet q m)]
  · rw [if_pos (by rw [card_unitsSet]; omega), card_unitsSet, mixedDet_units]
  · intro S _ hS
    by_cases hsub : S ⊆ unitsSet q m
    · have hc : S.card ≠ m := fun h => hS (Finset.eq_of_subset_of_card_le hsub (by
        rw [card_unitsSet, h]))
      have := Finset.card_le_card hsub
      rw [card_unitsSet] at this
      rw [if_neg (by omega)]
    · rw [mixedDet_not_subset M S hsub]; simp
  · simp

end SkewRibbonRecognition.Endpoints
