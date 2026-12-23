/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedProductNoncancellation
import SkewCornerDescent.Matrix.OriginalResidueResponses
import SkewCornerDescent.Matrix.OriginalHessenberg

/-!
# Physical gain transport for the first coframe product birth

The retained solve at the actual least columns keeps the same original creation vector.
Eliminating the proper parts of selected components and complete regular intervening
blocks gives the genuine transported crossing in `rs:coframe-birth`.
-/

open scoped BigOperators MonomialOrder

namespace SkewRestorationBash

section PlacedForwardResponse

open scoped Matrix
open CornerGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
attribute [local instance] Classical.propDecidable

variable {E ι κ : Type*} [CommRing E] [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Eliminate the entire regular proper solve from a genuine vector equation. The
retained vector, not an independently normalized copy of it, is unchanged. -/
theorem birth_retained_response_mulVec (A : Matrix ι ι E) (B : Matrix ι κ E)
    (C : Matrix κ ι E) (D : Matrix κ κ E) [Invertible D]
    (x : ι → E) (y : κ → E)
    (hz : ∀ i, (Matrix.fromBlocks A B C D *ᵥ Sum.elim x y) (.inr i) = 0) (i : ι) :
    (retainedResponse A B C D *ᵥ x) i = (Matrix.fromBlocks A B C D *ᵥ Sum.elim x y) (.inl i) := by
  have hright : C *ᵥ x + D *ᵥ y = 0 := by
    funext i
    simpa only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.zero_apply]
      using hz i
  have hy : D *ᵥ y = -(C *ᵥ x) := eq_neg_of_add_eq_zero_right hright
  have he := congrArg (fun v => ⅟D *ᵥ v) hy
  rw [Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec, Matrix.mulVec_neg] at he
  unfold retainedResponse
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  symm
  calc
    _ = (A *ᵥ x) i + (B *ᵥ y) i := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr]
    _ = _ := by rw [he, Matrix.mulVec_neg, Pi.neg_apply, Pi.sub_apply, sub_eq_add_neg]

variable {D : Diagram} {hD : IsConnectedSkew D} (c : SelectedCoordinate D hD)

/-- The actual complete creation vector satisfies the genuine compressed equations
at all physical selected rows. Its retained entries are its original least-column
outputs with the same physical zero column. -/
theorem selected_birth_original_retained_solve {n : ℕ} (P : Profile n)
    (g : Fin (n + 1) → actualField)
    (hsolve : ∀ i : Fin n, (((jtMatrix P.xi P.zeta).map originalMap) *ᵥ g) i.succ = 0)
    (a : OriginalSelectedBlocks (hD := hD) P) :
    ((((c.originalLocalResponse P).map c.regularEmbedding) *ᵥ
      (fun b => g (originalColSplitEquiv (hD := hD) P (.inl b)))) (some a)) = 0 := by
  classical
  let M := originalSplitMatrix (hD := hD) P
  let B := originalRemovedMatrix (hD := hD) P
  let er := originalRowSplitEquiv (hD := hD) P
  let ec := originalColSplitEquiv (hD := hD) P
  let x := fun b => g (ec (.inl b))
  let y := fun b => g (ec (.inr b))
  let V := (jtMatrix P.xi P.zeta).map originalMap
  have hvec (i : Option (OriginalSelectedBlocks (hD := hD) P) ⊕
      OriginalRemainingIndices (hD := hD) P) :
      ((M.map originalMap) *ᵥ Sum.elim x y) i = (V *ᵥ g) (er i) := by
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    let term : Fin (n + 1) → actualField := fun j => V (er i) j * g j
    calc
      _ = ∑ b, term (ec b) := by
        apply Finset.sum_congr rfl
        intro j _
        cases j <;> rfl
      _ = ∑ j, term j := ec.sum_comp term
      _ = _ := rfl
  let := SelectedCoordinate.regularEmbeddedMatrixInverse c B (not_dvd_originalRemovedMatrix P)
  have hR : (c.originalLocalResponse P).map c.regularEmbedding =
      retainedResponse (M.toBlocks₁₁.map originalMap) (M.toBlocks₁₂.map originalMap)
        (M.toBlocks₂₁.map originalMap) (B.map originalMap) :=
    c.localRetainedResponse_embedding M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ B
      (not_dvd_originalRemovedMatrix P)
  change ((c.originalLocalResponse P).map c.regularEmbedding *ᵥ x) (some a) = 0
  rw [hR]
  have hM : Matrix.fromBlocks (M.toBlocks₁₁.map originalMap) (M.toBlocks₁₂.map originalMap)
      (M.toBlocks₂₁.map originalMap) (B.map originalMap) = M.map originalMap := by
    have h : Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ B = M :=
      originalSplitMatrix_fromBlocks (hD := hD) P
    calc
      _ = (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ B).map originalMap := by
        ext i j
        cases i <;> cases j <;>
          simp only [Matrix.map_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      _ = _ := congrArg (fun N => N.map originalMap) h
  rw [birth_retained_response_mulVec _ _ _ _ x y ?_, hM, hvec]
  · change (V *ᵥ g) (originalRowSplitEquiv (hD := hD) P (.inl (some a))) = 0
    rw [originalRowSplitEquiv_selected]
    exact hsolve _
  · intro i
    rw [hM, hvec]
    change (V *ᵥ g) (originalRowSplitEquiv (hD := hD) P (.inr i)) = 0
    rw [originalRowSplitEquiv_removed]
    exact hsolve _

/-- A genuine retained crossing of distance above the selected span is the actual
highest raw plus a lower rational correction. This is valid after eliminating the
whole proper interval, including intervening regular blocks and scalar pivots. -/
theorem selected_birth_original_link_residue {n : ℕ} (P : Profile n)
    (b d : Option (OriginalSelectedBlocks (hD := hD) P)) (q : ℕ+) (hq : c.top < q)
    (hpos : P.xi (originalRowSplitEquiv (hD := hD) P (.inl b)) -
      P.zeta (originalColSplitEquiv (hD := hD) P (.inl d)) = (q : ℤ)) :
    ∃ a ∈ residueLowerField c.top q, c.regularResidue (c.originalLocalResponse P b d) =
      residueGenerator c.top ⟨q, ne_of_gt hq⟩ + a := by
  obtain ⟨a, ha, he⟩ := c.originalLocalResponse_residue_triangular P b d q hq hpos
  refine ⟨a, ha, ?_⟩
  rw [he, c.residueMap_other q (ne_of_gt hq)]
  rfl

/-- The negative of the genuine compressed crossing has the required sign,
already in the original common tied residue field of both readings. -/
theorem selected_birth_original_link_negative_leading {n : ℕ} (P : Profile n)
    (b d : Option (OriginalSelectedBlocks (hD := hD) P)) (q : ℕ+) (hq : c.top < q)
    (hpos : P.xi (originalRowSplitEquiv (hD := hD) P (.inl b)) -
      P.zeta (originalColSplitEquiv (hD := hD) P (.inl d)) = (q : ℤ)) :
    BirthLeadingPositive MonomialOrder.lex (birthPhysicalAlphabet c.top)
      (c.regularResidue (c.originalLocalResponse P b d)) := by
  obtain ⟨a, ha, he⟩ := selected_birth_original_link_residue c P b d q hq hpos
  rw [he, ← neg_neg a]
  simpa only [neg_add, neg_neg] using
    birth_physical_gain_leading c.top q hq (-a) ((residueLowerField c.top q).neg_mem ha)

end PlacedForwardResponse

end SkewRestorationBash
