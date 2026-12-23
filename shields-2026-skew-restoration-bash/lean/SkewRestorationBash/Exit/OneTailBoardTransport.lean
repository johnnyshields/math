/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymEmbedRange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Transporting a board along equal flag ranges

Two flag embeddings with the same range differ by an equivalence of their index types.  An
inverse of the raw submatrix on one pair of flag lists therefore gives an inverse on the other, and
the embedded negative inverses agree.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {ι I C I' C' K : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C] [Fintype I'] [DecidableEq I'] [Fintype C'] [DecidableEq C']
  [Field K]

/-- An embedding is determined, up to an equivalence of index types, by its range. -/
noncomputable def embeddingRangeEquiv {X Y ι : Type*} (a : X ↪ ι) (b : Y ↪ ι)
    (h : Set.range a = Set.range b) : X ≃ Y :=
  (Equiv.ofInjective a a.injective).trans
    ((Equiv.subtypeEquivProp (show (fun x => x ∈ Set.range a) = fun x => x ∈ Set.range b from by
      funext x; rw [h])).trans (Equiv.ofInjective b b.injective).symm)

theorem embeddingRangeEquiv_spec {X Y ι : Type*} (a : X ↪ ι) (b : Y ↪ ι)
    (h : Set.range a = Set.range b) (x : X) : b (embeddingRangeEquiv a b h x) = a x := by
  have h2 : Equiv.ofInjective b b.injective (embeddingRangeEquiv a b h x) =
      Equiv.subtypeEquivProp (show (fun x => x ∈ Set.range a) = fun x => x ∈ Set.range b from by
        funext x; rw [h]) (Equiv.ofInjective a a.injective x) := by
    simp only [embeddingRangeEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val h2

/-- **Board transport.**  An inverse of the raw submatrix on flag lists `(r, c)` gives one on any
flag lists with the same ranges, with the same embedded negative inverse. -/
theorem board_transport (H : Matrix ι ι K) (r : I ↪ ι) (c : C ↪ ι) (V : Matrix C I K)
    (hAV : H.submatrix r c * V = 1) (hVA : V * H.submatrix r c = 1)
    (r' : I' ↪ ι) (c' : C' ↪ ι) (hr : Set.range r = Set.range r')
    (hc : Set.range c = Set.range c') :
    ∃ V' : Matrix C' I' K, H.submatrix r' c' * V' = 1 ∧ V' * H.submatrix r' c' = 1 ∧
      embeddedNegativeInverse r' c' V' = embeddedNegativeInverse r c V := by
  set eI := embeddingRangeEquiv r r' hr with heI
  set eC := embeddingRangeEquiv c c' hc with heC
  have hr' : ∀ i, r' (eI i) = r i := fun i => embeddingRangeEquiv_spec r r' hr i
  have hc' : ∀ j, c' (eC j) = c j := fun j => embeddingRangeEquiv_spec c c' hc j
  have hM : H.submatrix r' c' = (H.submatrix r c).submatrix eI.symm eC.symm := by
    ext i j
    simp only [Matrix.submatrix_apply]
    rw [← hr' (eI.symm i), ← hc' (eC.symm j)]
    simp
  have hA1 : H.submatrix r' c' * V.submatrix eC.symm eI.symm = 1 := by
    rw [hM, Matrix.submatrix_mul_equiv, hAV, Matrix.submatrix_one_equiv]
  have hA2 : V.submatrix eC.symm eI.symm * H.submatrix r' c' = 1 := by
    rw [hM, Matrix.submatrix_mul_equiv, hVA, Matrix.submatrix_one_equiv]
  exact ⟨V.submatrix eC.symm eI.symm, hA1, hA2,
    (embedded_eq_of_range H r c V r' c' (V.submatrix eC.symm eI.symm) hr hc hAV hA2).symm⟩

end SkewRestorationBash
