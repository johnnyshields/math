-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs4Sort.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs4Sort.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs4Sort.lean (dependency closure of the cell admission)
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Two value functions with the same order are sorted by one equivalence

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-activation` (`app:physical`),
"the common actual sorting signs".  If the row values `ρ` and the column values `κ` of a block
matrix induce the same order on the index type (`ρ x < ρ y ↔ κ x < κ y`), a single equivalence
`e : T ≃ Fin k` sorts rows and columns at once (`exists_common_equiv`), so the block matrix is the
sorted Jacobi-Trudi matrix with no sign (`det_eq_of_common_equiv`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- **One equivalence sorts both value lists.** -/
theorem exists_common_equiv {k : ℕ} (ρ κ : T → ℤ) (hρ : Function.Injective ρ)
    (hκ : Function.Injective κ) (hcard : Fintype.card T = k)
    (hiff : ∀ x y, ρ x < ρ y ↔ κ x < κ y) :
    ∃ (e : T ≃ Fin k) (hI : (Finset.univ.image ρ).card = k) (hC : (Finset.univ.image κ).card = k),
      ∀ x, (Finset.univ.image ρ).orderEmbOfFin hI (e x) = ρ x ∧
        (Finset.univ.image κ).orderEmbOfFin hC (e x) = κ x := by
  have hI : (Finset.univ.image ρ).card = k := by
    rw [Finset.card_image_of_injective _ hρ, Finset.card_univ, hcard]
  have hC : (Finset.univ.image κ).card = k := by
    rw [Finset.card_image_of_injective _ hκ, Finset.card_univ, hcard]
  set I := Finset.univ.image ρ
  set C := Finset.univ.image κ
  -- the rank equivalence of the row values
  have hmemI : ∀ x, ρ x ∈ I := fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hrange : ∀ i : Fin k, ∃ x, ρ x = I.orderEmbOfFin hI i := fun i => by
    have := Finset.orderEmbOfFin_mem I hI i
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp this
    exact ⟨x, hx⟩
  choose f hf using hrange
  have hfinj : Function.Injective f := fun i j h => by
    apply (I.orderEmbOfFin hI).injective
    rw [← hf i, ← hf j, h]
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hcard]⟩
  let e : T ≃ Fin k := (Equiv.ofBijective f hfbij).symm
  have he : ∀ x, I.orderEmbOfFin hI (e x) = ρ x := fun x => by
    have : f (e x) = x := (Equiv.ofBijective f hfbij).apply_symm_apply x
    rw [← hf (e x), this]
  refine ⟨e, hI, hC, fun x => ⟨he x, ?_⟩⟩
  have hmono : StrictMono fun i : Fin k => κ (e.symm i) := by
    intro i j hij
    have h1 : ρ (e.symm i) < ρ (e.symm j) := by
      have a1 := he (e.symm i)
      have a2 := he (e.symm j)
      simp only [Equiv.apply_symm_apply] at a1 a2
      rw [← a1, ← a2]
      exact (I.orderEmbOfFin hI).strictMono hij
    exact (hiff _ _).mp h1
  have huniq := Finset.orderEmbOfFin_unique hC (f := fun i : Fin k => κ (e.symm i))
    (fun i => by simp [C]) hmono
  have := congrFun huniq (e x)
  simpa using this.symm

/-- The block matrix is the sorted Jacobi-Trudi matrix. -/
theorem det_eq_of_common_equiv {R : Type*} [CommRing R] {k : ℕ} (h : ℤ → R) (ρ κ : T → ℤ)
    (hρ : Function.Injective ρ) (hκ : Function.Injective κ) (hcard : Fintype.card T = k)
    (hiff : ∀ x y, ρ x < ρ y ↔ κ x < κ y) :
    ∃ (hI : (Finset.univ.image ρ).card = k) (hC : (Finset.univ.image κ).card = k),
      (Matrix.of fun x y : T => h (ρ x - κ y)).det =
        (Matrix.of fun i j : Fin k => h ((Finset.univ.image ρ).orderEmbOfFin hI i -
          (Finset.univ.image κ).orderEmbOfFin hC j)).det := by
  obtain ⟨e, hI, hC, he⟩ := exists_common_equiv ρ κ hρ hκ hcard hiff
  refine ⟨hI, hC, ?_⟩
  rw [← Matrix.det_submatrix_equiv_self e.symm]
  congr 1
  ext i j
  have a := (he (e.symm i)).1
  have b := (he (e.symm j)).2
  simp only [Equiv.apply_symm_apply] at a b
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  rw [← a, ← b]

end SkewRibbonRecognition
