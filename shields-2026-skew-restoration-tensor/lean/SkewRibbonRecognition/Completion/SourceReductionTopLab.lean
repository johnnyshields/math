-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTopLab.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTopLab.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTopLab.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionJTBlocks

/-!
# Labeled determinants and the sorted determinant of an entry function

For an entry function `g : ℤ → ℤ → R` (the entry in row label `x` and column label `y`) and finite
sets of labels `I`, `C` of a common size, `jtGen g I C` is the determinant of the matrix of `g` over
the two sets in ascending order, and `jtDetGen` is `0` when the sizes differ.  For `g x y = h (x - y)`
this is `jtDet h`.  A determinant over any index type whose rows and columns are labeled injectively
by `I` and `C` equals `jtGen g I C` up to a sign (`det_lab`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

variable {R : Type*} [CommRing R]

/-- The determinant of the entry function `g` over the ascending lists of `I` and `C`. -/
noncomputable def jtGen (g : ℤ → ℤ → R) {k : ℕ} (I C : Finset ℤ) (hI : I.card = k) (hC : C.card = k) :
    R :=
  (Matrix.of fun i j : Fin k => g (I.orderEmbOfFin hI i) (C.orderEmbOfFin hC j)).det

/-- `jtGen`, and `0` if the sizes differ. -/
noncomputable def jtDetGen (g : ℤ → ℤ → R) (I C : Finset ℤ) : R :=
  if hc : I.card = C.card then jtGen g I C rfl hc.symm else 0

theorem jtDet_eq_jtDetGen (h : ℤ → R) (I C : Finset ℤ) :
    jtDet h I C = jtDetGen (fun x y => h (x - y)) I C := rfl

theorem jtDetGen_eq (g : ℤ → ℤ → R) {k : ℕ} {I C : Finset ℤ} (hI : I.card = k) (hC : C.card = k) :
    jtDetGen g I C = jtGen g I C hI hC := by
  subst hI
  simp only [jtDetGen, hC.symm, dite_true]

theorem jtDetGen_congr {g g' : ℤ → ℤ → R} {I C : Finset ℤ}
    (h : ∀ x ∈ I, ∀ y ∈ C, g x y = g' x y) : jtDetGen g I C = jtDetGen g' I C := by
  unfold jtDetGen
  split_ifs with hc
  · unfold jtGen
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact h _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _)
  · rfl

theorem units_cast_mul_self (u : ℤˣ) : ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp

/-- **A labeled determinant is the sorted one up to a sign.** -/
theorem det_lab {κ : Type*} [Fintype κ] [DecidableEq κ] (g : ℤ → ℤ → R) (p q : κ → ℤ)
    (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ ε : R, ε * ε = 1 ∧
      (Matrix.of fun a b : κ => g (p a) (q b)).det =
        ε * jtDetGen g (Finset.univ.image p) (Finset.univ.image q) := by
  classical
  have hIc : (Finset.univ.image p).card = Fintype.card κ := by
    rw [Finset.card_image_of_injective _ hp]; simp
  have hCc : (Finset.univ.image q).card = Fintype.card κ := by
    rw [Finset.card_image_of_injective _ hq]; simp
  set I := Finset.univ.image p
  set C := Finset.univ.image q
  let e1 : κ ≃ I := Equiv.ofBijective (fun a => ⟨p a, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun a b h => hp (by simpa using h), fun ⟨y, hy⟩ => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy; exact ⟨a, rfl⟩⟩
  let e2 : κ ≃ C := Equiv.ofBijective (fun a => ⟨q a, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun a b h => hq (by simpa using h), fun ⟨y, hy⟩ => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy; exact ⟨a, rfl⟩⟩
  let φ : Fin (Fintype.card κ) ≃ κ := (I.orderIsoOfFin hIc).toEquiv.trans e1.symm
  let ψ : Fin (Fintype.card κ) ≃ κ := (C.orderIsoOfFin hCc).toEquiv.trans e2.symm
  have hφ : ∀ i, p (φ i) = I.orderEmbOfFin hIc i := by
    intro i
    have : e1 (φ i) = (I.orderIsoOfFin hIc).toEquiv i := by simp [φ]
    have h3 : ((e1 (φ i) : I) : ℤ) = p (φ i) := rfl
    rw [← h3, this]; simp
  have hψ : ∀ i, q (ψ i) = C.orderEmbOfFin hCc i := by
    intro i
    have : e2 (ψ i) = (C.orderIsoOfFin hCc).toEquiv i := by simp [ψ]
    have h3 : ((e2 (ψ i) : C) : ℤ) = q (ψ i) := rfl
    rw [← h3, this]; simp
  set L : Matrix κ κ R := Matrix.of fun a b => g (p a) (q b) with hL
  have hJ : jtGen g I C hIc hCc = (L.submatrix φ ψ).det := by
    unfold jtGen
    congr 1
    ext i j
    simp [hL, hφ, hψ]
  have hsub : L.submatrix φ ψ = (L.submatrix φ φ).submatrix id (ψ.trans φ.symm) := by
    ext i j; simp
  have hdet : (L.submatrix φ ψ).det =
      (Equiv.Perm.sign (ψ.trans φ.symm) : R) * L.det := by
    rw [hsub, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  refine ⟨(Equiv.Perm.sign (ψ.trans φ.symm) : R), ?_, ?_⟩
  · exact units_cast_mul_self _
  · rw [jtDetGen_eq g hIc hCc, hJ, hdet, ← mul_assoc, units_cast_mul_self, one_mul]

end SkewRibbonRecognition
