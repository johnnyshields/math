-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/JacobiFinset.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/JacobiFinset.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/JacobiFinset.lean (dependency closure of the cell admission)
import Shields.LinearAlgebra.Matrix.JacobiComplementaryMinor

/-!
# Jacobi's identity for finite sets of rows and columns

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`.  `Shields.det_mul_det_inv_submatrix`
stated for a row set `S` and a column set `T` of `Fin r`, with enumerations of `S`, `T` and of their
complements: the minor of `C` on `(S, T)` times `det A` restricted to the full pairing equals the
complementary minor of `A`.  This is the form needed for the native row and column lists of a
fixed block inside the polyphase matrix.

* `splitEquivOfSet`: `Fin k ⊕ Fin m ≃ Fin r` from enumerations of a set and its complement.
* `jacobi_finset`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

variable {R : Type*} [CommRing R] {r k m : ℕ}

/-- The equivalence `Fin k ⊕ Fin m ≃ Fin r` listing `S` first and its complement second. -/
def splitEquivOfSet (S : Finset (Fin r)) (e : Fin k ≃ S) (f : Fin m ≃ (Sᶜ : Finset (Fin r))) :
    Fin k ⊕ Fin m ≃ Fin r :=
  ((e.sumCongr (f.trans (Equiv.subtypeEquivRight (fun x => by simp)))).trans
    (Equiv.sumCompl (· ∈ S)))

theorem splitEquivOfSet_inl (S : Finset (Fin r)) (e : Fin k ≃ S) (f : Fin m ≃ (Sᶜ : Finset (Fin r)))
    (a : Fin k) : splitEquivOfSet S e f (Sum.inl a) = (e a : Fin r) := rfl

theorem splitEquivOfSet_inr (S : Finset (Fin r)) (e : Fin k ≃ S) (f : Fin m ≃ (Sᶜ : Finset (Fin r)))
    (b : Fin m) : splitEquivOfSet S e f (Sum.inr b) = (f b : Fin r) := rfl

/-- **Jacobi's complementary-minor identity for a row set and a column set.** -/
theorem jacobi_finset (A C : Matrix (Fin r) (Fin r) R) (hAC : A * C = 1)
    (S T : Finset (Fin r)) (eS : Fin k ≃ S) (eT : Fin k ≃ T)
    (fS : Fin m ≃ (Sᶜ : Finset (Fin r))) (fT : Fin m ≃ (Tᶜ : Finset (Fin r))) :
    (C.submatrix (fun a => (eS a : Fin r)) (fun a => (eT a : Fin r))).det *
        (A.submatrix (splitEquivOfSet T eT fT) (splitEquivOfSet S eS fS)).det =
      (A.submatrix (fun b => (fT b : Fin r)) (fun b => (fS b : Fin r))).det := by
  have h := Shields.det_mul_det_inv_submatrix (k := k) (m := m) (N := r) A C hAC
    (splitEquivOfSet S eS fS) (splitEquivOfSet T eT fT)
  exact h

end SkewRibbonRecognition.Comparison
