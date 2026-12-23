-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionJTBorder.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionJTBorder.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionJTBorder.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionJTBlocks
import Mathlib.GroupTheory.Perm.Fin

/-!
# A one-row, one-column border of a Jacobi--Trudi determinant

Formalizes the sorted-insertion signs of `shields-2026-skew-ribbon-recognition.tex`
(`rt:principal-star`, "The actual source blocks and endpoint records"): the bordered determinant
`det [[N, Q₀ e_y], [e_xᵀ P, H_{xy}]]` of the native matrix `N = JT(I, C)` with the port row `ρ`
and port column `γ` equals `(-1)^{α+β}` times the sorted Jacobi--Trudi determinant of
`I ∪ {ρ}`, `C ∪ {γ}`, where `α = #{b ∈ I : b < ρ}`, `β = #{c ∈ C : c < γ}`.  (In descending order
the exponent is `a_x + b_y` with `a_x = #{b ∈ I : b > ρ}`; the two exponents have the same parity
because `#I = #C`.)

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

variable {R : Type*} [CommRing R]

/-- Inserting `ρ ∉ I` into the sorted list of `I` places it at some position `p`, the others
keeping their order. -/
theorem exists_pos_insert {I : Finset ℤ} {k : ℕ} (hI : I.card = k) {ρ : ℤ}
    (hs : (insert ρ I).card = k + 1) :
    ∃ p : Fin (k + 1), (insert ρ I).orderEmbOfFin hs p = ρ ∧
      ∀ i : Fin k, (insert ρ I).orderEmbOfFin hs (p.succAbove i) = I.orderEmbOfFin hI i := by
  set e := (insert ρ I).orderEmbOfFin hs with he
  have hmem : ρ ∈ Set.range e := by
    rw [he, Finset.range_orderEmbOfFin]; simp
  obtain ⟨p, hp⟩ := hmem
  refine ⟨p, hp, fun i => ?_⟩
  have hmono : StrictMono fun i : Fin k => e (p.succAbove i) :=
    fun a b hab => e.strictMono (Fin.strictMono_succAbove p hab)
  have hmemI : ∀ i : Fin k, e (p.succAbove i) ∈ I := by
    intro i
    have h1 : e (p.succAbove i) ∈ insert ρ I := Finset.orderEmbOfFin_mem _ hs _
    rcases Finset.mem_insert.1 h1 with h | h
    · exact absurd (e.injective (h.trans hp.symm)) (Fin.succAbove_ne p i)
    · exact h
  exact congrFun (Finset.orderEmbOfFin_unique hI hmemI hmono) i

/-- The native matrix with one port row and one port column, port last. -/
noncomputable def jtBorder (h : ℤ → R) {k : ℕ} (I C : Finset ℤ) (hI : I.card = k)
    (hC : C.card = k) (ρ γ : ℤ) : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) R :=
  fromBlocks (Matrix.of fun i j => h (I.orderEmbOfFin hI i - C.orderEmbOfFin hC j))
    (Matrix.of fun i _ => h (I.orderEmbOfFin hI i - γ))
    (Matrix.of fun _ j => h (ρ - C.orderEmbOfFin hC j)) (Matrix.of fun _ _ => h (ρ - γ))

/-- The equivalence putting the port first. -/
def portFirst (k : ℕ) : Fin k ⊕ Unit ≃ Fin (k + 1) where
  toFun := Sum.elim Fin.succ fun _ => 0
  invFun := Fin.cases (Sum.inr ()) Sum.inl
  left_inv := by rintro (i | ⟨⟩) <;> simp
  right_inv := by intro i; cases i using Fin.cases <;> simp

/-- **Sorted insertion.**  The bordered determinant is `(-1)^{p+q}` times the sorted determinant
of the enlarged lists, `p`, `q` being the positions of the inserted row and column. -/
theorem det_jtBorder (h : ℤ → R) {k : ℕ} {I C : Finset ℤ} (hI : I.card = k) (hC : C.card = k)
    {ρ γ : ℤ} (hs : (insert ρ I).card = k + 1)
    (hs' : (insert γ C).card = k + 1) :
    ∃ p q : Fin (k + 1),
      (insert ρ I).orderEmbOfFin hs p = ρ ∧ (insert γ C).orderEmbOfFin hs' q = γ ∧
      (∀ i : Fin k, (insert ρ I).orderEmbOfFin hs (p.succAbove i) = I.orderEmbOfFin hI i) ∧
      (∀ j : Fin k, (insert γ C).orderEmbOfFin hs' (q.succAbove j) = C.orderEmbOfFin hC j) ∧
      (jtBorder h I C hI hC ρ γ).det =
        (-1) ^ ((p : ℕ) + (q : ℕ)) * jtDetK h (k + 1) (insert ρ I) (insert γ C) hs hs' := by
  obtain ⟨p, hp1, hp2⟩ := exists_pos_insert hI hs
  obtain ⟨q, hq1, hq2⟩ := exists_pos_insert hC hs'
  refine ⟨p, q, hp1, hq1, hp2, hq2, ?_⟩
  set S : Matrix (Fin (k + 1)) (Fin (k + 1)) R := Matrix.of fun i j =>
    h ((insert ρ I).orderEmbOfFin hs i - (insert γ C).orderEmbOfFin hs' j) with hS
  have h1 : (jtBorder h I C hI hC ρ γ).submatrix (portFirst k).symm (portFirst k).symm =
      S.submatrix p.cycleRange.symm q.cycleRange.symm := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [jtBorder, portFirst, hS, hp1, hq1, hp2, hq2]
  rw [← Matrix.det_submatrix_equiv_self (portFirst k).symm, h1]
  have h2 : (S.submatrix p.cycleRange.symm q.cycleRange.symm).det =
      (Equiv.Perm.sign p.cycleRange.symm : R) * (Equiv.Perm.sign q.cycleRange.symm : R) * S.det := by
    have := Matrix.det_permute' q.cycleRange.symm (S.submatrix p.cycleRange.symm id)
    have h3 := Matrix.det_permute p.cycleRange.symm S
    rw [show S.submatrix p.cycleRange.symm q.cycleRange.symm =
      (S.submatrix p.cycleRange.symm id).submatrix id q.cycleRange.symm from rfl, this, h3]
    ring
  rw [h2]
  simp only [Equiv.Perm.sign_symm, Fin.sign_cycleRange, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, pow_add]
  push_cast
  rfl

end SkewRibbonRecognition
