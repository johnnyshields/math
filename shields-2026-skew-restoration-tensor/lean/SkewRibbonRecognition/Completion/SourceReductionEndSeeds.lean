-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionEndSeeds.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionEndSeeds.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionEndSeeds.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionEndInverse
import SkewRibbonRecognition.Completion.SourceReductionRecords

/-!
# Endpoint seeds and selectors of a bordered source

Formalizes the bookkeeping of `shields-2026-skew-ribbon-recognition.tex` (`rt:principal-star`,
"The actual source blocks and endpoint records") around the native seeds `p_N = e₀ᵀ E_N`,
`q_N = E_N e_{Mr+v}`: the position-indexed inverse of a separated union in index form
(`jtMat_union_inv_nat`), selectors `rowSel p`, `colSel q` of the full bordered index type, and the
identification of `e_pᵀ E_N`, `E_N e_q` with the corresponding row and column of `N⁻¹`
(`rowSel_borderE`, `borderE_colSel`).  The two supports are the first and last diagonal blocks.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

variable {K : Type*} [Field K]

section indexForm

variable (h : ℤ → K) {I₁ I₂ C₁ C₂ : Finset ℤ}

/-- The inverse of a separated union in index form: `a = |I₁|`, positions below `a` form the first
block and positions from `a` on the last. -/
theorem jtMat_union_inv_nat (I C : Finset ℤ) (hIe : I = I₁ ∪ I₂) (hCe : C = C₁ ∪ C₂) {k : ℕ}
    (hI : I.card = k) (hC : C.card = k)
    (hIs : ∀ x ∈ I₁, ∀ y ∈ I₂, x < y) (hCs : ∀ x ∈ C₁, ∀ y ∈ C₂, x < y)
    (h1 : I₁.card = C₁.card) (h2 : I₂.card = C₂.card)
    (hz : ∀ x ∈ I₁, ∀ y ∈ C₂, h (x - y) = 0)
    (hA : IsUnit (jtMat h I₁ C₁ rfl h1.symm).det) (hD : IsUnit (jtMat h I₂ C₂ rfl h2.symm).det) :
    (∀ (i j : Fin k) (i' j' : Fin I₁.card), (i : ℕ) = i' → (j : ℕ) = j' →
        (jtMat h I C hI hC)⁻¹ i j = (jtMat h I₁ C₁ rfl h1.symm)⁻¹ i' j') ∧
    (∀ (i j : Fin k), (i : ℕ) < I₁.card → I₁.card ≤ (j : ℕ) → (jtMat h I C hI hC)⁻¹ i j = 0) ∧
    (∀ (i j : Fin k) (i' j' : Fin I₂.card), (i : ℕ) = I₁.card + i' → (j : ℕ) = I₁.card + j' →
        (jtMat h I C hI hC)⁻¹ i j = (jtMat h I₂ C₂ rfl h2.symm)⁻¹ i' j') := by
  subst hIe hCe
  obtain ⟨cI, cC⟩ := union_cards hIs hCs h1 h2
  obtain rfl : k = I₁.card + I₂.card := hI.symm.trans cI
  obtain ⟨e1, e2, e3⟩ := jtMat_union_inv h hIs hCs h1 h2 hz hA hD
  refine ⟨fun i j i' j' hi hj => ?_, fun i j hi hj => ?_, fun i j i' j' hi hj => ?_⟩
  · have hi' : i = Fin.castAdd I₂.card i' := Fin.ext (by simpa using hi)
    have hj' : j = Fin.castAdd I₂.card j' := Fin.ext (by simpa using hj)
    subst hi' hj'
    exact e1 i' j'
  · have hi' : i = Fin.castAdd I₂.card ⟨i, hi⟩ := Fin.ext (by simp)
    obtain ⟨j', hj'⟩ : ∃ j' : Fin I₂.card, j = Fin.natAdd I₁.card j' :=
      ⟨⟨j - I₁.card, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [hi', hj']
    exact e2 _ _
  · have hi' : i = Fin.natAdd I₁.card i' := Fin.ext (by simpa using hi)
    have hj' : j = Fin.natAdd I₁.card j' := Fin.ext (by simpa using hj)
    subst hi' hj'
    exact e3 i' j'

end indexForm

/-- A sum over `Fin k` supported on the first `a` positions is the sum over `Fin a`. -/
theorem sum_fin_lt {a k : ℕ} (hak : a ≤ k) (F : Fin a → K) :
    ∑ j : Fin k, (if hj : (j : ℕ) < a then F ⟨j, hj⟩ else 0) = ∑ j : Fin a, F j := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hak
  rw [Fin.sum_univ_add]
  simp

/-- A sum over `Fin (a + b)` supported on the last `b` positions is the sum over `Fin b`. -/
theorem sum_fin_ge {a b : ℕ} (F : Fin b → K) :
    ∑ j : Fin (a + b), (if hj : a ≤ (j : ℕ) then F ⟨j - a, by omega⟩ else 0) = ∑ j : Fin b, F j := by
  rw [Fin.sum_univ_add]
  have h1 : ∀ x : Fin a, ¬ (a ≤ ((Fin.castAdd b x : Fin (a + b)) : ℕ)) := fun x => by
    simp
  simp only [h1, dif_neg, not_false_eq_true, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dif_pos (by simp)]
  congr 1
  exact Fin.ext (by simp)

section selectors

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]

/-- The row selector `e_pᵀ` on the full index type `m ⊕ n` of a bordered matrix. -/
def rowSel (p : m ⊕ n) : Matrix Unit (m ⊕ n) R := Matrix.of fun _ i => if i = p then 1 else 0

/-- The column selector `e_q` on the full index type `m ⊕ n` of a bordered matrix. -/
def colSel (q : m ⊕ n) : Matrix (m ⊕ n) Unit R := Matrix.of fun i _ => if i = q then 1 else 0

theorem rowSel_mul (p : m ⊕ n) {l : Type*} (X : Matrix (m ⊕ n) l R) (j : l) :
    (rowSel (R := R) p * X) () j = X p j := by
  simp [rowSel, Matrix.mul_apply]

theorem mul_colSel {l : Type*} (q : m ⊕ n) (X : Matrix l (m ⊕ n) R) (i : l) :
    (X * colSel (R := R) q) i () = X i q := by
  simp [colSel, Matrix.mul_apply]

/-- **The left seed.**  `e_pᵀ E_N` is the row `p` of `N⁻¹`, padded by zero on the ports. -/
theorem rowSel_borderE (N : Matrix m m R) (p : m) (j : m ⊕ n) :
    (rowSel (R := R) (n := n) (Sum.inl p) * borderE N n) () j = Sum.elim (fun c => N⁻¹ p c) (fun _ => 0) j := by
  rw [rowSel_mul]
  rcases j with j | j <;> simp [borderE]

/-- **The right seed.**  `E_N e_q` is the column `q` of `N⁻¹`, padded by zero on the ports. -/
theorem borderE_colSel (N : Matrix m m R) (q : m) (i : m ⊕ n) :
    (borderE N n * colSel (R := R) (n := n) (Sum.inl q)) i () = Sum.elim (fun c => N⁻¹ c q) (fun _ => 0) i := by
  rw [mul_colSel]
  rcases i with i | i <;> simp [borderE]

end selectors

end SkewRibbonRecognition
