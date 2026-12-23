-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosPi.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosPi.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosPi.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosLow
import SkewRibbonRecognition.Completion.SelfEmptyHook

/-!
# The constant coefficient of the positive chart is nonzero

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer":
`p_{0,0} ≠ 0`.  By Cramer's rule the level-zero coefficient `x_0` of the column `0` of `C` solving
`(h_{b-c}) x = (h_{b-t})` satisfies `det(K₀) x_0 = det(K₀ with column 0 replaced by (h_{b-t}))`, a
Jacobi--Trudi determinant of `(C ∖ {0}) ∪ {t}` up to a sign (`cramer_col_zero`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

section cramer

variable {F : Type*} [Field F]

theorem cramer_first {k : ℕ} (A : Matrix (Fin k) (Fin k) F) (z x : Fin k → F) (hx : A *ᵥ x = z)
    (i : Fin k) : A.det * x i = (A.updateCol i z).det := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, ← hx, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul]
  simp [Matrix.smul_mulVec]

/-- A column replaced by the column of a new label is a column permutation of the sorted matrix. -/
theorem updateCol_jtMat {k : ℕ} (h : ℤ → F) {I C C' : Finset ℤ} (hI : I.card = k) (hC : C.card = k)
    (hC' : C'.card = k) (i : Fin k) (t : ℤ) (hcol : ∀ y, y ∈ C' ↔ y = t ∨ (y ∈ C ∧ y ≠ C.orderEmbOfFin hC i))
    (htC : t ∉ C) :
    ∃ ε : ℤˣ, ((jtMat h I C hI hC).updateCol i (fun a => h (I.orderEmbOfFin hI a - t))).det =
      (ε : F) * (jtMat h I C' hI hC').det := by
  classical
  let lab : Fin k → ℤ := fun b => if b = i then t else C.orderEmbOfFin hC b
  have hlab_mem : ∀ b, lab b ∈ C' := by
    intro b
    by_cases hb : b = i
    · simp only [lab, hb, if_true]; exact (hcol t).mpr (Or.inl rfl)
    · simp only [lab, hb, if_false]
      refine (hcol _).mpr (Or.inr ⟨C.orderEmbOfFin_mem hC b, ?_⟩)
      intro h'; exact hb ((C.orderEmbOfFin hC).injective h')
  have hlab_inj : Function.Injective lab := by
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · exfalso; simp only [lab, ha, hb, if_true, if_false] at hab
      exact htC (hab ▸ C.orderEmbOfFin_mem hC b)
    · exfalso; simp only [lab, ha, hb, if_true, if_false] at hab
      exact htC (hab.symm ▸ C.orderEmbOfFin_mem hC a)
    · simp only [lab, ha, hb, if_false] at hab
      exact (C.orderEmbOfFin hC).injective hab
  have hex : ∀ b, ∃ c, C'.orderEmbOfFin hC' c = lab b := by
    intro b
    have : lab b ∈ Set.range (C'.orderEmbOfFin hC') := by
      rw [Finset.range_orderEmbOfFin]; exact hlab_mem b
    exact this
  choose σf hσf using hex
  have hσinj : Function.Injective σf := by
    intro a b hab
    apply hlab_inj
    rw [← hσf a, ← hσf b, hab]
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσinj)
  have hmat : (jtMat h I C hI hC).updateCol i (fun a => h (I.orderEmbOfFin hI a - t)) =
      (jtMat h I C' hI hC').submatrix id σ := by
    ext a b
    simp only [Matrix.updateCol_apply, Matrix.submatrix_apply, id, jtMat, Matrix.of_apply]
    show _ = h (I.orderEmbOfFin hI a - C'.orderEmbOfFin hC' (σf b))
    rw [hσf b]
    by_cases hb : b = i
    · simp [lab, hb]
    · simp [lab, hb]
  refine ⟨Equiv.Perm.sign σ, ?_⟩
  rw [hmat, Matrix.det_permute']

end cramer

/-- **The core of `p_{0,0} ≠ 0`.**  Let `x` satisfy `(h_{a-e})_{a ∈ I, e ∈ C} (x_{e})_e = (h_{a-t})_a`.  If
`0 ∈ C`, `t ∉ C`, and the Jacobi--Trudi determinants of `(I, C)` and `(I, C ∖ {0} ∪ {t})` are
nonzero, then `x_0 ≠ 0`. -/
theorem coord_zero_ne_zero {F : Type*} [Field F] (h : ℤ → F) {I C : Finset ℤ} {k : ℕ} (hI : I.card = k)
    (hC : C.card = k) (hC0 : ∀ y ∈ C, 0 ≤ y) (h0C : 0 ∈ C) (t : ℤ) (htC : t ∉ C)
    (hdet : jtDet h I C ≠ 0) (hdet' : jtDet h I (insert t (C.erase 0)) ≠ 0) (x : ℕ → F)
    (hx : ∀ a ∈ I, ∑ e ∈ C, h (a - e) * x e.toNat = h (a - t)) : x 0 ≠ 0 := by
  classical
  have hkpos : 0 < k := by rw [← hC]; exact Finset.card_pos.mpr ⟨0, h0C⟩
  let i : Fin k := ⟨0, hkpos⟩
  have hi : C.orderEmbOfFin hC i = 0 := by
    rw [Finset.orderEmbOfFin_zero hC hkpos]
    exact le_antisymm (Finset.min'_le _ _ h0C) (le_min' _ _ _ fun y hy => hC0 y hy)
  have hC' : (insert t (C.erase 0)).card = k := by
    rw [Finset.card_insert_of_notMem (fun h' => htC (Finset.mem_of_mem_erase h')),
      Finset.card_erase_of_mem h0C, hC]
    omega
  set A := jtMat h I C hI hC with hA
  let xv : Fin k → F := fun b => x (C.orderEmbOfFin hC b).toNat
  have hAx : A *ᵥ xv = fun a => h (I.orderEmbOfFin hI a - t) := by
    funext a
    simp only [Matrix.mulVec, dotProduct, hA, jtMat, Matrix.of_apply, xv]
    rw [sum_orderEmb C hC (fun e => h (I.orderEmbOfFin hI a - e) * x e.toNat)]
    exact hx _ (I.orderEmbOfFin_mem hI a)
  have h1 := cramer_first A _ xv hAx i
  obtain ⟨ε, hε⟩ := updateCol_jtMat h hI hC hC' i t (fun y => by
    simp only [Finset.mem_insert, Finset.mem_erase, hi]
    constructor
    · rintro (rfl | ⟨h1, h2⟩); exacts [Or.inl rfl, Or.inr ⟨h2, h1⟩]
    · rintro (rfl | ⟨h1, h2⟩); exacts [Or.inl rfl, Or.inr ⟨h2, h1⟩]) htC
  rw [hε] at h1
  intro hx0
  have hxi : xv i = 0 := by simp only [xv, hi]; exact hx0
  rw [hxi, mul_zero] at h1
  have hd' : (jtMat h I (insert t (C.erase 0)) hI hC').det ≠ 0 := by
    rw [det_jtMat]; exact hdet'
  have : (ε : F) ≠ 0 := by
    rcases Int.units_eq_one_or ε with h1 | h1 <;> simp [h1]
  exact mul_ne_zero this hd' h1.symm

end SkewRibbonRecognition
