/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.BoundaryRealization

/-!
# The fixed interior diagonal

A regular specialization of the single physical alphabet gives a nonzero
value of `eq:Z-zero` in `shields-2026-skew-ribbon-thickening.tex`.
-/

namespace SkewRibbonThickening.BoundaryResponse

open BoundaryBoard Matrix SkewCofactorIndependence SkewCoframeRigidity.RowCap
open scoped Matrix

private def diagTest (a j : ℤ) : ℚ := if j = 0 ∨ j = a then 1 else 0

private theorem testG_det {r : ℕ} {B : Period (r + 1)} (hb : B.Valid) :
    (G B (diagTest B.a) 0).det = 1 := by
  have ht : (G B (diagTest B.a) 0).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    have hh := hb.mono hij
    change diagTest B.a (0 * B.d + B.a + B.cut i - B.cut j) = 0
    simp [diagTest, show ¬ ((B.a : ℤ) + B.cut i - B.cut j = 0 ∨
      (B.a : ℤ) + B.cut i - B.cut j = B.a) by have := hb.pos; omega]
  rw [det_of_isUpperTriangular ht]
  have hd (i : Fin (r + 1)) : G B (diagTest B.a) 0 i i = 1 := by
    change diagTest B.a (0 * B.d + B.a + B.cut i - B.cut i) = 1
    simp [diagTest]
  simp [hd]

private def diagonalNumerator {R : Type*} [CommRing R] {r : ℕ} (B : Period (r + 1))
    (h : ℤ → R) : R :=
  let g := G B h 0
  let D := g.adjugate
  let δ := g.det
  h B.a * δ ^ 2 - (C B h 0 ⬝ᵥ (D *ᵥ A B h 0)) * δ -
    (C B h 1 ⬝ᵥ (D *ᵥ A B h (-1))) * δ +
    C B h 0 ⬝ᵥ ((D * G B h 1 * D) *ᵥ A B h (-1))

private theorem map_diagonalNumerator {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {r : ℕ} (B : Period (r + 1)) (h : ℤ → R) :
    f (diagonalNumerator B h) = diagonalNumerator B (f ∘ h) := by
  have hG (n : ℤ) : f.mapMatrix (G B h n) = G B (f ∘ h) n := rfl
  unfold diagonalNumerator
  simp only [map_add, map_sub, map_mul, map_pow, f.map_det,
    RingHom.map_dotProduct, RingHom.mapMatrix_apply] at *
  simp only [← RingHom.mapMatrix_apply] at hG ⊢
  simp_rw [show ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) v,
      f ∘ (M *ᵥ v) = f.mapMatrix M *ᵥ (f ∘ v) from fun M v => funext (f.map_mulVec M v)]
  simp only [map_mul, f.map_adjugate, hG]
  rfl

private theorem diagonalNumerator_eq {F : Type*} [Field F] {r : ℕ}
    (B : Period (r + 1)) (h : ℤ → F) (hg : (G B h 0).det ≠ 0) :
    diagonalNumerator B h = stream B h true true 0 * (G B h 0).det ^ 2 := by
  classical
  rw [Z_zero, Matrix.inv_def]
  simp only [diagonalNumerator, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mulVec, smul_smul, dotProduct_smul, smul_eq_mul]
  field_simp

/-- The actual degree-zero diagonal never vanishes identically at equal ends. -/
theorem equal_Z_zero_ne {r : ℕ} {B : Period (r + 1)} (hb : B.Valid) :
    stream B completeFrac true true 0 ≠ 0 := by
  let f : CompleteRing →+* ℚ := MvPolynomial.eval fun j : ℕ+ => diagTest B.a j
  have hf : f ∘ complete = diagTest B.a := by
    funext j
    rcases lt_trichotomy j 0 with hj | rfl | hj
    · change f (complete j) = _
      rw [complete_of_neg hj, map_zero]
      simp [diagTest, hj.ne, show j ≠ (B.a : ℤ) by omega]
    · simp [Function.comp_apply, diagTest]
    · let p : ℕ+ := ⟨j.toNat, by omega⟩
      have hp : (p : ℤ) = j := Int.toNat_of_nonneg hj.le
      change f (complete j) = diagTest B.a j
      rw [← hp, complete_nat]
      exact MvPolynomial.eval_X p
  have hn : diagonalNumerator B (diagTest B.a) = 1 := by
    have hA : A B (diagTest B.a) 0 = 0 := by
      funext i
      have hi := (hb.cut_bounds i).1
      have ha := hb.pos
      change diagTest B.a (0 * B.d + B.a + B.cut i) = 0
      rw [zero_mul, zero_add, diagTest, ite_eq_right (by omega)]
    have hC : C B (diagTest B.a) 1 = 0 := by
      funext i
      have hi := (hb.cut_bounds i).2
      have ha := hb.pos
      change diagTest B.a (1 * B.d + B.a - B.cut i) = 0
      simp [diagTest, show ¬ ((B.d : ℤ) + B.a - B.cut i = 0 ∨
        (B.d : ℤ) + B.a - B.cut i = B.a) by omega]
    have hG : G B (diagTest B.a) 1 = 0 := by
      ext i j
      have hi := (hb.cut_bounds i).1
      have hj := (hb.cut_bounds j).2
      have ha := hb.pos
      change diagTest B.a (1 * B.d + B.a + B.cut i - B.cut j) = 0
      simp [diagTest, show ¬ ((B.d : ℤ) + B.a + B.cut i - B.cut j = 0 ∨
        (B.d : ℤ) + B.a + B.cut i - B.cut j = B.a) by omega]
    simp [diagonalNumerator, testG_det hb, hA, hC, hG, diagTest]
  intro hz
  have hN := map_diagonalNumerator toFrac B complete
  change _ = diagonalNumerator B completeFrac at hN
  rw [diagonalNumerator_eq B _ (G_zero_det_ne_zero hb), hz, zero_mul] at hN
  have hz' := toFrac_injective (hN.trans toFrac.map_zero.symm)
  have hP := map_diagonalNumerator f B complete
  rw [hz', map_zero, hf, hn] at hP
  exact zero_ne_one hP

end SkewRibbonThickening.BoundaryResponse
