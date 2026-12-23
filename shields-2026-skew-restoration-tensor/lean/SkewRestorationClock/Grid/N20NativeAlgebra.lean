/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/N20NativeAlgebra.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeHeadNeutralAssembly
import SkewRestorationClock.Compensation.Comp2PairNativeChoices

/-!
# The two neutral projections at the `N = 20` window, by computation

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers» (the two neutral
projections differ by a nonzero multiple of `E_0`) at the window `[3, 5]` of the `N = 20` mate (`w = 2`).

For a series `H` with `H_0 = 1`, `H_1 = a ≠ 0`, `H_2 = b ≠ 0` over a field, the two neutral padded inverses of
`mulMat 2 H` have the flags `Z_1` (columns `{0}`, rows `{2}`) and `Z_0` (columns `{0, 1}`, rows `{0, 2}`); the
initial window has columns `{1}`, rows `{2}`.  With the gauge `U = 1 - (b/a) z` of the initial window and
`W = 1 + (a - b/a) z - b z²` (the low part of the paired heat `H U U'`, `U' = 1 - b z²` the gauge of the turned
initial window),
`P_{Z_1} - P_{Z_0} = (1/b) E_0` (`native_diff_n20`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators PowerSeries Matrix

section Alg

variable {F : Type*} [Field F]

/-- The geometric series `(1 - c z)⁻¹`. -/
theorem inv_one_sub_C_X (c : F) :
    (1 - PowerSeries.C c * PowerSeries.X : F⟦X⟧)⁻¹ = PowerSeries.mk fun n => c ^ n := by
  have h0 : constantCoeff (1 - PowerSeries.C c * PowerSeries.X : F⟦X⟧) ≠ 0 := by simp
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one h0]
  ext n
  rcases n with _ | n
  · simp
  · simp [mul_sub, PowerSeries.coeff_succ_mul_X, pow_succ, mul_comm, mul_left_comm]

/-- The initial-window gauge `U = 1 - (b/a) z`. -/
noncomputable def n20U (a b : F) : F⟦X⟧ := 1 - PowerSeries.C (b / a) * PowerSeries.X

/-- The low part of the paired heat: `1 + (a - b/a) z - b z²`. -/
noncomputable def n20W (a b : F) : F⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 1 else if n = 1 then a - b / a else if n = 2 then -b else 0

/-- The padded inverse of `mulMat 2 H` with columns `{0}`, rows `{2}`. -/
noncomputable def n20L1 (b : F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of fun i j => if i = 0 ∧ j = 2 then 1 / b else 0

/-- The padded inverse of `mulMat 2 H` with columns `{0, 1}`, rows `{0, 2}`. -/
noncomputable def n20L0 (a b : F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then -b / a
    else if i = 1 ∧ j = 2 then 1 / a else 0

/-- The padded inverse of `mulMat 2 H` with columns `{1}`, rows `{2}` (the initial window). -/
noncomputable def n20LA (a : F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of fun i j => if i = 1 ∧ j = 2 then 1 / a else 0

theorem native_diff_n20 {H : F⟦X⟧} {a b : F} (h0 : coeff 0 H = 1) (h1 : coeff 1 H = a)
    (h2 : coeff 2 H = b) (ha : a ≠ 0) (hb : b ≠ 0) :
    projOpOf (n20L1 b) H (n20U a b) - projOpOf (n20L0 a b) H (n20U a b) =
      (1 / b) • E0 2 (n20W a b) := by
  have hUi : ∀ n, coeff n (n20U a b)⁻¹ = (b / a) ^ n := by
    intro n
    unfold n20U
    rw [inv_one_sub_C_X]
    simp
  have hHU : ∀ n, coeff n (H * n20U a b) = if n = 0 then 1 else if n = 1 then a - b / a
      else if n = 2 then 0 else coeff n H - b / a * coeff (n - 1) H := by
    intro n
    unfold n20U
    rw [mul_sub, mul_one, map_sub]
    rcases n with _ | n
    · simp [h0]
    · rw [show H * (PowerSeries.C (b / a) * PowerSeries.X) =
        PowerSeries.C (b / a) * (H * PowerSeries.X) by ring, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_mul_X]
      rcases n with _ | n
      · simp [h0, h1]
      · rcases n with _ | n
        · simp [h1, h2]; field_simp; ring
        · simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projOpOf, mulMat, Matrix.mul_apply, Fin.sum_univ_three, n20L1, n20L0, E0, e0, rhoRow,
      n20W, hUi, hHU, Matrix.vecMulVec_apply, PowerSeries.coeff_mk, Pi.single_apply] <;> field_simp <;> ring

theorem n20L1_padded {H : F⟦X⟧} {a b : F} (h0 : coeff 0 H = 1) (h1 : coeff 1 H = a)
    (h2 : coeff 2 H = b) (hb : b ≠ 0) :
    IsPaddedInverse (mulMat 2 H) (n20L1 b) ({0} : Finset (Fin 3)) {2} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc i
    fin_cases c <;> simp_all [n20L1]
  · intro c i hi
    fin_cases i <;> simp_all [n20L1]
  · intro c hc c' hc'
    simp only [Finset.mem_singleton] at hc hc'
    subst hc; subst hc'
    simp [n20L1, mulMat, h2, hb]
  · intro i hi i' hi'
    simp only [Finset.mem_singleton] at hi hi'
    subst hi; subst hi'
    simp [n20L1, mulMat, h2, hb]

theorem n20L0_padded {H : F⟦X⟧} {a b : F} (h0 : coeff 0 H = 1) (h1 : coeff 1 H = a)
    (h2 : coeff 2 H = b) (ha : a ≠ 0) :
    IsPaddedInverse (mulMat 2 H) (n20L0 a b) ({0, 1} : Finset (Fin 3)) {0, 2} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc i
    fin_cases c <;> simp_all [n20L0]
  · intro c i hi
    fin_cases i <;> simp_all [n20L0]
  · intro c hc c' hc'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hc'
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;>
      simp [n20L0, mulMat, h0, h1, h2] <;> field_simp <;> ring
  · intro i hi i' hi'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'
    rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;>
      simp [n20L0, mulMat, h0, h1, h2] <;> field_simp <;> ring

theorem n20LA_padded {H : F⟦X⟧} {a b : F} (h0 : coeff 0 H = 1) (h1 : coeff 1 H = a)
    (h2 : coeff 2 H = b) (ha : a ≠ 0) :
    IsPaddedInverse (mulMat 2 H) (n20LA a) ({1} : Finset (Fin 3)) {2} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc i
    fin_cases c <;> simp_all [n20LA]
  · intro c i hi
    fin_cases i <;> simp_all [n20LA]
  · intro c hc c' hc'
    simp only [Finset.mem_singleton] at hc hc'
    subst hc; subst hc'
    simp [n20LA, mulMat, h1, ha]
  · intro i hi i' hi'
    simp only [Finset.mem_singleton] at hi hi'
    subst hi; subst hi'
    simp [n20LA, mulMat, h1, ha]

end Alg

end SkewRestorationClock.Grid
