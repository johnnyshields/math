/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/FourierMat.lean (neutral strip)
import SkewRestorationClock.Domino.Order
import Mathlib.Algebra.Field.GeomSum

/-!
# The Fourier matrix

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`): "the change-of-basis matrix and inverse have entries `s^r ζ^{ir}` and
`s^{-r} ζ^{-ri}/p`".

Over a field `L` with a primitive `p`-th root of unity `ζ`, `p ≠ 0` in `L` and `s ≠ 0`,
`fourier ζ s = (s^r ζ^{ir})_{i r}` and `fourierInv ζ s = (s^{-r} ζ^{-ri} / p)_{r i}` are inverse
matrices (`fourierInv_mul_fourier`, `fourier_mul_fourierInv`); `transform T = F⁻¹ T F` is a ring
homomorphism of matrices (conjugation).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

variable {L : Type*} [Field L] {p : ℕ}

/-- The Fourier matrix `F_{i r} = s^r ζ^{i r}`. -/
def fourier (p : ℕ) (ζ s : L) : Matrix (Fin p) (Fin p) L :=
  Matrix.of fun i r => s ^ (r : ℕ) * ζ ^ ((i : ℕ) * r)

/-- The inverse Fourier matrix `(F⁻¹)_{r i} = s^{-r} ζ^{-r i} / p`. -/
noncomputable def fourierInv (p : ℕ) (ζ s : L) : Matrix (Fin p) (Fin p) L :=
  Matrix.of fun r i => (s ^ (r : ℕ))⁻¹ * (ζ ^ ((i : ℕ) * r))⁻¹ * (p : L)⁻¹

/-- Orthogonality of the `p`-th roots of unity. -/
theorem sum_pow_orth {ζ : L} (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p) (r r' : Fin p) :
    ∑ i : Fin p, ζ ^ ((i : ℕ) * r') * (ζ ^ ((i : ℕ) * r))⁻¹ = if r = r' then (p : L) else 0 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  by_cases h : r = r'
  · subst h
    simp [mul_inv_cancel₀, pow_ne_zero _ hζ0]
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
    set z : L := ζ ^ (r' : ℕ) * (ζ ^ (r : ℕ))⁻¹ with hz
    have hterm : ∀ i : Fin p, ζ ^ ((i : ℕ) * r') * (ζ ^ ((i : ℕ) * r))⁻¹ = z ^ (i : ℕ) := by
      intro i
      rw [hz]
      simp only [mul_pow, inv_pow, ← pow_mul]
      rw [mul_comm (i : ℕ) r', mul_comm (i : ℕ) r]
    simp only [hterm]
    have hz1 : z ≠ 1 := by
      intro h1
      have : ζ ^ (r' : ℕ) = ζ ^ (r : ℕ) := by
        have := (mul_inv_eq_one₀ (pow_ne_zero _ hζ0)).mp h1
        exact this
      exact h (Fin.ext (hζ.pow_inj r.2 r'.2 this.symm))
    have hzp : z ^ p = 1 := by
      rw [hz, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (r' : ℕ) p, mul_comm (r : ℕ) p,
        pow_mul, pow_mul, hζ.pow_eq_one]
      simp
    rw [Fin.sum_univ_eq_sum_range (fun i => z ^ i) p, geom_sum_eq hz1, hzp, sub_self, zero_div]

/-- `F⁻¹ F = 1`. -/
theorem fourierInv_mul_fourier {ζ s : L} (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p)
    (hpL : (p : L) ≠ 0) (hs : s ≠ 0) : fourierInv p ζ s * fourier p ζ s = 1 := by
  ext r r'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ i : Fin p, fourierInv p ζ s r i * fourier p ζ s i r' =
      (s ^ (r' : ℕ) * (s ^ (r : ℕ))⁻¹ * (p : L)⁻¹) *
        (ζ ^ ((i : ℕ) * r') * (ζ ^ ((i : ℕ) * r))⁻¹) := by
    intro i; simp only [fourierInv, fourier, Matrix.of_apply]; ring
  simp only [hterm]
  rw [← Finset.mul_sum, sum_pow_orth hζ hp]
  by_cases h : r = r'
  · subst h
    simp [hs, hpL]
  · simp [h]

/-- `F F⁻¹ = 1`. -/
theorem fourier_mul_fourierInv {ζ s : L} (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p)
    (hpL : (p : L) ≠ 0) (hs : s ≠ 0) : fourier p ζ s * fourierInv p ζ s = 1 :=
  mul_eq_one_comm.mp (fourierInv_mul_fourier hζ hp hpL hs)

/-- The Fourier transform of a matrix, `T ↦ F⁻¹ T F`. -/
noncomputable def transform (ζ s : L) (T : Matrix (Fin p) (Fin p) L) : Matrix (Fin p) (Fin p) L :=
  fourierInv p ζ s * T * fourier p ζ s

theorem transform_mul {ζ s : L} (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p) (hpL : (p : L) ≠ 0)
    (hs : s ≠ 0) (T U : Matrix (Fin p) (Fin p) L) :
    transform ζ s (T * U) = transform ζ s T * transform ζ s U := by
  unfold transform
  calc fourierInv p ζ s * (T * U) * fourier p ζ s
      = fourierInv p ζ s * T * (fourier p ζ s * fourierInv p ζ s) * U * fourier p ζ s := by
        rw [fourier_mul_fourierInv hζ hp hpL hs, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem transform_add (ζ s : L) (T U : Matrix (Fin p) (Fin p) L) :
    transform ζ s (T + U) = transform ζ s T + transform ζ s U := by
  unfold transform; simp [Matrix.mul_add, Matrix.add_mul]

theorem transform_sub (ζ s : L) (T U : Matrix (Fin p) (Fin p) L) :
    transform ζ s (T - U) = transform ζ s T - transform ζ s U := by
  unfold transform; simp [Matrix.mul_sub, Matrix.sub_mul]

theorem transform_one {ζ s : L} (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p) (hpL : (p : L) ≠ 0)
    (hs : s ≠ 0) : transform ζ s (1 : Matrix (Fin p) (Fin p) L) = 1 := by
  unfold transform; rw [Matrix.mul_one, fourierInv_mul_fourier hζ hp hpL hs]

/-- **The transform to the evaluation basis**, `T ↦ F T F⁻¹`: coordinates `x ↦ F x`,
`(F x)_i = x(s ζ^i) = Σ_r s^r ζ^{ir} x_r`. -/
noncomputable def transformE (ζ s : L) (T : Matrix (Fin p) (Fin p) L) :
    Matrix (Fin p) (Fin p) L :=
  fourier p ζ s * T * fourierInv p ζ s

theorem transformE_mul {ζ s : L} (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p) (hpL : (p : L) ≠ 0)
    (hs : s ≠ 0) (T U : Matrix (Fin p) (Fin p) L) :
    transformE ζ s (T * U) = transformE ζ s T * transformE ζ s U := by
  unfold transformE
  calc fourier p ζ s * (T * U) * fourierInv p ζ s
      = fourier p ζ s * T * (fourierInv p ζ s * fourier p ζ s) * U * fourierInv p ζ s := by
        rw [fourierInv_mul_fourier hζ hp hpL hs, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem transformE_add (ζ s : L) (T U : Matrix (Fin p) (Fin p) L) :
    transformE ζ s (T + U) = transformE ζ s T + transformE ζ s U := by
  unfold transformE; simp [Matrix.mul_add, Matrix.add_mul]

theorem transformE_sub (ζ s : L) (T U : Matrix (Fin p) (Fin p) L) :
    transformE ζ s (T - U) = transformE ζ s T - transformE ζ s U := by
  unfold transformE; simp [Matrix.mul_sub, Matrix.sub_mul]

end SkewRestorationClock.Domino
