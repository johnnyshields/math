/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsSameIndex

/-!
# The same-interval Riccati equation (`a19central:riccati`, `a25energy:same-index`)

The two statements are the same algebra.  Differentiating the exact high identity
`G⁻¹ P_B G + C⁻¹ P_{B^*} C = L_0 + R_0` at `h_q`, with `∂P = P T_q P` and the logarithmic
derivatives `m_g = M_{∂ log g}`, `m_c = M_{∂ log c}` of the two normalizers, gives the identity
`paired_riccati_algebra` hypothesizes for `L = L_0 + X`, `R = R_0 - X`.  The native contact
derivative says `m_g - m_c = K_q` up to a scalar multiple of the identity, which cancels from the
commutator with `X`, so that

`X (T_q D_0 + K_q) + (D_0 T_q - K_q) X + 2 X T_q X = 0`,  `D_0 = L_0 - R_0`.

This module is that implication.  The physical derivative, the contact identity, and the
homogeneous extension to `q = 0` are hypotheses.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {d : ℕ} {R : Type*} [CommRing R]

/-- **The same-interval Riccati equation** from the differentiated high identity and the contact
derivative `m_g - m_c = K + c I`. -/
theorem same_interval_riccati (T L₀ R₀ X mg mc K : Matrix (Fin d) (Fin d) R) (c : R)
    (hK : mg - mc = K + c • (1 : Matrix (Fin d) (Fin d) R))
    (h : (L₀ + X) * T * (L₀ + X) + ((L₀ + X) * mg - mg * (L₀ + X)) +
        ((R₀ - X) * T * (R₀ - X) + ((R₀ - X) * mc - mc * (R₀ - X))) =
      (L₀ * T * L₀ + (L₀ * mg - mg * L₀)) + (R₀ * T * R₀ + (R₀ * mc - mc * R₀))) :
    X * (T * (L₀ - R₀) + K) + ((L₀ - R₀) * T - K) * X + (2 : ℕ) • (X * T * X) = 0 := by
  have h1 := paired_riccati_algebra T L₀ R₀ X mg mc h
  rw [hK] at h1
  have e : X * (T * (L₀ - R₀) + K) + ((L₀ - R₀) * T - K) * X + (2 : ℕ) • (X * T * X) =
      (L₀ - R₀) * T * X + X * T * (L₀ - R₀) + (2 : ℕ) • (X * T * X) +
        (X * (K + c • (1 : Matrix (Fin d) (Fin d) R)) -
          (K + c • (1 : Matrix (Fin d) (Fin d) R)) * X) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [e]
  exact h1

end SkewRestorationBash
