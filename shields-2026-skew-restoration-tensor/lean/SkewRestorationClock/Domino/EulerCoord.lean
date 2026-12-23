/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/EulerCoord.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.EulerSignal
import SkewRestorationClock.Domino.EulerField
import SkewRestorationClock.Domino.StripTwist

/-!
# The weight of the finite strip signal

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "The coefficient has weight one."

For a derivation `D` with `D M = N M - M N` the input-seat signal satisfies
`D y_j = (d_j - d_s) y_j` in every coordinate (`weight_in_coord`).  For the finite strip signal
`U = 1 - L_f 𝓗` (seat `0`, `d_0 = 0`) the Euler derivation gives `eulerF (U_n) = n U_n`
(`eulerF_coeff_unitU`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries Finset Matrix

theorem weight_in_coord {p : ℕ} (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    {M L : Matrix (Fin p) (Fin p) LambdaField} {C I : Finset (Fin p)}
    (h : IsPaddedInverse M L C I) (d : Fin p → LambdaField)
    (hM : matD D M = diagonal d * M - M * diagonal d) (s j : Fin p) :
    D ((Pi.single s 1 - L *ᵥ (M *ᵥ Pi.single s 1) : Fin p → LambdaField) j) =
      d j * (Pi.single s 1 - L *ᵥ (M *ᵥ Pi.single s 1) : Fin p → LambdaField) j -
        d s * (Pi.single s 1 - L *ᵥ (M *ᵥ Pi.single s 1) : Fin p → LambdaField) j := by
  have := congrFun (vecD_inSignal D h d hM s) j
  rw [this, Pi.sub_apply, diagonal_mulVec_apply, Pi.smul_apply, smul_eq_mul]

theorem matD_euler_mulMat (m : ℕ) : matD eulerF (mulMat m (jtSeries : PowerSeries LambdaField)) =
    diagonal (fun i : Fin (m + 1) => ((i : ℕ) : LambdaField)) * mulMat m jtSeries -
      mulMat m jtSeries * diagonal (fun i : Fin (m + 1) => ((i : ℕ) : LambdaField)) := by
  ext i j
  rw [matD_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [mulMat, Matrix.of_apply]
  by_cases h : (j : ℕ) ≤ (i : ℕ)
  · rw [if_pos h, eulerF_coeff_jt]
    have : (((i : ℕ) - j : ℕ) : LambdaField) = (i : ℕ) - (j : ℕ) := by
      rw [Nat.cast_sub h]
    rw [this]; ring
  · rw [if_neg h]; simp

theorem coeff_unitU_vec {m : ℕ} (Lf : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) {k : ℕ}
    (hk : k < m + 1) :
    coeff k (unitU m Lf jtSeries) =
      (Pi.single (0 : Fin (m + 1)) 1 -
        Lf *ᵥ (mulMat m jtSeries *ᵥ Pi.single (0 : Fin (m + 1)) 1) : Fin (m + 1) → LambdaField)
        ⟨k, hk⟩ := by
  rw [coeff_unitU_of_lt Lf hk, Pi.sub_apply]
  congr 1
  · by_cases h0 : k = 0
    · subst h0; simp
    · have : (⟨k, hk⟩ : Fin (m + 1)) ≠ 0 := fun h => h0 (by simpa using congrArg Fin.val h)
      simp [Pi.single_eq_of_ne this, h0]
  · simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp [Matrix.mulVec, dotProduct, mulMat, Pi.single_apply]

theorem eulerF_coeff_unitU {m : ℕ} {Lf : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {Cf If : Finset (Fin (m + 1))} (hLf : IsPaddedInverse (mulMat m jtSeries) Lf Cf If)
    {k : ℕ} (hk : k < m + 1) :
    eulerF (coeff k (unitU m Lf jtSeries)) = (k : LambdaField) * coeff k (unitU m Lf jtSeries) := by
  rw [coeff_unitU_vec Lf hk]
  have := weight_in_coord eulerF hLf (fun i : Fin (m + 1) => ((i : ℕ) : LambdaField))
    (matD_euler_mulMat m) 0 ⟨k, hk⟩
  rw [this]
  simp

end SkewRestorationClock.Domino
