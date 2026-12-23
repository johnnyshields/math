/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/MatrixRiccati.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.MatrixProper

/-!
# The Riccati system for the proper inverses

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:two-readings`, subsection
"The proper inverse at the fixed unit" (`eq:riccati`).

For a derivation `d` with `d h_j = 1_{j = t}` for `j < N` (the derivative `∂_t = ∂_{h_t}` at the
fixed unit `h_0 = 1`, `1 ≤ t < N`; `CoordDeriv`), the matrices `P = P_U`, `R = R_U`, `Q = Q_U` of
`eq:proper` satisfy, for every cut list `U`:

* `∂_t P = P T^t P` and `P M_h P = -P` (`deriv_Pmat`, `Pmat_contract`);
* `∂_t R = P T^t R` and `R⁻¹ ∂_t R = Q e_t` (`deriv_Rvec`, `recip_mul_deriv_Rvec`);
* `∂_t Q = Q T^t Q + [Q, M_{Q e_t}]` (`deriv_Qmat`) and `Q M_h Q = -Q` (`Qmat_contract`);
* `Q h = 0`, and column `N` and row `0` of `Q` vanish (`Qmat_mulVec_hVec`,
  `Qmat_mulVec_unitVec_last`, `Qmat_row_zero`).

Here `d` acts entrywise on every vector and matrix, as the paper differentiates all occurrences of
a generator together.  Sorry-free.
-/

open scoped Matrix

namespace SkewRibbonAYB

open Matrix Finset

section Series

variable {K : Type*} [CommRing K] {N : ℕ}

theorem serMul_recipVec {u : Fin (N + 1) → K} (hu : u 0 = 1) :
    serMul u (recipVec u) = unitVec 0 := by
  have h := congrArg (fun A : Mat N K => A *ᵥ unitVec 0) (mulMat_recipVec hu)
  simp only [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, mulMat_mulVec_unitVec_zero] at h
  rw [← h]; rfl

theorem serMul_recipVec_left {u : Fin (N + 1) → K} (hu : u 0 = 1) :
    serMul (recipVec u) u = unitVec 0 := by
  rw [serMul_comm]; exact serMul_recipVec hu

theorem serMul_recipVec_cancel {u : Fin (N + 1) → K} (hu : u 0 = 1) (x : Fin (N + 1) → K) :
    serMul u (serMul (recipVec u) x) = x := by
  rw [← serMul_assoc, serMul_recipVec hu, serMul_unitVec_zero_left]

theorem serMul_cancel_left {u : Fin (N + 1) → K} (hu : u 0 = 1) {x y : Fin (N + 1) → K}
    (h : serMul u x = serMul u y) : x = y := by
  have := congrArg (serMul (recipVec u)) h
  rwa [← serMul_assoc, ← serMul_assoc, serMul_recipVec_left hu, serMul_unitVec_zero_left,
    serMul_unitVec_zero_left] at this

end Series

section Derived

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K] {N : ℕ}

/-- `d` is the partial derivative `∂_t` of the proper generators `h_j`, `j < N`:
`d h_j = 1_{j = t}`. -/
def CoordDeriv (d : Derivation R K K) (h : ℕ → K) (N t : ℕ) : Prop :=
  ∀ j, j < N → d (h j) = if j = t then 1 else 0

variable {d : Derivation R K K} {h : ℕ → K} {t : ℕ}

theorem vecDerivative_hVec (ht : t < N) (hd : CoordDeriv d h N t) :
    vecDerivative d (hVec h : Fin (N + 1) → K) = unitVec ⟨t, by omega⟩ := by
  ext i
  simp only [vecDerivative, hVec, unitVec, Pi.single_apply]
  by_cases hi : (i : ℕ) < N
  · rw [ite_eq_left hi, hd i hi]
    congr 1
    apply propext
    constructor
    · intro h'; ext; simp [h']
    · intro h'; have := congrArg Fin.val h'; simpa using this
  · rw [ite_eq_right hi]
    have : i ≠ ⟨t, by omega⟩ := fun h' => hi (by rw [h']; exact ht)
    rw [ite_eq_right this]; simp

theorem matrixDerivative_hMat (ht : t < N) (hd : CoordDeriv d h N t) :
    matrixDerivative d (hMat h : Mat N K) = shiftMat ⟨t, by omega⟩ := by
  unfold hMat shiftMat
  rw [matrixDerivative_mulMat, vecDerivative_hVec ht hd]

/-- `(∂_t K_U)_{ij} = 1_{i - j = t}` for retained positions `i, j`: the derivative of the block
`K_U` is the block of `T^t` on the retained positions.

**No consumer here:** this is the paper's formula for `∂_t K`; the Lean gradient route goes through
`deriv_Pmat` instead. -/
theorem matrixDerivative_Kmat_sub (ht : t < N) (hd : CoordDeriv d h N t) (U : CutList N) :
    matrixDerivative d (Kmat h U) = (shiftMat ⟨t, by omega⟩ : Mat N K).submatrix U.pos U.pos := by
  unfold Kmat
  rw [matrixDerivative_submatrix, matrixDerivative_hMat ht hd]

/-- `∂_t P_U = P_U T^t P_U`, first line of `eq:riccati`. -/
theorem deriv_Pmat (h0 : h 0 = 1) (U : CutList N) (ht : t < N) (hd : CoordDeriv d h N t) :
    matrixDerivative d (Pmat h U) =
      Pmat h U * shiftMat ⟨t, by omega⟩ * Pmat h U := by
  have := matrixDerivative_properInverse d U.emb (hMat h) (Kinv h U)
    (Kmat_mul_Kinv h h0 U) (Kinv_mul_Kmat h h0 U)
  rw [matrixDerivative_hMat ht hd] at this
  exact this

/-- `∂_t R_U = P_U T^t R_U`, `eq:riccati`. -/
theorem deriv_Rvec (h0 : h 0 = 1) (U : CutList N) (ht : t < N) (hd : CoordDeriv d h N t) :
    vecDerivative d (Rvec h U) =
      Pmat h U *ᵥ (shiftMat ⟨t, by omega⟩ *ᵥ Rvec h U) := by
  have e1 : (shiftMat ⟨t, by omega⟩ : Mat N K) *ᵥ unitVec 0 = unitVec ⟨t, by omega⟩ :=
    shiftMat_mulVec_unitVec_zero _
  unfold Rvec
  rw [vecDerivative_add, vecDerivative_unitVec, zero_add, vecDerivative_mulVec,
    deriv_Pmat h0 U ht hd, vecDerivative_hVec ht hd, Matrix.mulVec_add (shiftMat _), e1,
    Matrix.mulVec_add (Pmat h U)]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- `R_U⁻¹ ∂_t R_U = Q_U e_t`, `eq:riccati`. -/
theorem recip_mul_deriv_Rvec (h0 : h 0 = 1) (U : CutList N) (ht : t < N)
    (hd : CoordDeriv d h N t) :
    serMul (recipVec (Rvec h U)) (vecDerivative d (Rvec h U)) =
      Qmat h U *ᵥ unitVec ⟨t, by omega⟩ := by
  have e : Qmat h U *ᵥ unitVec ⟨t, by omega⟩ =
      mulMat (recipVec (Rvec h U)) *ᵥ
        (Pmat h U *ᵥ (mulMat (Rvec h U) *ᵥ unitVec ⟨t, by omega⟩)) := by
    unfold Qmat
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [e, mulMat_mulVec_unitVec, ← deriv_Rvec h0 U ht hd]
  rfl

/-- `∂_t R_U = R_U · (Q_U e_t)`. -/
theorem deriv_Rvec_eq_serMul (h0 : h 0 = 1) (U : CutList N) (ht : t < N)
    (hd : CoordDeriv d h N t) :
    vecDerivative d (Rvec h U) = serMul (Rvec h U) (Qmat h U *ᵥ unitVec ⟨t, by omega⟩) := by
  rw [← recip_mul_deriv_Rvec h0 U ht hd, serMul_recipVec_cancel (Rvec_zero h U)]

/-- `∂_t Q_U = Q_U T^t Q_U + [Q_U, M_{Q_U e_t}]`, `eq:riccati`. -/
theorem deriv_Qmat (h0 : h 0 = 1) (U : CutList N) (ht : t < N) (hd : CoordDeriv d h N t) :
    matrixDerivative d (Qmat h U) =
      Qmat h U * shiftMat ⟨t, by omega⟩ * Qmat h U +
        (Qmat h U * mulMat (Qmat h U *ᵥ unitVec ⟨t, by omega⟩) -
          mulMat (Qmat h U *ᵥ unitVec ⟨t, by omega⟩) * Qmat h U) := by
  have hR0 := Rvec_zero h U
  have hP := deriv_Pmat h0 U ht hd
  have hComm : Commute (((gauge (Rvec h U) hR0 : (Mat N K)ˣ)) : Mat N K)
      (matrixDerivative d (hMat h)) := by
    rw [matrixDerivative_hMat ht hd]; exact mulMat_comm _ _
  have key := matrixDerivative_conjugate_riccati d (gauge (Rvec h U) hR0) (Pmat h U) (hMat h)
    (by rw [matrixDerivative_hMat ht hd]; exact hP) hComm
  have e1 : (↑((gauge (Rvec h U) hR0)⁻¹) : Mat N K) * matrixDerivative d
      (↑(gauge (Rvec h U) hR0) : Mat N K) = mulMat (Qmat h U *ᵥ unitVec ⟨t, by omega⟩) := by
    rw [gauge_inv_val, gauge_val, matrixDerivative_mulMat, mulMat_mul,
      recip_mul_deriv_Rvec h0 U ht hd]
  have e2 : conjugate (gauge (Rvec h U) hR0) (Pmat h U) = Qmat h U := rfl
  rw [e1, e2, matrixDerivative_hMat ht hd] at key
  exact key

/-- `Q_U M_h Q_U = -Q_U`, `eq:riccati`. -/
theorem Qmat_contract (h0 : h 0 = 1) (U : CutList N) :
    Qmat h U * hMat h * Qmat h U = -Qmat h U := by
  have hR0 := Rvec_zero h U
  exact conjugate_contract (gauge (Rvec h U) hR0) (Pmat h U) (hMat h)
    (mulMat_comm _ _) (Pmat_contract h h0 U)

/-- `Q_U h = 0`. -/
theorem Qmat_mulVec_hVec (h0 : h 0 = 1) (U : CutList N) : Qmat h U *ᵥ hVec h = 0 := by
  have e1 : mulMat (Rvec h U) *ᵥ hVec h = hMat h *ᵥ Rvec h U := by
    unfold hMat
    rw [mulMat_mulVec, mulMat_mulVec, serMul_comm]
  unfold Qmat
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1, Pmat_mulVec_hMat_Rvec h h0 U]
  simp

/-- Column `N` of `Q_U` vanishes. -/
theorem Qmat_mulVec_unitVec_last (U : CutList N) : Qmat h U *ᵥ unitVec (Fin.last N) = 0 := by
  have e : mulMat (Rvec h U) *ᵥ unitVec (Fin.last N) = unitVec (Fin.last N) := by
    rw [mulMat_mulVec_unitVec_last]
    ext i
    simp [unitVec, Pi.single_apply, Rvec_zero h U]
  unfold Qmat
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e, Pmat_mulVec_unitVec_last]
  simp

/-- Row `0` of `Q_U` vanishes. -/
theorem Qmat_row_zero (U : CutList N) (j : Fin (N + 1)) : Qmat h U 0 j = 0 := by
  have e : (mulMat (recipVec (Rvec h U)) * Pmat h U) 0 = 0 := by
    funext k
    rw [mulMat_mul_row_zero, Pmat_row_zero]; simp
  unfold Qmat
  rw [Matrix.mul_apply]
  simp [e]

end Derived

end SkewRibbonAYB
