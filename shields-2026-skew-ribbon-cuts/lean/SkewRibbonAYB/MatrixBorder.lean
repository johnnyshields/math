/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/MatrixBorder.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.MatrixRiccati

/-!
# The bordered determinant, its gradient, and the terminal coefficient

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:two-readings`, subsection
"The proper inverse at the fixed unit" (`eq:border-gradient`, `eq:terminal`).

For a cut list `U` with positions `I`, `u = (h_i)_{i ∈ I}` (`uCol`) is the column and
`v = (h_{N-j})_{j ∈ I}` (`vRow`) the row of the bordered matrix with blocks `K, u; v, h_N`.  The
bordered determinant is `χ_U = h_N - v K⁻¹ u` (`chi`), and `chi_eq_dot` shows
`χ_U = h_N + (J h) · (P_U h)`.  The gradient `∂_{h_t} χ_U = [z^{N-t}] R_U L_U` for `1 ≤ t ≤ N` is
`deriv_chi_eq_coeff_full` (`eq:border-gradient`; `deriv_chi_eq_coeff` is the case `t < N`), and the
terminal coefficient
`[z^N] ℋ R_U L_U = χ_U` is `terminal_coeff` (`eq:terminal`).  Both are proved from the proper
equations `P_U M_h P_U = -P_U`, `P_U M_h R_U = 0`, `∂_t P_U = P_U T^t P_U` and `P_{U*} = P_U^†`
alone.  Sorry-free.
-/

open scoped Matrix

namespace SkewRibbonAYB

open Matrix Finset

section Algebra

variable {K : Type*} [CommRing K] {N : ℕ}

theorem restrict_mulVec {ι I : Type*} [Fintype ι] [DecidableEq ι] (e : I ↪ ι) (x : ι → K) :
    restrict e *ᵥ x = fun a => x (e a) := by
  ext a
  simp [Matrix.mulVec, dotProduct, restrict_apply]

theorem dotProduct_properInverse_mulVec {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (e : I ↪ ι) (B : Matrix I I K) (x y : ι → K) :
    x ⬝ᵥ (properInverse e B *ᵥ y) = -((fun a => x (e a)) ⬝ᵥ (B *ᵥ fun a => y (e a))) := by
  unfold properInverse
  rw [Matrix.neg_mulVec, dotProduct_neg]
  congr 1
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    dotProduct_comm, restrict_mulVec, restrict_mulVec]

/-- The row `v = (h_{N-j})_{j ∈ I}` of the bordered matrix. -/
def vRow (h : ℕ → K) (U : CutList N) : Fin U.size → K := fun a => h (N - U.pos a)

/-- The column `u = (h_i)_{i ∈ I}` of the bordered matrix. -/
def uCol (h : ℕ → K) (U : CutList N) : Fin U.size → K := fun a => h (U.pos a)

/-- The bordered determinant `χ_U = h_N - v K⁻¹ u`, where `det [K, u; v, h_N] = h_N - v K⁻¹ u`
since `det K = 1` (`eq:proper` and the display after it). -/
noncomputable def chi (h : ℕ → K) (U : CutList N) : K :=
  h N - vRow h U ⬝ᵥ (Kinv h U *ᵥ uCol h U)

theorem hVec_pos_apply (h : ℕ → K) {j : Fin (N + 1)} (hj : (j : ℕ) < N) : hVec h j = h j := by
  simp [hVec, hj]

theorem Jm_hVec_pos (h : ℕ → K) (U : CutList N) (a : Fin U.size) :
    (Jm *ᵥ hVec h) (U.pos a) = vRow h U a := by
  rw [Jm_mulVec]
  have := U.pos_pos a
  have := (U.pos a).isLt
  have h2 : ((U.pos a).rev : ℕ) < N := by simp only [Fin.val_rev]; omega
  simp only [hVec_pos_apply h h2, vRow, Fin.val_rev]
  congr 1
  omega

theorem hVec_pos_pos (h : ℕ → K) (U : CutList N) (a : Fin U.size) :
    hVec h (U.pos a) = uCol h U a := hVec_pos_apply h (U.pos_lt a)

/-- `χ_U = h_N + (J h) · (P_U h)`. -/
theorem chi_eq_dot (h : ℕ → K) (U : CutList N) :
    chi h U = h N + (Jm *ᵥ hVec h) ⬝ᵥ (Pmat h U *ᵥ hVec h) := by
  unfold chi Pmat
  rw [dotProduct_properInverse_mulVec]
  have e1 : (fun a => (Jm *ᵥ hVec h) (U.emb a)) = vRow h U := funext fun a => Jm_hVec_pos h U a
  have e2 : (fun a => (hVec h) (U.emb a)) = uCol h U := funext fun a => hVec_pos_pos h U a
  rw [e1, e2]
  ring

/-- `J L_U = e_N + P_Uᵗ J h`: the reflected proper entries of `L_U` are `P_U` transposed. -/
theorem Jm_mulVec_Lvec {h : ℕ → K} (h0 : h 0 = 1) (U : CutList N) :
    (Jm : Mat N K) *ᵥ Lvec h U = unitVec (Fin.last N) + (Pmat h U)ᵀ *ᵥ (Jm *ᵥ hVec h) := by
  have hJe0 : Jm *ᵥ (unitVec (0 : Fin (N + 1)) : Fin (N + 1) → K) = unitVec (Fin.last N) := by
    rw [Jm_mulVec_unitVec]; rfl
  have hJJ : (Jm : Mat N K) * (Jm * (Pmat h U)ᵀ * Jm) = (Pmat h U)ᵀ * Jm := by
    simp only [← Matrix.mul_assoc, Jm_mul_Jm, Matrix.one_mul]
  unfold Lvec Rvec
  rw [Pmat_rev h h0 U, dag_eq, Matrix.mulVec_add, hJe0, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hJJ]

end Algebra

section Gradient

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K] {N : ℕ}
variable {d : Derivation R K K} {h : ℕ → K} {t : ℕ}

/-- `d` is the partial derivative `∂_t` on every generator `h_0, …, h_N` (including the terminal
generator `h_N`). -/
def CoordDerivFull (d : Derivation R K K) (h : ℕ → K) (N t : ℕ) : Prop :=
  ∀ j, j ≤ N → d (h j) = if j = t then 1 else 0

theorem CoordDerivFull.coord (hd : CoordDerivFull d h N t) : CoordDeriv d h N t :=
  fun j hj => hd j hj.le

theorem vecDerivative_hVec_last (hd : CoordDeriv d h N N) :
    vecDerivative d (hVec h : Fin (N + 1) → K) = 0 := by
  ext i
  simp only [vecDerivative, hVec, Pi.zero_apply]
  by_cases hi : (i : ℕ) < N
  · rw [ite_eq_left hi, hd i hi, ite_eq_right (by omega)]
  · rw [ite_eq_right hi]; simp

/-- `∂_{h_N} χ_U = 1 = [z^0] R_U L_U`. -/
theorem deriv_chi_last (h0 : h 0 = 1) (U : CutList N) (hd : CoordDerivFull d h N N) :
    d (chi h U) = 1 := by
  have hdN : d (h N) = 1 := by rw [hd N le_rfl]; simp
  have hx := vecDerivative_hVec_last hd.coord
  have hP : matrixDerivative d (Pmat h U) = 0 := by
    have := matrixDerivative_properInverse d U.emb (hMat h) (Kinv h U)
      (Kmat_mul_Kinv h h0 U) (Kinv_mul_Kmat h h0 U)
    have hM : matrixDerivative d (hMat h : Mat N K) = 0 := by
      unfold hMat; rw [matrixDerivative_mulMat, hx, mulMat_zero]
    rw [hM] at this
    unfold Pmat
    simpa using this
  rw [chi_eq_dot, map_add, hdN, vecDerivative_dotProduct, vecDerivative_mulVec,
    vecDerivative_mulVec, hP, hx, matrixDerivative_Jm]
  simp

/-- `eq:border-gradient`, the part of the gradient with a proper index `t < N`:
`∂_{h_t} χ_U = [z^{N-t}] R_U L_U`, with `L_U = R_{U*}`. -/
theorem deriv_chi_eq_coeff (h0 : h 0 = 1) (U : CutList N) (ht : t < N)
    (hd : CoordDerivFull d h N t) :
    d (chi h U) = serMul (Rvec h U) (Lvec h U) (Fin.rev ⟨t, by omega⟩) := by
  have hx := vecDerivative_hVec ht hd.coord
  have hP := deriv_Pmat h0 U ht hd.coord
  have hdN : d (h N) = 0 := by rw [hd N le_rfl, ite_eq_right (by omega)]
  have hR : (shiftMat ⟨t, by omega⟩ : Mat N K) *ᵥ Rvec h U =
      unitVec ⟨t, by omega⟩ + shiftMat ⟨t, by omega⟩ *ᵥ (Pmat h U *ᵥ hVec h) := by
    unfold Rvec; rw [Matrix.mulVec_add, shiftMat_mulVec_unitVec_zero]
  have hL := Jm_mulVec_Lvec h0 U
  have hlast : ∀ y : Fin (N + 1) → K, (shiftMat ⟨t, by omega⟩ *ᵥ y) (Fin.last N) =
      y (Fin.rev ⟨t, by omega⟩) := by
    intro y
    rw [shiftMat_mulVec_apply, ite_eq_left (by simp; omega)]
    congr 1
    ext; simp
  set x : Fin (N + 1) → K := hVec h with hxdef
  set P := Pmat h U with hPdef
  set e : Fin (N + 1) → K := unitVec ⟨t, by omega⟩ with hedef
  set T : Mat N K := shiftMat ⟨t, by omega⟩ with hTdef
  have hLHS : d (chi h U) = (Jm *ᵥ e) ⬝ᵥ (P *ᵥ x) + (Jm *ᵥ x) ⬝ᵥ ((P * T * P) *ᵥ x) +
      (Jm *ᵥ x) ⬝ᵥ (P *ᵥ e) := by
    rw [chi_eq_dot, map_add, hdN, zero_add, vecDerivative_dotProduct, vecDerivative_mulVec,
      vecDerivative_mulVec, hP, hx, matrixDerivative_Jm, Matrix.zero_mulVec, zero_add]
    rw [dotProduct_add]
    ring
  have hRHS : serMul (Rvec h U) (Lvec h U) (Fin.rev ⟨t, by omega⟩) =
      (e + T *ᵥ (P *ᵥ x)) ⬝ᵥ (unitVec (Fin.last N) + Pᵀ *ᵥ (Jm *ᵥ x)) := by
    rw [serMul_rev, hR, hL]
  have e0 : e (Fin.last N) = 0 := by
    simp only [hedef, unitVec, Pi.single_apply]
    rw [ite_eq_right]
    intro h'; have := congrArg Fin.val h'; simp at this; omega
  have h1 : (Jm *ᵥ e) ⬝ᵥ (P *ᵥ x) = (P *ᵥ x) (Fin.rev ⟨t, by omega⟩) := by
    rw [hedef, Jm_mulVec_unitVec, unitVec, single_one_dotProduct]
  have h2 : (T *ᵥ (P *ᵥ x)) ⬝ᵥ unitVec (Fin.last N) = (P *ᵥ x) (Fin.rev ⟨t, by omega⟩) := by
    rw [unitVec, dotProduct_single_one, hlast]
  have h3 : e ⬝ᵥ unitVec (Fin.last N) = 0 := by rw [unitVec, dotProduct_single_one, e0]
  have h4 : e ⬝ᵥ (Pᵀ *ᵥ (Jm *ᵥ x)) = (Jm *ᵥ x) ⬝ᵥ (P *ᵥ e) := by
    rw [Matrix.dotProduct_transpose_mulVec]
  have h5 : (T *ᵥ (P *ᵥ x)) ⬝ᵥ (Pᵀ *ᵥ (Jm *ᵥ x)) = (Jm *ᵥ x) ⬝ᵥ ((P * T * P) *ᵥ x) := by
    rw [Matrix.dotProduct_transpose_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hLHS, hRHS, add_dotProduct, dotProduct_add, dotProduct_add, h2, h3, h4, h5, h1]
  ring

end Gradient

section Terminal

variable {K : Type*} [CommRing K] {N : ℕ} {h : ℕ → K}

theorem serMul_unitVec_last_left (x : Fin (N + 1) → K) (hx : x 0 = 1) :
    serMul (unitVec (Fin.last N)) x = unitVec (Fin.last N) := by
  rw [serMul_comm]
  unfold serMul
  rw [mulMat_mulVec_unitVec_last]
  ext i
  simp [unitVec, Pi.single_apply, hx]

theorem Lvec_zero (U : CutList N) : Lvec h U 0 = 1 := Rvec_zero h U.rev

theorem serMul_zero_coeff (x y : Fin (N + 1) → K) : serMul x y 0 = x 0 * y 0 := by
  unfold serMul
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
  · rw [mulMat_apply_self]
  · intro b _ hb
    rw [mulMat_row_zero, ite_eq_right hb, zero_mul]
  · simp

theorem serMul_smul_left (c : K) (x y : Fin (N + 1) → K) : serMul (c • x) y = c • serMul x y := by
  unfold serMul
  rw [mulMat_smul, Matrix.smul_mulVec]

theorem dotProduct_Jm_mulVec (x y : Fin (N + 1) → K) : x ⬝ᵥ (Jm *ᵥ y) = (Jm *ᵥ x) ⬝ᵥ y := by
  conv_lhs => rw [← Jm_transpose (K := K) (N := N)]
  rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

/-- `[z^N] (M_h R_U) = (J h) · (P_U h)`. -/
theorem top_coeff_hVec_Rvec (U : CutList N) :
    serMul (hVec h) (Rvec h U) (Fin.last N) = (Jm *ᵥ hVec h) ⬝ᵥ (Pmat h U *ᵥ hVec h) := by
  have hN : (hVec h : Fin (N + 1) → K) (Fin.last N) = 0 := by simp [hVec]
  rw [serMul_last]
  unfold Rvec
  rw [Matrix.mulVec_add, dotProduct_add, Jm_mulVec_unitVec]
  simp only [unitVec, dotProduct_single_one]
  rw [Fin.rev_zero, hN, zero_add, dotProduct_Jm_mulVec]

/-- `eq:terminal`: `[z^N] ℋ R_U L_U = χ_U`. -/
theorem terminal_coeff (h0 : h 0 = 1) (U : CutList N) :
    serMul (hFull h) (serMul (Rvec h U) (Lvec h U)) (Fin.last N) = chi h U := by
  have hR0 := Rvec_zero h U
  have hPM := Pmat_mulVec_hMat_Rvec h h0 U
  have hMR : hMat h *ᵥ Rvec h U = serMul (hVec h) (Rvec h U) := by
    unfold hMat; rw [mulMat_mulVec]
  rw [← serMul_assoc, serMul_last, Jm_mulVec_Lvec h0 U, hFull_eq, serMul_add_left,
    serMul_smul_left, serMul_unitVec_last_left _ hR0, add_dotProduct, dotProduct_add,
    dotProduct_add]
  have e1 : (serMul (hVec h) (Rvec h U)) ⬝ᵥ unitVec (Fin.last N) =
      (Jm *ᵥ hVec h) ⬝ᵥ (Pmat h U *ᵥ hVec h) := by
    rw [unitVec, dotProduct_single_one, top_coeff_hVec_Rvec]
  have e2 : (serMul (hVec h) (Rvec h U)) ⬝ᵥ ((Pmat h U)ᵀ *ᵥ (Jm *ᵥ hVec h)) = 0 := by
    rw [Matrix.dotProduct_transpose_mulVec, ← hMR, hPM, dotProduct_zero]
  have e3 : (h N • (unitVec (Fin.last N) : Fin (N + 1) → K)) ⬝ᵥ unitVec (Fin.last N) = h N := by
    rw [smul_dotProduct, unitVec, dotProduct_single_one]; simp
  have e4 : (h N • (unitVec (Fin.last N) : Fin (N + 1) → K)) ⬝ᵥ
      ((Pmat h U)ᵀ *ᵥ (Jm *ᵥ hVec h)) = 0 := by
    rw [smul_dotProduct, Matrix.dotProduct_transpose_mulVec, Pmat_mulVec_unitVec_last]
    simp
  rw [e1, e2, e3, e4, chi_eq_dot]
  ring

/-- `eq:border-gradient` for `1 ≤ t ≤ N`: `∂_{h_t} χ_U = [z^{N-t}] R_U L_U`.  The statement is for
every `t ≤ N`; `t = 0` is excluded by `d h_0 = d 1 = 0`, so `CoordDerivFull` fails there unless `K`
is trivial. -/
theorem deriv_chi_eq_coeff_full {R : Type*} [CommSemiring R] [Algebra R K] {d : Derivation R K K}
    (h0 : h 0 = 1) (U : CutList N) {t : ℕ} (htN : t ≤ N)
    (hd : CoordDerivFull d h N t) :
    d (chi h U) = serMul (Rvec h U) (Lvec h U) (Fin.rev ⟨t, by omega⟩) := by
  rcases Nat.lt_or_ge t N with ht | ht
  · exact deriv_chi_eq_coeff h0 U ht hd
  · have htN' : t = N := le_antisymm htN ht
    subst htN'
    have e : (Fin.rev ⟨t, by omega⟩ : Fin (t + 1)) = 0 := by apply Fin.ext; simp
    rw [e, serMul_zero_coeff, Rvec_zero, Lvec_zero, mul_one]
    exact deriv_chi_last h0 U hd

end Terminal

end SkewRibbonAYB
