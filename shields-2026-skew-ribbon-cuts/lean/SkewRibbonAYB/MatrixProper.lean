/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/MatrixProper.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.MatrixSeries

/-!
# The proper inverse at the fixed unit

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:two-readings`, subsection
"The proper inverse at the fixed unit" (`eq:proper`, `eq:riccati`).

A ribbon is carried by its list of cuts, a strictly increasing `CutList` of positions in
`(0, N)`; its reversal is `CutList.rev`.  For a sequence `h : ℕ → K` with `h 0 = 1` (the
generators `h_j`; `h_N` is the free terminal generator), `hVec h = e_0 + ∑_{j<N} h_j e_j` is the
paper's `h` and `hMat h = M_h`.  For a cut list `U`:

* `Kmat h U = E M_h Eᵗ`, unit lower triangular (`det_Kmat`), with inverse `Kinv h U`;
* `Pmat h U = -Eᵗ K⁻¹ E` (`SkewRibbonAYB.properInverse`), `Rvec h U = e_0 + P_U h`,
  `Lvec h U = R_{U*}`, and the gauged `Qmat h U = M_{R_U}⁻¹ P_U M_{R_U}`.

The reflection `P_{U*} = P_U^†` (`Pmat_rev`) and the shape of `R_U` (constant coefficient one,
`P_U M_h R_U = 0`) are proved here; the Riccati system is in `MatrixRiccati`.  Sorry-free.
-/

open scoped Matrix

namespace SkewRibbonAYB

open Matrix Finset

/-- A cut list of weight `N`: strictly increasing positions in `(0, N)`. -/
structure CutList (N : ℕ) where
  /-- the number of cuts -/
  size : ℕ
  /-- the cut positions in increasing order -/
  pos : Fin size → Fin (N + 1)
  strictMono : StrictMono pos
  pos_pos : ∀ a, 0 < (pos a : ℕ)
  pos_lt : ∀ a, (pos a : ℕ) < N

namespace CutList

variable {N : ℕ}

/-- The cut positions as an embedding. -/
def emb (U : CutList N) : Fin U.size ↪ Fin (N + 1) := ⟨U.pos, U.strictMono.injective⟩

@[simp] theorem emb_apply (U : CutList N) (a : Fin U.size) : U.emb a = U.pos a := rfl

/-- The reversed cut list `U*`, with cut positions `N - x`. -/
@[reducible] def rev (U : CutList N) : CutList N where
  size := U.size
  pos a := (U.pos a.rev).rev
  strictMono := by
    intro a b hab
    have h1 : U.pos b.rev < U.pos a.rev := U.strictMono (Fin.rev_lt_rev.mpr hab)
    exact Fin.rev_lt_rev.mpr h1
  pos_pos := by
    intro a
    have := U.pos_lt a.rev
    simp only [Fin.val_rev]
    omega
  pos_lt := by
    intro a
    have := U.pos_pos a.rev
    simp only [Fin.val_rev]
    omega

@[simp] theorem rev_pos (U : CutList N) (a : Fin U.size) :
    U.rev.pos a = (U.pos a.rev).rev := rfl

theorem rev_rev (U : CutList N) : U.rev.rev = U := by
  cases U with
  | mk size pos sm pp pl =>
    change CutList.mk size _ _ _ _ = CutList.mk size pos sm pp pl
    congr 1
    funext a
    simp

end CutList

section Proper

variable {K : Type*} [CommRing K] {N : ℕ}

/-- `hVec h = e_0 + ∑_{0<j<N} h_j e_j`: the paper's `h`, without the terminal generator. -/
def hVec (h : ℕ → K) : Fin (N + 1) → K := fun i => if (i : ℕ) < N then h i else 0

/-- `hFull h = h + h_N e_N`, the paper's `ℋ`. -/
def hFull (h : ℕ → K) : Fin (N + 1) → K := fun i => h i

/-- `M_h`. -/
def hMat (h : ℕ → K) : Mat N K := mulMat (hVec h)

theorem hFull_eq (h : ℕ → K) :
    (hFull h : Fin (N + 1) → K) = hVec h + h N • unitVec (Fin.last N) := by
  ext i
  simp only [hFull, hVec, Pi.add_apply, unitVec, Pi.smul_apply, smul_eq_mul]
  by_cases hi : (i : ℕ) < N
  · have : i ≠ Fin.last N := fun h' => by rw [h'] at hi; simp at hi
    simp [hi, this]
  · have : i = Fin.last N := Fin.ext (by have := i.isLt; simp; omega)
    subst this
    simp

theorem hVec_zero (h : ℕ → K) (hN : 0 < N) : (hVec h : Fin (N + 1) → K) 0 = h 0 := by
  simp [hVec, hN]

/-- `K = E M_h Eᵗ`, the block of `M_h` on the retained positions. -/
def Kmat (h : ℕ → K) (U : CutList N) : Matrix (Fin U.size) (Fin U.size) K :=
  (hMat h).submatrix U.pos U.pos

theorem Kmat_apply (h : ℕ → K) (U : CutList N) (a b : Fin U.size) :
    Kmat h U a b = if (U.pos b : ℕ) ≤ U.pos a then
      hVec h ⟨(U.pos a : ℕ) - U.pos b, lt_of_le_of_lt (Nat.sub_le _ _) (U.pos a).isLt⟩ else 0 := by
  unfold Kmat hMat
  rw [Matrix.submatrix_apply, mulMat_apply]

theorem Kmat_diag (h : ℕ → K) (U : CutList N) (a : Fin U.size) : Kmat h U a a = h 0 := by
  unfold Kmat hMat
  rw [Matrix.submatrix_apply, mulMat_apply_self]
  exact hVec_zero h (lt_of_le_of_lt (Nat.zero_le _) (U.pos_lt a))

theorem Kmat_zero_of_lt (h : ℕ → K) (U : CutList N) {a b : Fin U.size} (hab : a < b) :
    Kmat h U a b = 0 := by
  unfold Kmat hMat
  rw [Matrix.submatrix_apply]
  exact mulMat_apply_of_lt _ (U.strictMono hab)

/-- `K` is unit lower triangular. -/
theorem det_Kmat (h : ℕ → K) (h0 : h 0 = 1) (U : CutList N) : (Kmat h U).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (fun a b hab => Kmat_zero_of_lt h U hab)]
  simp [Kmat_diag, h0]

theorem isUnit_det_Kmat (h : ℕ → K) (h0 : h 0 = 1) (U : CutList N) : IsUnit (Kmat h U).det := by
  rw [det_Kmat h h0]; exact isUnit_one

/-- `K⁻¹`. -/
noncomputable def Kinv (h : ℕ → K) (U : CutList N) : Matrix (Fin U.size) (Fin U.size) K :=
  (Kmat h U)⁻¹

theorem Kmat_mul_Kinv (h : ℕ → K) (h0 : h 0 = 1) (U : CutList N) :
    Kmat h U * Kinv h U = 1 := Matrix.mul_nonsing_inv _ (isUnit_det_Kmat h h0 U)

theorem Kinv_mul_Kmat (h : ℕ → K) (h0 : h 0 = 1) (U : CutList N) :
    Kinv h U * Kmat h U = 1 := Matrix.nonsing_inv_mul _ (isUnit_det_Kmat h h0 U)

/-- The proper inverse `P_U = -Eᵗ K⁻¹ E`, `eq:proper`. -/
noncomputable def Pmat (h : ℕ → K) (U : CutList N) : Mat N K :=
  properInverse U.emb (Kinv h U)

/-- `R_U = e_0 + P_U h`, `eq:proper`. -/
noncomputable def Rvec (h : ℕ → K) (U : CutList N) : Fin (N + 1) → K :=
  unitVec 0 + Pmat h U *ᵥ hVec h

/-- `L_U = R_{U*}`. -/
noncomputable def Lvec (h : ℕ → K) (U : CutList N) : Fin (N + 1) → K := Rvec h U.rev

/-- `Q_U = M_{R_U}⁻¹ P_U M_{R_U}`, `eq:proper`. -/
noncomputable def Qmat (h : ℕ → K) (U : CutList N) : Mat N K :=
  mulMat (recipVec (Rvec h U)) * Pmat h U * mulMat (Rvec h U)

end Proper

section Entries

variable {ι I : Type*} [DecidableEq ι] {K : Type*} [CommRing K]

theorem restrict_apply (e : I ↪ ι) (a : I) (i : ι) :
    (restrict (K := K) e) a i = if e a = i then 1 else 0 := by
  simp [restrict, Matrix.one_apply]

variable [Fintype I]

theorem properInverse_apply (e : I ↪ ι) (B : Matrix I I K) (i j : ι) :
    properInverse e B i j =
      -∑ a, ∑ b, (if e a = i then 1 else 0) * B a b * (if e b = j then 1 else 0) := by
  simp only [properInverse, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
    restrict_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem properInverse_left_zero (e : I ↪ ι) (B : Matrix I I K) {i : ι} (hi : ∀ a, e a ≠ i)
    (j : ι) : properInverse e B i j = 0 := by
  rw [properInverse_apply]
  simp [hi]

theorem properInverse_right_zero (e : I ↪ ι) (B : Matrix I I K) {j : ι} (hj : ∀ b, e b ≠ j)
    (i : ι) : properInverse e B i j = 0 := by
  rw [properInverse_apply]
  simp [hj]

end Entries

section Shape

variable {K : Type*} [CommRing K] {N : ℕ}

theorem Pmat_left_zero (h : ℕ → K) (U : CutList N) {i : Fin (N + 1)} (hi : ∀ a, U.pos a ≠ i)
    (j : Fin (N + 1)) : Pmat h U i j = 0 := properInverse_left_zero U.emb _ hi j

theorem Pmat_right_zero (h : ℕ → K) (U : CutList N) {j : Fin (N + 1)} (hj : ∀ b, U.pos b ≠ j)
    (i : Fin (N + 1)) : Pmat h U i j = 0 := properInverse_right_zero U.emb _ hj i

theorem Pmat_row_zero (h : ℕ → K) (U : CutList N) (j : Fin (N + 1)) : Pmat h U 0 j = 0 :=
  Pmat_left_zero h U (fun a ha => by have := U.pos_pos a; rw [ha] at this; simp at this) j

theorem Pmat_col_last (h : ℕ → K) (U : CutList N) (i : Fin (N + 1)) :
    Pmat h U i (Fin.last N) = 0 :=
  Pmat_right_zero h U (fun a ha => by
    have := U.pos_lt a; rw [ha] at this; simp at this) i

theorem Pmat_mulVec_unitVec_last (h : ℕ → K) (U : CutList N) :
    Pmat h U *ᵥ unitVec (Fin.last N) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, unitVec, Pi.zero_apply]
  rw [Finset.sum_eq_single (Fin.last N)]
  · simp [Pmat_col_last]
  · intro b _ hb; simp [hb]
  · simp

theorem Pmat_contract (h : ℕ → K) (h0 : h 0 = 1) (U : CutList N) :
    Pmat h U * hMat h * Pmat h U = -Pmat h U := by
  apply properInverse_contract U.emb (hMat h) (Kinv h U)
  exact Kmat_mul_Kinv h h0 U

theorem Rvec_zero (h : ℕ → K) (U : CutList N) : Rvec h U 0 = 1 := by
  simp [Rvec, unitVec, Matrix.mulVec, dotProduct, Pmat_row_zero]

/-- `P_U M_h R_U = 0`. -/
theorem Pmat_mulVec_hMat_Rvec (h : ℕ → K) (h0 : h 0 = 1) (U : CutList N) :
    Pmat h U *ᵥ (hMat h *ᵥ Rvec h U) = 0 := by
  have hc := Pmat_contract h h0 U
  have e1 : (hMat h : Mat N K) *ᵥ unitVec 0 = hVec h := mulMat_mulVec_unitVec_zero _
  have h2 : Pmat h U *ᵥ (hMat h *ᵥ (Pmat h U *ᵥ hVec h)) = -(Pmat h U *ᵥ hVec h) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc, Matrix.neg_mulVec]
  unfold Rvec
  rw [Matrix.mulVec_add, Matrix.mulVec_add, e1, h2]
  simp

end Shape

section Reflection

theorem sum_rev_rev {K : Type*} [CommRing K] {n : ℕ} (F : Fin n → Fin n → K) :
    ∑ a : Fin n, ∑ b : Fin n, F a.rev b.rev = ∑ a : Fin n, ∑ b : Fin n, F a b := by
  calc ∑ a : Fin n, ∑ b : Fin n, F a.rev b.rev = ∑ a : Fin n, ∑ b : Fin n, F a.rev b :=
        Finset.sum_congr rfl fun a _ => Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
    _ = ∑ a : Fin n, ∑ b : Fin n, F a b := Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)

variable {K : Type*} [CommRing K] {N : ℕ}

theorem Kmat_rev (h : ℕ → K) (U : CutList N) : Kmat h U.rev = adag (Kmat h U) := by
  ext a b
  rw [Kmat_apply, adag_apply, Kmat_apply]
  have hb := U.pos_lt a.rev
  have hb' := U.pos_lt b.rev
  by_cases hle : (U.pos a.rev : ℕ) ≤ U.pos b.rev
  · rw [ite_eq_left (by simp; omega), ite_eq_left hle]
    congr 1
    ext; simp; omega
  · rw [ite_eq_right (by simp; omega), ite_eq_right hle]

theorem Kinv_rev (h : ℕ → K) (h0 : h 0 = 1) (U : CutList N) :
    Kinv h U.rev = adag (Kinv h U) := by
  have h1 : Kmat h U.rev * adag (Kinv h U) = 1 := by
    rw [Kmat_rev, ← adag_mul, Kinv_mul_Kmat h h0 U, adag_one]
  calc Kinv h U.rev = Kinv h U.rev * (Kmat h U.rev * adag (Kinv h U)) := by
        rw [h1, Matrix.mul_one]
    _ = (Kinv h U.rev * Kmat h U.rev) * adag (Kinv h U) := by rw [Matrix.mul_assoc]
    _ = adag (Kinv h U) := by rw [Kinv_mul_Kmat h h0 U.rev, Matrix.one_mul]

/-- `P_{U*} = P_U^†`. -/
theorem Pmat_rev (h : ℕ → K) (h0 : h 0 = 1) (U : CutList N) :
    Pmat h U.rev = dag (Pmat h U) := by
  ext i j
  rw [dag_apply]
  unfold Pmat
  rw [Kinv_rev h h0 U, properInverse_apply, properInverse_apply]
  congr 1
  have e1 : ∀ a b : Fin U.size,
      (if U.rev.emb a = i then (1 : K) else 0) * adag (Kinv h U) a b *
        (if U.rev.emb b = j then 1 else 0) =
      (fun a b : Fin U.size => (if U.pos a = i.rev then (1 : K) else 0) * Kinv h U b a *
        (if U.pos b = j.rev then 1 else 0)) a.rev b.rev := by
    intro a b
    simp only [adag_apply, CutList.emb_apply, Fin.rev_eq_iff]
  simp only [e1]
  rw [sum_rev_rev (fun a b : Fin U.size => (if U.pos a = i.rev then (1 : K) else 0) *
    Kinv h U b a * (if U.pos b = j.rev then 1 else 0)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [CutList.emb_apply]
  by_cases ha : U.pos b = i.rev <;> by_cases hb : U.pos a = j.rev <;> simp [ha, hb]

end Reflection

end SkewRibbonAYB
