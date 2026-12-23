/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NoncommRing

/-!
# Column operators: Toeplitz matrices and the response matrix `P(C)`

Formalizes `shields-2026-skew-ribbon-fourier.tex`, section `sec:columns`
(`lem:column-comparison`, `prop:column-period`, `eq:first-diagonal`).

Pure matrix algebra over a commutative ring `A`; no ribbons.  `toep f` is the lower triangular
Toeplitz matrix `M_f` of a power series `f` acting on `A[w]/(w^m)` in the basis `1, w, …, w^{m-1}`
(`toep_mul`, `toep_mulVec`).  `diagMat c` is the diagonal matrix of a column of bits.
`pmat c H = (I - C M_H)⁻¹ C` is defined by the Neumann sum.  `Disp n X` says that `X` vanishes on
the diagonals of displacement below `n`, that is, `X` raises the `w`-order by at least `n`.

The commutator identities of `prop:column-period` are `pmat_comm_pmat_clear` and
`pmat_comm_pmat`, the difference `D = P_u^{(1)} - P_u^{(2)}` is rewritten as
`toep (sinv V₁) * [P, M_R] * M_{V₂}` in `pconj_sub_pconj`, and `eq:first-diagonal` is
`first_diagonal`.

Sorry-free.
-/

namespace SkewRibbonFourier

namespace Grid

open Finset
open scoped Matrix

variable {A : Type*} [CommRing A] {m : ℕ}

/-- Square matrices indexed by the rows `0, …, m - 1`. -/
abbrev Mat (m : ℕ) (A : Type*) : Type _ := Matrix (Fin m) (Fin m) A

/-! ### Toeplitz matrices -/

/-- The lower triangular Toeplitz matrix `M_f` of a power series: multiplication by `f` on
`A[w]/(w^m)`. -/
noncomputable def toep (f : PowerSeries A) : Mat m A :=
  Matrix.of fun i j => if j.val ≤ i.val then PowerSeries.coeff (i.val - j.val) f else 0

theorem toep_apply (f : PowerSeries A) (i j : Fin m) :
    toep f i j = if j.val ≤ i.val then PowerSeries.coeff (i.val - j.val) f else 0 := rfl

/-- The coefficient vector `(f_0, …, f_{m-1})` of a power series. -/
noncomputable def coeffVec (f : PowerSeries A) : Fin m → A := fun i => PowerSeries.coeff i.val f

/-- A convolution over the rows `0 ≤ k < m` reduces to the antidiagonal sum. -/
theorem sum_fin_toep (a b : ℕ → A) (i : Fin m) (j : ℕ) :
    ∑ k : Fin m, (if k.val ≤ i.val then a (i.val - k.val) else 0) *
        (if j ≤ k.val then b (k.val - j) else 0) =
      if j ≤ i.val then ∑ l ∈ range (i.val - j + 1), a (i.val - j - l) * b l else 0 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k => (if k ≤ i.val then a (i.val - k) else 0) * (if j ≤ k then b (k - j) else 0)) m]
  by_cases hji : j ≤ i.val
  · simp only [hji, ↓reduceIte]
    have hsub : Ico j (i.val + 1) ⊆ range m := by
      intro k hk
      have := (Finset.mem_Ico.mp hk).2
      have := i.isLt
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr (by congr 1; omega) fun l hl => ?_
      have hl' := Finset.mem_range.mp hl
      have h1 : j + l ≤ i.val := by
        have : i.val + 1 - j = i.val - j + 1 := by omega
        omega
      simp only [h1, Nat.le_add_right, ↓reduceIte]
      congr 2 <;> omega
    · intro k hk hk'
      have hk1 := Finset.mem_Ico.not.mp hk'
      by_cases h1 : k ≤ i.val
      · have : ¬ j ≤ k := fun h => hk1 ⟨h, by omega⟩
        simp [this]
      · simp [h1]
  · simp only [hji, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : k ≤ i.val
    · have : ¬ j ≤ k := by omega
      simp [this]
    · simp [h1]

theorem toep_mul (f g : PowerSeries A) : toep (m := m) (f * g) = toep f * toep g := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [toep_apply]
  rw [sum_fin_toep (fun l => PowerSeries.coeff l f) (fun l => PowerSeries.coeff l g) i j]
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    rw [mul_comm f g, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  · simp only [hji, ↓reduceIte]

theorem toep_one : toep (m := m) (1 : PowerSeries A) = 1 := by
  ext i j
  rw [toep_apply, Matrix.one_apply, PowerSeries.coeff_one]
  by_cases h : i = j
  · subst h; simp
  · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
    by_cases hji : j.val ≤ i.val
    · have : i.val - j.val ≠ 0 := by omega
      simp [hji, this, h]
    · simp [hji, h]

theorem toep_zero : toep (m := m) (0 : PowerSeries A) = 0 := by
  ext i j
  simp [toep_apply]

theorem toep_add (f g : PowerSeries A) : toep (m := m) (f + g) = toep f + toep g := by
  ext i j
  by_cases h : j.val ≤ i.val <;> simp [toep_apply, h]

theorem toep_sub (f g : PowerSeries A) : toep (m := m) (f - g) = toep f - toep g := by
  ext i j
  by_cases h : j.val ≤ i.val <;> simp [toep_apply, h]

/-- Multiplication by a power series on `A[w]/(w^m)`, as a ring homomorphism. -/
noncomputable def toepHom (m : ℕ) (A : Type*) [CommRing A] : PowerSeries A →+* Mat m A where
  toFun := toep
  map_one' := toep_one
  map_mul' := toep_mul
  map_zero' := toep_zero
  map_add' := toep_add

@[simp] theorem toepHom_apply (f : PowerSeries A) : toepHom m A f = toep f := rfl

theorem toep_comm (f g : PowerSeries A) : toep (m := m) f * toep g = toep g * toep f := by
  rw [← toep_mul, ← toep_mul, mul_comm]

theorem toep_mulVec (f g : PowerSeries A) :
    toep (m := m) f *ᵥ coeffVec g = coeffVec (f * g) := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  simp only [toep_apply, coeffVec]
  have h := sum_fin_toep (fun l => PowerSeries.coeff l f) (fun l => PowerSeries.coeff l g) i 0
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h
  rw [h, mul_comm f g, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- The diagonal matrix of a column of bits `c`. -/
def diagMat (c : ℕ → A) : Mat m A := Matrix.diagonal fun i => c i.val

/-! ### Order raising: `Disp` -/

/-- `Disp n X`: `X` vanishes on the diagonals of displacement below `n`, so `X` maps `w^j` into
`w^{j+n} A[w]/(w^m)`; `X` raises the `w`-order by at least `n`.  `Disp 0` is lower triangular,
`Disp 1` strictly lower triangular. -/
def Disp (n : ℕ) (X : Mat m A) : Prop := ∀ i j : Fin m, i.val < j.val + n → X i j = 0

namespace Disp

theorem mono {a b : ℕ} {X : Mat m A} (h : b ≤ a) (hX : Disp a X) : Disp b X :=
  fun i j hij => hX i j (by omega)

theorem zero (n : ℕ) : Disp n (0 : Mat m A) := fun _ _ _ => rfl

theorem add {n : ℕ} {X Y : Mat m A} (hX : Disp n X) (hY : Disp n Y) : Disp n (X + Y) :=
  fun i j h => by simp [hX i j h, hY i j h]

theorem sub {n : ℕ} {X Y : Mat m A} (hX : Disp n X) (hY : Disp n Y) : Disp n (X - Y) :=
  fun i j h => by simp [hX i j h, hY i j h]

theorem neg {n : ℕ} {X : Mat m A} (hX : Disp n X) : Disp n (-X) :=
  fun i j h => by simp [hX i j h]

theorem sum {ι : Type*} (s : Finset ι) {n : ℕ} {X : ι → Mat m A}
    (h : ∀ x ∈ s, Disp n (X x)) : Disp n (∑ x ∈ s, X x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem mul {a b : ℕ} {X Y : Mat m A} (hX : Disp a X) (hY : Disp b Y) : Disp (a + b) (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : i.val < k.val + a
  · rw [hX i k hk, zero_mul]
  · rw [hY k j (by omega), mul_zero]

theorem eq_zero_of_ge {n : ℕ} {X : Mat m A} (hn : m ≤ n) (hX : Disp n X) : X = 0 := by
  ext i j
  exact hX i j (by have := i.isLt; omega)

theorem pow {X : Mat m A} (hX : Disp 1 X) (n : ℕ) : Disp n (X ^ n) := by
  induction n with
  | zero =>
    intro i j hij
    have : i.val < j.val := by simpa using hij
    rw [pow_zero, Matrix.one_apply_ne]
    exact fun e => by subst e; omega
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hX

theorem one : Disp 0 (1 : Mat m A) := by
  intro i j hij
  rw [Matrix.one_apply_ne]
  exact fun e => by subst e; omega

theorem diag (c : ℕ → A) : Disp 0 (diagMat (m := m) c) := by
  intro i j hij
  rw [diagMat, Matrix.diagonal_apply_ne]
  exact fun e => by subst e; omega

/-- Entries on the first allowed diagonal of two matrices that differ by a `Disp (k + 1)` matrix
agree. -/
theorem eq_on_diagonal {k : ℕ} {X Y : Mat m A} (h : Disp (k + 1) (X - Y)) (i j : Fin m)
    (hij : i.val = j.val + k) : X i j = Y i j := by
  have := h i j (by omega)
  rwa [Matrix.sub_apply, sub_eq_zero] at this

theorem mulVec_eq_zero {k s : ℕ} {X : Mat m A} (hX : Disp k X) {v : Fin m → A}
    (hv : ∀ j : Fin m, j.val < s → v j = 0) (i : Fin m) (hi : i.val < s + k) :
    (X *ᵥ v) i = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j.val < s
  · rw [hv j hj, mul_zero]
  · rw [hX i j (by omega), zero_mul]

end Disp

theorem disp_toep {f : PowerSeries A} {k : ℕ} (hf : ∀ i < k, PowerSeries.coeff i f = 0) :
    Disp k (toep (m := m) f) := by
  intro i j hij
  rw [toep_apply]
  by_cases h : j.val ≤ i.val
  · simp only [h, ↓reduceIte]
    exact hf _ (by omega)
  · simp [h]

/-- A series with constant coefficient one gives a unit lower triangular matrix. -/
theorem disp_toep_sub_one {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1) :
    Disp 1 (toep (m := m) f - 1) := by
  rw [← toep_one, ← toep_sub]
  refine disp_toep fun i hi => ?_
  have : i = 0 := by omega
  subst this
  simp [hf]

theorem disp_toep_one {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1) :
    Disp 0 (toep (m := m) f) := by
  have h := (disp_toep_sub_one (m := m) hf).mono (Nat.zero_le 1)
  simpa using h.add Disp.one

/-! ### Neumann sums and the response matrix `P(C)` -/

/-- The Neumann sum `∑_{n<m} X^n`, the inverse of `1 - X` for a strictly lower triangular `X`. -/
def ginv (X : Mat m A) : Mat m A := ∑ n ∈ range m, X ^ n

theorem one_sub_mul_ginv {X : Mat m A} (hX : Disp 1 X) : (1 - X) * ginv X = 1 := by
  have h : X ^ m = 0 := Disp.eq_zero_of_ge le_rfl (hX.pow m)
  rw [ginv, mul_neg_geom_sum, h, sub_zero]

theorem ginv_mul_one_sub {X : Mat m A} (hX : Disp 1 X) : ginv X * (1 - X) = 1 := by
  have h : X ^ m = 0 := Disp.eq_zero_of_ge le_rfl (hX.pow m)
  rw [ginv, geom_sum_mul_neg, h, sub_zero]

theorem disp_ginv {X : Mat m A} (hX : Disp 1 X) : Disp 0 (ginv X) :=
  Disp.sum _ fun n _ => (hX.pow n).mono (Nat.zero_le n)

theorem disp_ginv_sub_one {X : Mat m A} (hX : Disp 1 X) : Disp 1 (ginv X - 1) := by
  have h1 := one_sub_mul_ginv hX
  rw [sub_mul, one_mul, sub_eq_iff_eq_add] at h1
  have h : ginv X - 1 = X * ginv X := by
    rw [sub_eq_iff_eq_add']
    exact h1
  rw [h]
  simpa using hX.mul (disp_ginv hX)

theorem disp_toep_mul_diag {H : PowerSeries A} (hH : PowerSeries.constantCoeff H = 0) (c : ℕ → A) :
    Disp 1 (diagMat (m := m) c * toep H) ∧ Disp 1 (toep (m := m) H * diagMat c) := by
  have hT : Disp 1 (toep (m := m) H) := disp_toep fun i hi => by
    have : i = 0 := by omega
    subst this
    simpa using hH
  exact ⟨by simpa using (Disp.diag c).mul hT, by simpa using hT.mul (Disp.diag c)⟩

/-- `P(C) = (I - C M_H)⁻¹ C` (`sec:columns`). -/
noncomputable def pmat (c : ℕ → A) (H : PowerSeries A) : Mat m A :=
  ginv (diagMat c * toep H) * diagMat c

section Pmat

variable {H : PowerSeries A} (hH : PowerSeries.constantCoeff H = 0) (c : ℕ → A)
include hH

theorem one_sub_mul_pmat : (1 - diagMat c * toep H) * pmat (m := m) c H = diagMat c := by
  rw [pmat, ← mul_assoc, one_sub_mul_ginv (disp_toep_mul_diag hH c).1, one_mul]

theorem pmat_mul_one_sub : pmat (m := m) c H * (1 - toep H * diagMat c) = diagMat c := by
  have h1 := ginv_mul_one_sub (disp_toep_mul_diag (m := m) hH c).1
  rw [pmat]
  calc ginv (diagMat c * toep H) * diagMat c * (1 - toep H * diagMat c)
      = ginv (diagMat c * toep H) * (1 - diagMat c * toep H) * diagMat c := by
        noncomm_ring
    _ = diagMat c := by rw [h1, one_mul]

theorem pmat_eq : pmat (m := m) c H = diagMat c + diagMat c * toep H * pmat c H := by
  have h := one_sub_mul_pmat (m := m) hH c
  rw [sub_mul, one_mul, sub_eq_iff_eq_add] at h
  exact h

theorem disp_pmat : Disp 0 (pmat (m := m) c H) := by
  simpa [pmat] using (disp_ginv (disp_toep_mul_diag hH c).1).mul (Disp.diag c)

theorem disp_pmat_sub_diag : Disp 1 (pmat (m := m) c H - diagMat c) := by
  have h : pmat (m := m) c H - diagMat c = (ginv (diagMat c * toep H) - 1) * diagMat c := by
    rw [pmat, sub_mul, one_mul]
  rw [h]
  simpa using (disp_ginv_sub_one (disp_toep_mul_diag hH c).1).mul (Disp.diag c)

/-- The response of the column equation: `Z = C (T + H Z)` holds for `Z = P(C) T`. -/
theorem pmat_mulVec (T : Fin m → A) :
    pmat c H *ᵥ T = diagMat c *ᵥ (T + toep H *ᵥ (pmat c H *ᵥ T)) := by
  conv_lhs => rw [pmat_eq hH c]
  simp [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, mul_assoc]

/-- Uniqueness: the only solution of `Z = C (T + H Z)` is `P(C) T`. -/
theorem pmat_mulVec_unique (T Z : Fin m → A) (hZ : Z = diagMat c *ᵥ (T + toep H *ᵥ Z)) :
    Z = pmat c H *ᵥ T := by
  have h1 := ginv_mul_one_sub (disp_toep_mul_diag (m := m) hH c).1
  have h2 : (1 - diagMat c * toep H) *ᵥ Z = diagMat c *ᵥ T := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    have : diagMat c *ᵥ (toep H *ᵥ Z) = Z - diagMat c *ᵥ T := by
      have := hZ
      rw [Matrix.mulVec_add] at this
      rw [eq_sub_iff_add_eq, add_comm]
      exact this.symm
    rw [this]; abel
  calc Z = (ginv (diagMat c * toep H) * (1 - diagMat c * toep H)) *ᵥ Z := by
        rw [h1, Matrix.one_mulVec]
    _ = pmat c H *ᵥ T := by
        rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_mulVec]
        rfl

end Pmat

section Constant

variable {H : PowerSeries A} (hH : PowerSeries.constantCoeff H = 0)
include hH

omit hH in
/-- A column of zeros gives `P = 0`. -/
theorem pmat_zero : pmat (m := m) (fun _ => (0 : A)) H = 0 := by
  simp [pmat, diagMat]

/-- A column of ones gives `P = M_J`, for `J = (1 - H)⁻¹`. -/
theorem pmat_one {J : PowerSeries A} (hJ : J * (1 - H) = 1) :
    pmat (m := m) (fun _ => (1 : A)) H = toep J := by
  have h1 := one_sub_mul_ginv (disp_toep_mul_diag (m := m) hH (fun _ => (1 : A))).1
  have hD : diagMat (m := m) (fun _ => (1 : A)) = 1 := by simp [diagMat]
  have h2 : toep (m := m) J * (1 - toep H) = 1 := by
    have := congrArg (toep (m := m)) hJ
    rwa [toep_mul, toep_sub, toep_one] at this
  rw [hD, one_mul] at h1
  rw [pmat, hD, mul_one, one_mul]
  calc ginv (toep H) = (toep J * (1 - toep H)) * ginv (toep H) := by rw [h2, one_mul]
    _ = toep J := by rw [mul_assoc, h1, mul_one]

end Constant

/-! ### Conjugation by `M_V` -/

/-- The inverse of a power series with constant coefficient one. -/
noncomputable def sinv (V : PowerSeries A) : PowerSeries A := PowerSeries.invOfUnit V 1

theorem mul_sinv {V : PowerSeries A} (hV : PowerSeries.constantCoeff V = 1) : V * sinv V = 1 :=
  PowerSeries.mul_invOfUnit V 1 (by simpa using hV)

theorem sinv_mul {V : PowerSeries A} (hV : PowerSeries.constantCoeff V = 1) : sinv V * V = 1 :=
  PowerSeries.invOfUnit_mul V 1 (by simpa using hV)

theorem constantCoeff_sinv (V : PowerSeries A) : PowerSeries.constantCoeff (sinv V) = 1 := by
  simp [sinv]

theorem sinv_mul_left {R V : PowerSeries A} (hR : PowerSeries.constantCoeff R = 1)
    (hV : PowerSeries.constantCoeff V = 1) : sinv (R * V) * R = sinv V := by
  have hRV : PowerSeries.constantCoeff (R * V) = 1 := by simp [hR, hV]
  calc sinv (R * V) * R = sinv (R * V) * R * (V * sinv V) := by rw [mul_sinv hV, mul_one]
    _ = (sinv (R * V) * (R * V)) * sinv V := by ring
    _ = sinv V := by rw [sinv_mul hRV, one_mul]

/-- `P_u^{(i)} = M_V⁻¹ P(C) M_V` for the word with prefix series `V` and column `c`. -/
noncomputable def pconj (V : PowerSeries A) (c : ℕ → A) (H : PowerSeries A) : Mat m A :=
  toep (sinv V) * pmat c H * toep V

theorem pconj_mulVec (V : PowerSeries A) (c : ℕ → A) (H F : PowerSeries A) :
    pconj (m := m) V c H *ᵥ coeffVec F =
      toep (sinv V) *ᵥ (pmat c H *ᵥ coeffVec (V * F)) := by
  rw [pconj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, toep_mulVec]

theorem pconj_zero (V : PowerSeries A) (H : PowerSeries A) :
    pconj (m := m) V (fun _ => (0 : A)) H = 0 := by
  simp [pconj, pmat, diagMat]

theorem pconj_one {V H J : PowerSeries A} (hH : PowerSeries.constantCoeff H = 0)
    (hV : PowerSeries.constantCoeff V = 1) (hJ : J * (1 - H) = 1) :
    pconj (m := m) V (fun _ => (1 : A)) H = toep J := by
  rw [pconj, pmat_one hH hJ, ← toep_mul, ← toep_mul]
  congr 1
  calc sinv V * J * V = J * (sinv V * V) := by ring
    _ = J := by rw [sinv_mul hV, mul_one]

/-- Conjugating a matrix with diagonal part `C'` by unit lower triangular matrices keeps the
strictly lower triangular part `P - C'` strictly lower triangular. -/
theorem disp_conj_sub {U W P C' : Mat m A} (hU : Disp 1 (U - 1)) (hW : Disp 1 (W - 1))
    (hP : Disp 1 (P - C')) (hC : Disp 0 C') : Disp 1 (U * P * W - C') := by
  have hP0 : Disp 0 P := by
    simpa using hC.add (hP.mono (Nat.zero_le 1))
  have hW0 : Disp 0 W := by
    simpa using Disp.one.add (hW.mono (Nat.zero_le 1))
  have e : U * P * W - C' = (U - 1) * (P * W) + (P - C') + P * (W - 1) := by noncomm_ring
  rw [e]
  refine ((?_ : Disp 1 ((U - 1) * (P * W))).add hP).add ?_
  · simpa using hU.mul (hP0.mul hW0)
  · simpa using hP0.mul hW

/-- Conjugating a `Disp k` matrix by unit lower triangular matrices changes it by a
`Disp (k + 1)` matrix. -/
theorem disp_conj_sub_self {U W Z : Mat m A} {k : ℕ} (hU : Disp 1 (U - 1)) (hW : Disp 1 (W - 1))
    (hZ : Disp k Z) : Disp (k + 1) (U * Z * W - Z) := by
  have hW0 : Disp 0 W := by
    simpa using Disp.one.add (hW.mono (Nat.zero_le 1))
  have e : U * Z * W - Z = (U - 1) * (Z * W) + Z * (W - 1) := by noncomm_ring
  rw [e]
  have h1 : Disp (1 + (k + 0)) ((U - 1) * (Z * W)) := hU.mul (hZ.mul hW0)
  have h2 : Disp (k + 1) (Z * (W - 1)) := hZ.mul hW
  exact (h1.mono (by omega)).add h2

theorem disp_pconj_sub_diag {V H : PowerSeries A} (hH : PowerSeries.constantCoeff H = 0)
    (hV : PowerSeries.constantCoeff V = 1) (c : ℕ → A) :
    Disp 1 (pconj (m := m) V c H - diagMat c) :=
  disp_conj_sub (disp_toep_sub_one (constantCoeff_sinv V)) (disp_toep_sub_one hV)
    (disp_pmat_sub_diag hH c) (Disp.diag c)

/-- `D_u` and `E_u` are strictly lower triangular: the diagonals of `P_u^{(i)}` all equal `C_u`. -/
theorem disp_pconj_sub_pconj {V V' H : PowerSeries A} (hH : PowerSeries.constantCoeff H = 0)
    (hV : PowerSeries.constantCoeff V = 1) (hV' : PowerSeries.constantCoeff V' = 1) (c : ℕ → A) :
    Disp 1 (pconj (m := m) V c H - pconj V' c H) := by
  have e : pconj (m := m) V c H - pconj V' c H =
      (pconj V c H - diagMat c) - (pconj V' c H - diagMat c) := by abel
  rw [e]
  exact (disp_pconj_sub_diag hH hV c).sub (disp_pconj_sub_diag hH hV' c)

/-! ### The commutator identities and `eq:first-diagonal` -/

/-- The commutator `[C, M_R]`. -/
noncomputable def commMat (c : ℕ → A) (R : PowerSeries A) : Mat m A :=
  diagMat c * toep R - toep R * diagMat c

theorem commMat_apply (c : ℕ → A) (R : PowerSeries A) (i j : Fin m) :
    commMat c R i j =
      if j.val ≤ i.val then PowerSeries.coeff (i.val - j.val) R * (c i.val - c j.val) else 0 := by
  rw [commMat, Matrix.sub_apply, diagMat, Matrix.diagonal_mul, Matrix.mul_diagonal, toep_apply]
  by_cases h : j.val ≤ i.val <;> simp [h]; ring

/-- The diagonal of displacement `i` of `[C, M_R]` is `R_i` times the column differences at shift
`i`; `Disp k` follows from the vanishing of these for the displacements below `k`. -/
theorem disp_commMat {c : ℕ → A} {R : PowerSeries A} {k : ℕ}
    (h : ∀ i j : ℕ, i < k → j + i < m → PowerSeries.coeff i R * (c (j + i) - c j) = 0) :
    Disp k (commMat (m := m) c R) := by
  intro i j hij
  rw [commMat_apply]
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    have := h (i.val - j.val) j.val (by omega) (by have := i.isLt; omega)
    rwa [Nat.add_sub_cancel' hji] at this
  · simp [hji]

section Commutator

variable {H : PowerSeries A} (hH : PowerSeries.constantCoeff H = 0) (c : ℕ → A)
include hH

/-- `(I - C M_H) [P(C), M_R] (I - M_H C) = [C, M_R]`. -/
theorem pmat_comm_pmat_clear (R : PowerSeries A) :
    (1 - diagMat c * toep H) * (pmat (m := m) c H * toep R - toep R * pmat c H) *
        (1 - toep H * diagMat c) = commMat c R := by
  have h1 := one_sub_mul_pmat (m := m) hH c
  have h2 := pmat_mul_one_sub (m := m) hH c
  have hc : toep (m := m) H * toep R = toep R * toep H := toep_comm H R
  calc (1 - diagMat c * toep H) * (pmat (m := m) c H * toep R - toep R * pmat c H) *
        (1 - toep H * diagMat c)
      = ((1 - diagMat c * toep H) * pmat c H) * toep R * (1 - toep H * diagMat c) -
        (1 - diagMat c * toep H) * toep R * (pmat c H * (1 - toep H * diagMat c)) := by
        noncomm_ring
    _ = diagMat c * toep R * (1 - toep H * diagMat c) -
        (1 - diagMat c * toep H) * toep R * diagMat c := by rw [h1, h2]
    _ = commMat c R + diagMat c * (toep H * toep R - toep R * toep H) * diagMat c := by
        rw [commMat]; noncomm_ring
    _ = commMat c R := by rw [hc, sub_self, mul_zero, zero_mul, add_zero]

/-- `[P(C), M_R] = (I - C M_H)⁻¹ [C, M_R] (I - M_H C)⁻¹`. -/
theorem pmat_comm_pmat (R : PowerSeries A) :
    pmat (m := m) c H * toep R - toep R * pmat c H =
      ginv (diagMat c * toep H) * commMat c R * ginv (toep H * diagMat c) := by
  have hl := (disp_toep_mul_diag (m := m) hH c)
  rw [← pmat_comm_pmat_clear hH c R]
  calc pmat (m := m) c H * toep R - toep R * pmat c H
      = (ginv (diagMat c * toep H) * (1 - diagMat c * toep H)) *
          (pmat c H * toep R - toep R * pmat c H) *
          ((1 - toep H * diagMat c) * ginv (toep H * diagMat c)) := by
        rw [ginv_mul_one_sub hl.1, one_sub_mul_ginv hl.2, one_mul, mul_one]
    _ = _ := by noncomm_ring

omit hH in
/-- `D_u = M_{V₁}⁻¹ [P(C_u), M_R] M_{V₂}` for `V₁ = R V₂` (`eq:first-diagonal`). -/
theorem pconj_sub_pconj {R V : PowerSeries A} (hR : PowerSeries.constantCoeff R = 1)
    (hV : PowerSeries.constantCoeff V = 1) :
    pconj (m := m) (R * V) c H - pconj V c H =
      toep (sinv (R * V)) * (pmat c H * toep R - toep R * pmat c H) * toep V := by
  have h1 : toep (m := m) (sinv (R * V)) * toep R = toep (sinv V) := by
    rw [← toep_mul, sinv_mul_left hR hV]
  unfold pconj
  rw [toep_mul R V, ← h1]
  noncomm_ring

/-- `eq:first-diagonal`: if `[C, M_R]` vanishes on the diagonals of displacement below `k`, then
so does `D = P^{(1)} - P^{(2)}`, with `V₁ = R V₂`, and its `k`th diagonal is
`R_k (c_{j+k} - c_j)`. -/
theorem first_diagonal {R V : PowerSeries A} (hR : PowerSeries.constantCoeff R = 1)
    (hV : PowerSeries.constantCoeff V = 1) {k : ℕ} (hk : Disp k (commMat (m := m) c R)) :
    Disp k (pconj (m := m) (R * V) c H - pconj V c H) ∧
      ∀ i j : Fin m, i.val = j.val + k →
        (pconj (R * V) c H - pconj V c H : Mat m A) i j =
          PowerSeries.coeff k R * (c i.val - c j.val) := by
  have hl := (disp_toep_mul_diag (m := m) hH c)
  have hRV : PowerSeries.constantCoeff (R * V) = 1 := by simp [hR, hV]
  have hZ : Disp (m := m) (k + 1) (ginv (diagMat c * toep H) * commMat c R *
      ginv (toep H * diagMat c) - commMat c R) :=
    disp_conj_sub_self (disp_ginv_sub_one hl.1) (disp_ginv_sub_one hl.2) hk
  have hZ' : Disp (m := m) k
      (ginv (diagMat c * toep H) * commMat c R * ginv (toep H * diagMat c)) := by
    have := (hZ.mono (Nat.le_succ k)).add hk
    simpa using this
  have hD : Disp (m := m) (k + 1) (pconj (R * V) c H - pconj V c H -
      ginv (diagMat c * toep H) * commMat c R * ginv (toep H * diagMat c)) := by
    rw [pconj_sub_pconj c hR hV, pmat_comm_pmat hH c R]
    exact disp_conj_sub_self (disp_toep_sub_one (constantCoeff_sinv (R * V)))
      (disp_toep_sub_one hV) hZ'
  have hD' : Disp (m := m) (k + 1) (pconj (R * V) c H - pconj V c H - commMat c R) := by
    have := hD.add hZ
    convert this using 1
    abel
  refine ⟨?_, fun i j hij => ?_⟩
  · have := (hD'.mono (Nat.le_succ k)).add hk
    simpa using this
  · have hk' : i.val - j.val = k := by omega
    rw [Disp.eq_on_diagonal hD' i j hij, commMat_apply]
    simp only [show j.val ≤ i.val by omega, ↓reduceIte, hk']

end Commutator

end Grid

end SkewRibbonFourier
