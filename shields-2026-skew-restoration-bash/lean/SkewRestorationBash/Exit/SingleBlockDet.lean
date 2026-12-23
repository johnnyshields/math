/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleRawAffine

/-!
# The cofactor of the top overlap raw and the block structure of the corner

For a square board with strictly increasing row and column enumerations whose last row is the
unique top row `k` and whose first column is the unique column at `0`, the coefficient of `h_k`
in the determinant is `(-1)^N` times the determinant of the board with that row and that column
removed.  That corner is block lower triangular along periods, and its determinant is the product
of the determinants of its period blocks.
-/

namespace SkewRestorationBash

namespace PeriodBand

open Matrix

/-- The coefficient of the top raw is the signed corner determinant. -/
theorem det_rawMatrix_top_cofactor {R : Type*} [CommRing R] (h : ℤ → R) {N : ℕ}
    (r c : Fin (N + 1) → ℤ) (k : ℤ) (hr : ∀ i, r i ≤ k) (hc : ∀ j, 0 ≤ c j)
    (hrl : r (Fin.last N) = k) (hc0 : c 0 = 0)
    (hri : ∀ i, r i = k → i = Fin.last N) (hcj : ∀ j, c j = 0 → j = 0) (t : R) :
    (rawMatrix (Function.update h k t) r c).det =
      (rawMatrix (Function.update h k 0) r c).det +
        t * ((-1) ^ N * ((rawMatrix (Function.update h k 0) r c).submatrix
          Fin.castSucc Fin.succ).det) := by
  rw [det_rawMatrix_top_affine h r c k hr hc (Fin.last N) 0 hrl hc0 hri hcj t,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [Fin.succAbove_last, Fin.succAbove_zero]

/-- The determinant of a matrix of raws is the product of its diagonal blocks when entries
vanish above the block diagonal. -/
theorem det_rawMatrix_blocks {R : Type*} [CommRing R] (h : ℤ → R) {m α : Type*} [Fintype m]
    [DecidableEq m] [Fintype α] [LinearOrder α] (ρ γ : m → ℤ) (b : m → α)
    (hz : ∀ i j, b i < b j → h (ρ i - γ j) = 0) :
    (Matrix.of fun i j => h (ρ i - γ j)).det =
      ∏ a : α, ((Matrix.of fun i j => h (ρ i - γ j)).toSquareBlock b a).det := by
  have hbt : (Matrix.of fun i j => h (ρ i - γ j)).BlockTriangular
      (fun i => OrderDual.toDual (b i)) := fun i j hij => hz i j hij
  rw [hbt.det_fintype]
  exact Fintype.prod_equiv OrderDual.toDual.symm _ _ (fun a => rfl)

section Periods

variable {R : Type*} [CommRing R]

/-- The row enumeration of a repeated board: `n' + 1` periods of `a` rows, then a terminal block
of `t` rows. -/
def periodRows (p : ℕ) (n' a t : ℕ) (Rr : Fin a → ℤ) (Rt : Fin t → ℤ) :
    (Fin (n' + 1) × Fin a) ⊕ Fin t → ℤ :=
  Sum.elim (fun x => (x.1 : ℕ) * p + Rr x.2) (fun j => (n' + 1 : ℕ) * p + Rt j)

/-- The column enumeration: the first period has columns `C₀`, later periods `Cm`, and the
terminal block `Ct`. -/
def periodCols (p : ℕ) (n' a t : ℕ) (C₀ Cm : Fin a → ℤ) (Ct : Fin t → ℤ) :
    (Fin (n' + 1) × Fin a) ⊕ Fin t → ℤ :=
  Sum.elim (fun x => if x.1 = 0 then C₀ x.2 else (x.1 : ℕ) * p + Cm x.2)
    (fun j => (n' + 1 : ℕ) * p + Ct j)

/-- The period label of a row or column index. -/
def periodLabel (n' a t : ℕ) : (Fin (n' + 1) × Fin a) ⊕ Fin t → Fin (n' + 2) :=
  Sum.elim (fun x => x.1.castSucc) (fun _ => Fin.last _)

/-- Block lower triangularity along periods: the determinant is the product of the first-period
block, the later-period blocks, and the terminal block. -/
theorem periods_det (h : ℤ → R) (hneg : ∀ d < 0, h d = 0) {p n' a t : ℕ}
    (Rr C₀ Cm : Fin a → ℤ) (Rt Ct : Fin t → ℤ)
    (hR : ∀ j, 0 ≤ Rr j ∧ Rr j < p)
    (hCm : ∀ j, 0 ≤ Cm j ∧ Cm j < p)
    (hCt : ∀ j, 0 ≤ Ct j ∧ Ct j < p) :
    (Matrix.of fun i j => h (periodRows p n' a t Rr Rt i - periodCols p n' a t C₀ Cm Ct j)).det =
      (rawMatrix h Rr C₀).det * (rawMatrix h Rr Cm).det ^ n' * (rawMatrix h Rt Ct).det := by
  classical
  set M : Matrix ((Fin (n' + 1) × Fin a) ⊕ Fin t) ((Fin (n' + 1) × Fin a) ⊕ Fin t) R :=
    Matrix.of fun i j => h (periodRows p n' a t Rr Rt i - periodCols p n' a t C₀ Cm Ct j) with hM
  have hz : ∀ i j, periodLabel n' a t i < periodLabel n' a t j →
      h (periodRows p n' a t Rr Rt i - periodCols p n' a t C₀ Cm Ct j) = 0 := by
    intro i j hij
    apply hneg
    rcases i with ⟨k, x⟩ | x <;> rcases j with ⟨k', x'⟩ | x'
    · simp only [periodLabel, Sum.elim_inl, Fin.castSucc_lt_castSucc_iff] at hij
      have hk : (k : ℕ) < k' := hij
      have hk0 : k' ≠ 0 := by
        intro h0
        subst h0
        simp at hk
      have h1 := hR x
      have h2 := hCm x'
      simp only [periodRows, periodCols, Sum.elim_inl, hk0, ite_false]
      have : ((k : ℕ) + 1 : ℕ) ≤ (k' : ℕ) := hk
      have h3 : (((k : ℕ) + 1 : ℕ) : ℤ) * p ≤ ((k' : ℕ) : ℤ) * p := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast this)
        positivity
      push_cast at h3
      nlinarith
    · simp only [periodLabel, Sum.elim_inl, Sum.elim_inr] at hij
      have hk : (k : ℕ) < n' + 1 := k.isLt
      have h1 := hR x
      have h2 := hCt x'
      simp only [periodRows, periodCols, Sum.elim_inl, Sum.elim_inr]
      have h3 : (((k : ℕ) + 1 : ℕ) : ℤ) * p ≤ ((n' + 1 : ℕ) : ℤ) * p := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
        positivity
      push_cast at h3 ⊢
      nlinarith
    · exfalso
      simp only [periodLabel, Sum.elim_inl, Sum.elim_inr] at hij
      exact absurd hij (not_lt.mpr (Fin.le_last _))
    · exfalso
      simp only [periodLabel, Sum.elim_inr] at hij
      exact absurd hij (lt_irrefl _)
  rw [det_rawMatrix_blocks h _ _ (periodLabel n' a t) hz]
  have hgroup : ∀ k : Fin (n' + 1),
      (M.toSquareBlock (periodLabel n' a t) k.castSucc).det =
        (rawMatrix h Rr (if k = 0 then C₀ else Cm)).det := by
    intro k
    let f : Fin a → {i // periodLabel n' a t i = k.castSucc} :=
      fun j => ⟨Sum.inl (k, j), by simp [periodLabel]⟩
    have hb : Function.Bijective f := by
      constructor
      · intro j j' hjj
        have := congrArg Subtype.val hjj
        simpa [f] using this
      · rintro ⟨i, hi⟩
        rcases i with ⟨k', x⟩ | x
        · have : k' = k := by
            simpa [periodLabel] using hi
          subst this
          exact ⟨x, rfl⟩
        · exfalso
          simp only [periodLabel, Sum.elim_inr] at hi
          exact absurd hi.symm (Fin.castSucc_lt_last k).ne
    rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective f hb)]
    congr 1
    ext i j
    change h (periodRows p n' a t Rr Rt (Sum.inl (k, i)) -
      periodCols p n' a t C₀ Cm Ct (Sum.inl (k, j))) =
        h (Rr i - (if k = 0 then C₀ else Cm) j)
    by_cases hk : k = 0
    · subst hk
      simp [periodRows, periodCols]
    · simp only [periodRows, periodCols, Sum.elim_inl, hk, ite_false]
      congr 1
      ring
  have hterm :
      (M.toSquareBlock (periodLabel n' a t) (Fin.last (n' + 1))).det =
        (rawMatrix h Rt Ct).det := by
    let f : Fin t → {i // periodLabel n' a t i = Fin.last (n' + 1)} :=
      fun j => ⟨Sum.inr j, by simp [periodLabel]⟩
    have hb : Function.Bijective f := by
      constructor
      · intro j j' hjj
        have := congrArg Subtype.val hjj
        simpa [f] using this
      · rintro ⟨i, hi⟩
        rcases i with ⟨k', x⟩ | x
        · simp [periodLabel] at hi
        · exact ⟨x, rfl⟩
    rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective f hb)]
    congr 1
    ext i j
    change h (periodRows p n' a t Rr Rt (Sum.inr i) -
      periodCols p n' a t C₀ Cm Ct (Sum.inr j)) = h (Rt i - Ct j)
    simp only [periodRows, periodCols, Sum.elim_inr]
    congr 1
    ring
  change (∏ i : Fin (n' + 2), (M.toSquareBlock (periodLabel n' a t) i).det) = _
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  simp only [hgroup, hterm]
  simp [Fin.succ_ne_zero, Finset.prod_const]


/-- The corner of a full board, read through an index equivalence, is the period matrix. -/
theorem corner_det_eq {h : ℤ → R} {N p n' a t : ℕ} (r c : Fin (N + 1) → ℤ)
    (Rr C₀ Cm : Fin a → ℤ) (Rt Ct : Fin t → ℤ)
    (e : (Fin (n' + 1) × Fin a) ⊕ Fin t ≃ Fin N)
    (hrow : ∀ i, r (Fin.castSucc (e i)) = periodRows p n' a t Rr Rt i)
    (hcol : ∀ i, c (Fin.succ (e i)) = periodCols p n' a t C₀ Cm Ct i) :
    ((rawMatrix h r c).submatrix Fin.castSucc Fin.succ).det =
      (Matrix.of fun i j =>
        h (periodRows p n' a t Rr Rt i - periodCols p n' a t C₀ Cm Ct j)).det := by
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  simp [rawMatrix, hrow, hcol]

/-- The coefficient of the top raw in the determinant of a repeated board is the signed product
of the first-period, middle-period and terminal block determinants. -/
theorem top_raw_coefficient (h : ℤ → R) {N p n' a t : ℕ} (k : ℤ) (hk : 0 ≤ k)
    (r c : Fin (N + 1) → ℤ) (hr : ∀ i, r i ≤ k) (hc : ∀ j, 0 ≤ c j)
    (hrl : r (Fin.last N) = k) (hc0 : c 0 = 0)
    (hri : ∀ i, r i = k → i = Fin.last N) (hcj : ∀ j, c j = 0 → j = 0)
    (hneg : ∀ d < 0, h d = 0)
    (Rr C₀ Cm : Fin a → ℤ) (Rt Ct : Fin t → ℤ)
    (e : (Fin (n' + 1) × Fin a) ⊕ Fin t ≃ Fin N)
    (hrow : ∀ i, r (Fin.castSucc (e i)) = periodRows p n' a t Rr Rt i)
    (hcol : ∀ i, c (Fin.succ (e i)) = periodCols p n' a t C₀ Cm Ct i)
    (hR : ∀ j, 0 ≤ Rr j ∧ Rr j < p) (hCm : ∀ j, 0 ≤ Cm j ∧ Cm j < p)
    (hCt : ∀ j, 0 ≤ Ct j ∧ Ct j < p) (t' : R) :
    (rawMatrix (Function.update h k t') r c).det =
      (rawMatrix (Function.update h k 0) r c).det +
        t' * ((-1) ^ N * ((rawMatrix (Function.update h k 0) Rr C₀).det *
          (rawMatrix (Function.update h k 0) Rr Cm).det ^ n' *
          (rawMatrix (Function.update h k 0) Rt Ct).det)) := by
  have hneg0 : ∀ d < 0, Function.update h k 0 d = 0 := by
    intro d hd
    rw [Function.update_of_ne (by omega)]
    exact hneg d hd
  rw [det_rawMatrix_top_cofactor h r c k hr hc hrl hc0 hri hcj t',
    corner_det_eq r c Rr C₀ Cm Rt Ct e hrow hcol,
    periods_det (Function.update h k 0) hneg0 Rr C₀ Cm Rt Ct hR hCm hCt]

end Periods

end PeriodBand


end SkewRestorationBash
