/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleListAlignment
import SkewRestorationBash.Exit.SingleBoardWeight

/-!
# The coarse count of the repeated board

The coarse row sum of the board of `E_n` exceeds its coarse column sum by `n' + 1 = n`: the period
blocks contribute equally, the top row contributes `n`, and the column at `0` contributes nothing.
-/

namespace SkewRestorationBash

namespace PeriodBand

theorem toNat_shift_div {p : ℕ} (hp : 0 < p) (k : ℕ) {r : ℤ} (h0 : 0 ≤ r) (hrp : r < p) :
    (((k : ℤ) * p + r).toNat) / p = k := by
  have hr : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg h0).symm
  have hlt : r.toNat < p := by omega
  have : (((k : ℤ) * p + r).toNat) = k * p + r.toNat := by
    rw [hr]
    omega
  rw [this, Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt, Nat.add_zero]

theorem toNat_small_div {p : ℕ} (hp : 0 < p) {r : ℤ} (h0 : 0 ≤ r) (hrp : r < p) :
    (r.toNat) / p = 0 := by
  have := toNat_shift_div hp 0 h0 hrp
  simpa using this

/-- Coarse count: rows exceed columns by `n' + 1`. -/
theorem coarse_count {p n' a t : ℕ} (hp : 0 < p) (w : ℤ) (hw0 : 0 ≤ w) (hwp : w < p)
    (Rr C₀ Cm : Fin a → ℤ) (Rt Ct : Fin t → ℤ)
    (hRr : ∀ j, 0 ≤ Rr j ∧ Rr j < p) (hC₀ : ∀ j, 0 ≤ C₀ j ∧ C₀ j < p)
    (hCm : ∀ j, 0 ≤ Cm j ∧ Cm j < p) (hRt : ∀ j, 0 ≤ Rt j ∧ Rt j < p)
    (hCt : ∀ j, 0 ≤ Ct j ∧ Ct j < p) :
    ∑ i, (boardRows p n' a t (((n' + 1 : ℕ) : ℤ) * p + w) Rr Rt i).toNat / p =
      ∑ i, (boardCols p n' a t C₀ Cm Ct i).toNat / p + (n' + 1) := by
  have hrows : ∑ i, (boardRows p n' a t (((n' + 1 : ℕ) : ℤ) * p + w) Rr Rt i).toNat / p =
      (∑ x : Fin (n' + 1) × Fin a, (x.1 : ℕ)) + t * (n' + 1) + (n' + 1) := by
    rw [Fin.sum_univ_castSucc]
    simp only [boardRows, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Equiv.sum_comp (periodEquiv n' a t).symm
      (fun x => (periodRows p n' a t Rr Rt x).toNat / p), Fintype.sum_sum_type]
    have h1 : ∀ x : Fin (n' + 1) × Fin a,
        (periodRows p n' a t Rr Rt (Sum.inl x)).toNat / p = (x.1 : ℕ) := fun x =>
      toNat_shift_div hp _ (hRr x.2).1 (hRr x.2).2
    have h2 : ∀ j : Fin t,
        (periodRows p n' a t Rr Rt (Sum.inr j)).toNat / p = n' + 1 := fun j => by
      have := toNat_shift_div hp (n' + 1) (hRt j).1 (hRt j).2
      simpa [periodRows] using this
    have h3 : ((((n' + 1 : ℕ) : ℤ) * p + w).toNat) / p = n' + 1 :=
      toNat_shift_div hp (n' + 1) hw0 hwp
    simp only [h1, h2, h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcols : ∑ i, (boardCols p n' a t C₀ Cm Ct i).toNat / p =
      (∑ x : Fin (n' + 1) × Fin a, (x.1 : ℕ)) + t * (n' + 1) := by
    rw [Fin.sum_univ_succ]
    simp only [boardCols, Fin.cons_zero, Fin.cons_succ]
    rw [Equiv.sum_comp (periodEquiv n' a t).symm
      (fun x => (periodCols p n' a t C₀ Cm Ct x).toNat / p), Fintype.sum_sum_type]
    have h1 : ∀ x : Fin (n' + 1) × Fin a,
        (periodCols p n' a t C₀ Cm Ct (Sum.inl x)).toNat / p = (x.1 : ℕ) := by
      intro x
      by_cases h0 : x.1 = 0
      · simp only [periodCols, Sum.elim_inl, h0, ite_true]
        have := toNat_small_div hp (hC₀ x.2).1 (hC₀ x.2).2
        simp [this]
      · simp only [periodCols, Sum.elim_inl, h0, ite_false]
        exact toNat_shift_div hp _ (hCm x.2).1 (hCm x.2).2
    have h2 : ∀ j : Fin t,
        (periodCols p n' a t C₀ Cm Ct (Sum.inr j)).toNat / p = n' + 1 := fun j => by
      have := toNat_shift_div hp (n' + 1) (hCt j).1 (hCt j).2
      simpa [periodCols] using this
    simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp
  rw [hrows, hcols]

/-- The determinant of the repeated-row board has grid weight at most `n' + 1 = n`, with no
counting hypothesis: only the entry weights of the raws and the shapes of the lists are used. -/
theorem repeated_board_weight_le {σ K : Type*} [CommRing K] {w' : σ → ℕ} {p n' a t wN : ℕ}
    (hp : 0 < p) (hwp : wN < p)
    (Rr C₀ Cm : Fin a → ℤ) (Rt Ct : Fin t → ℤ)
    (hRr : ∀ j, 0 ≤ Rr j ∧ Rr j < p) (hC₀ : ∀ j, 0 < C₀ j ∧ C₀ j < p)
    (hCm : ∀ j, 0 ≤ Cm j ∧ Cm j < p) (hRt : ∀ j, 0 ≤ Rt j ∧ Rt j < p)
    (hCt : ∀ j, 0 ≤ Ct j ∧ Ct j < p)
    (E : ℤ → MvPolynomial σ K) (hneg : ∀ d < 0, E d = 0)
    (hE : ∀ x y : ℕ, y ≤ x → WDeg.LE w' (entryWeight p wN x y) (E ((x : ℤ) - y))) :
    WDeg.LE w' (n' + 1)
      (Matrix.of fun i j => E (boardRows p n' a t (((n' + 1 : ℕ) : ℤ) * p + wN) Rr Rt i -
        boardCols p n' a t C₀ Cm Ct j)).det := by
  have hrow0 : ∀ i, 0 ≤ boardRows p n' a t (((n' + 1 : ℕ) : ℤ) * p + wN) Rr Rt i := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i0, rfl⟩ | rfl
    · simp only [boardRows, Fin.snoc_castSucc]
      rcases (periodEquiv n' a t).symm i0 with ⟨k0, j⟩ | j
      · simp only [periodRows, Sum.elim_inl]
        have := (hRr j).1
        positivity
      · simp only [periodRows, Sum.elim_inr]
        have := (hRt j).1
        positivity
    · simp only [boardRows, Fin.snoc_last]
      positivity
  have hcol0 : ∀ j, 0 ≤ boardCols p n' a t C₀ Cm Ct j := by
    intro j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j0, rfl⟩
    · simp [boardCols]
    · simp only [boardCols, Fin.cons_succ]
      rcases (periodEquiv n' a t).symm j0 with ⟨k0, j⟩ | j
      · simp only [periodCols, Sum.elim_inl]
        split_ifs
        · exact (hC₀ j).1.le
        · have := (hCm j).1
          positivity
      · simp only [periodCols, Sum.elim_inr]
        have := (hCt j).1
        positivity
  have hcount := coarse_count (p := p) (n' := n') hp (wN : ℤ) (by positivity)
    (by exact_mod_cast hwp) Rr C₀ Cm Rt Ct hRr (fun j => ⟨(hC₀ j).1.le, (hC₀ j).2⟩) hCm hRt hCt
  have := board_det_weight_le (w' := w') (p := p) (w := wN) (n := n' + 1) hp hwp
    (fun i => (boardRows p n' a t (((n' + 1 : ℕ) : ℤ) * p + wN) Rr Rt i).toNat)
    (fun j => (boardCols p n' a t C₀ Cm Ct j).toNat) E hneg hE hcount
  convert this using 3
  ext i j
  simp only [Matrix.of_apply, Int.toNat_of_nonneg (hrow0 i), Int.toNat_of_nonneg (hcol0 j)]

end PeriodBand

end SkewRestorationBash
