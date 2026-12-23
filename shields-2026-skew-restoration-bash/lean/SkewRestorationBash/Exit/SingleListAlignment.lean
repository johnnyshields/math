/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleBlockDet

/-!
# The sorted enumeration of the repeated-row lists

The rows of the board of `E_n` are the `n = n' + 1` shifted copies of the first-window rows, the
terminal rows, and the top row `n p + w`; the columns are `0`, the first-window columns, the shifted
copies of the later-period columns, and the terminal columns.  With strictly increasing
enumerations inside each period, the period-major order of the index type is the sorted order of
the sets, so the sorted enumeration of each list is read off the index equivalence and no
alignment hypothesis is needed.
-/

namespace SkewRestorationBash

namespace PeriodBand

/-- The period-major position of an index. -/
def periodKey (n' a t : ℕ) : (Fin (n' + 1) × Fin a) ⊕ Fin t → ℕ :=
  Sum.elim (fun x => a * (x.1 : ℕ) + (x.2 : ℕ)) (fun j => a * (n' + 1) + (j : ℕ))

theorem periodKey_lt (n' a t : ℕ) (i : (Fin (n' + 1) × Fin a) ⊕ Fin t) :
    periodKey n' a t i < a * (n' + 1) + t := by
  rcases i with ⟨k, j⟩ | j
  · simp only [periodKey, Sum.elim_inl]
    have h1 : (k : ℕ) + 1 ≤ n' + 1 := k.isLt
    have h2 : a * ((k : ℕ) + 1) ≤ a * (n' + 1) := Nat.mul_le_mul_left a h1
    have := j.isLt
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  · simp only [periodKey, Sum.elim_inr]
    have := j.isLt
    omega

theorem periodKey_injective (n' a t : ℕ) : Function.Injective (periodKey n' a t) := by
  rintro (⟨k, j⟩ | j) (⟨k', j'⟩ | j') h
  · simp only [periodKey, Sum.elim_inl] at h
    have hj := j.isLt
    have hj' := j'.isLt
    have ha : 0 < a := by omega
    have h1 : (a * (k : ℕ) + (j : ℕ)) / a = (a * (k' : ℕ) + (j' : ℕ)) / a := by rw [h]
    rw [Nat.mul_add_div ha, Nat.mul_add_div ha, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj'] at h1
    have hk : k = k' := Fin.ext (by simpa using h1)
    subst hk
    have : (j : ℕ) = j' := by omega
    rw [Fin.ext this]
  · exfalso
    simp only [periodKey, Sum.elim_inl, Sum.elim_inr] at h
    have hj := j.isLt
    have h1 : (k : ℕ) + 1 ≤ n' + 1 := k.isLt
    have h2 : a * ((k : ℕ) + 1) ≤ a * (n' + 1) := Nat.mul_le_mul_left a h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  · exfalso
    simp only [periodKey, Sum.elim_inl, Sum.elim_inr] at h
    have hj := j'.isLt
    have h1 : (k' : ℕ) + 1 ≤ n' + 1 := k'.isLt
    have h2 : a * ((k' : ℕ) + 1) ≤ a * (n' + 1) := Nat.mul_le_mul_left a h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  · simp only [periodKey, Sum.elim_inr] at h
    have : (j : ℕ) = j' := by omega
    rw [Fin.ext this]

/-- The index equivalence by period-major position. -/
noncomputable def periodEquiv (n' a t : ℕ) :
    (Fin (n' + 1) × Fin a) ⊕ Fin t ≃ Fin (a * (n' + 1) + t) :=
  Equiv.ofBijective (fun i => ⟨periodKey n' a t i, periodKey_lt n' a t i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i i' h => periodKey_injective n' a t (by simpa using congrArg Fin.val h),
        by simp [mul_comm]⟩)

theorem periodEquiv_val (n' a t : ℕ) (i) :
    ((periodEquiv n' a t i : Fin _) : ℕ) = periodKey n' a t i := rfl

/-- Index order from the key. -/
theorem lex_of_key_lt {a k k' j j' : ℕ} (hj : j < a) (hj' : j' < a)
    (h : a * k + j < a * k' + j') : k < k' ∨ (k = k' ∧ j < j') := by
  have ha : 0 < a := by omega
  have h1 : (a * k + j) / a ≤ (a * k' + j') / a := Nat.div_le_div_right h.le
  rw [Nat.mul_add_div ha, Nat.mul_add_div ha, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj'] at h1
  rcases Nat.lt_or_ge k k' with hk | hk
  · exact Or.inl hk
  · have hkk : k = k' := by omega
    subst hkk
    exact Or.inr ⟨rfl, by omega⟩

theorem periodKey_inl_lt (n' a t : ℕ) (k : Fin (n' + 1)) (j : Fin a) (j' : Fin t) :
    periodKey n' a t (Sum.inl (k, j)) < periodKey n' a t (Sum.inr j') := by
  simp only [periodKey, Sum.elim_inl, Sum.elim_inr]
  have h1 : (k : ℕ) + 1 ≤ n' + 1 := k.isLt
  have h2 : a * ((k : ℕ) + 1) ≤ a * (n' + 1) := Nat.mul_le_mul_left a h1
  have := j.isLt
  rw [Nat.mul_add, Nat.mul_one] at h2
  omega

theorem periodRows_strictMono_key {p n' a t : ℕ} (Rr : Fin a → ℤ) (Rt : Fin t → ℤ)
    (hRr : StrictMono Rr) (hRr0 : ∀ j, 0 ≤ Rr j) (hRrp : ∀ j, Rr j < p)
    (hRt : StrictMono Rt) (hRt0 : ∀ j, 0 ≤ Rt j) :
    ∀ i i', periodKey n' a t i < periodKey n' a t i' →
      periodRows p n' a t Rr Rt i < periodRows p n' a t Rr Rt i' := by
  intro i i' h
  rcases i with ⟨k, j⟩ | j <;> rcases i' with ⟨k', j'⟩ | j'
  · simp only [periodKey, Sum.elim_inl] at h
    simp only [periodRows, Sum.elim_inl]
    rcases lex_of_key_lt j.isLt j'.isLt h with hk | ⟨hk, hj⟩
    · have h1 : (((k : ℕ) + 1 : ℕ) : ℤ) ≤ ((k' : ℕ) : ℤ) := by exact_mod_cast hk
      have h2 : (((k : ℕ) + 1 : ℕ) : ℤ) * p ≤ ((k' : ℕ) : ℤ) * p :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      push_cast at h2
      have := hRrp j
      have := hRr0 j'
      nlinarith
    · have hk' : k = k' := Fin.ext hk
      subst hk'
      have : Rr j < Rr j' := hRr hj
      linarith
  · simp only [periodRows, Sum.elim_inl, Sum.elim_inr]
    have h1 : (((k : ℕ) + 1 : ℕ) : ℤ) ≤ ((n' + 1 : ℕ) : ℤ) := by exact_mod_cast k.isLt
    have h2 : (((k : ℕ) + 1 : ℕ) : ℤ) * p ≤ ((n' + 1 : ℕ) : ℤ) * p :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    push_cast at h2 ⊢
    have := hRrp j
    have := hRt0 j'
    nlinarith
  · exfalso
    have := periodKey_inl_lt n' a t k' j' j
    omega
  · simp only [periodKey, Sum.elim_inr] at h
    simp only [periodRows, Sum.elim_inr]
    have : Rt j < Rt j' := hRt (by exact Fin.lt_def.mpr (by omega))
    linarith

theorem periodCols_inl_lt {p n' a t : ℕ} (C₀ Cm : Fin a → ℤ) (Ct : Fin t → ℤ)
    (hC₀p : ∀ j, C₀ j < p) (hCm0 : ∀ j, 0 ≤ Cm j) (hCmp : ∀ j, Cm j < p)
    (k : Fin (n' + 1)) (j : Fin a) :
    periodCols p n' a t C₀ Cm Ct (Sum.inl (k, j)) < ((k : ℕ) + 1 : ℕ) * (p : ℤ) := by
  simp only [periodCols, Sum.elim_inl]
  by_cases hk : k = 0
  · subst hk
    simp only [ite_true, Fin.val_zero]
    have := hC₀p j
    push_cast
    linarith
  · simp only [hk, ite_false]
    have := hCmp j
    push_cast
    linarith

theorem periodCols_strictMono_key {p n' a t : ℕ} (C₀ Cm : Fin a → ℤ) (Ct : Fin t → ℤ)
    (hC₀ : StrictMono C₀) (hC₀p : ∀ j, C₀ j < p)
    (hCm : StrictMono Cm) (hCm0 : ∀ j, 0 ≤ Cm j) (hCmp : ∀ j, Cm j < p)
    (hCt : StrictMono Ct) (hCt0 : ∀ j, 0 ≤ Ct j) :
    ∀ i i', periodKey n' a t i < periodKey n' a t i' →
      periodCols p n' a t C₀ Cm Ct i < periodCols p n' a t C₀ Cm Ct i' := by
  intro i i' h
  rcases i with ⟨k, j⟩ | j <;> rcases i' with ⟨k', j'⟩ | j'
  · simp only [periodKey, Sum.elim_inl] at h
    rcases lex_of_key_lt j.isLt j'.isLt h with hk | ⟨hk, hj⟩
    · have hk0 : k' ≠ 0 := by
        intro h0
        subst h0
        simp at hk
      have hlt := periodCols_inl_lt (p := p) (n' := n') (t := t) C₀ Cm Ct hC₀p hCm0 hCmp k j
      have h1 : (((k : ℕ) + 1 : ℕ) : ℤ) ≤ ((k' : ℕ) : ℤ) := by exact_mod_cast hk
      have h2 : (((k : ℕ) + 1 : ℕ) : ℤ) * p ≤ ((k' : ℕ) : ℤ) * p :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      simp only [periodCols, Sum.elim_inl, hk0, ite_false] at hlt ⊢
      have := hCm0 j'
      nlinarith
    · have hk' : k = k' := Fin.ext hk
      subst hk'
      simp only [periodCols, Sum.elim_inl]
      by_cases h0 : k = 0
      · simp only [h0, ite_true]
        exact hC₀ hj
      · simp only [h0, ite_false]
        have : Cm j < Cm j' := hCm hj
        linarith
  · have hlt := periodCols_inl_lt (p := p) (n' := n') (t := t) C₀ Cm Ct hC₀p hCm0 hCmp k j
    have h1 : (((k : ℕ) + 1 : ℕ) : ℤ) ≤ ((n' + 1 : ℕ) : ℤ) := by exact_mod_cast k.isLt
    have h2 : (((k : ℕ) + 1 : ℕ) : ℤ) * p ≤ ((n' + 1 : ℕ) : ℤ) * p :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    rw [show periodCols p n' a t C₀ Cm Ct (Sum.inr j') = ((n' + 1 : ℕ) : ℤ) * p + Ct j' from rfl]
    have := hCt0 j'
    push_cast at hlt h2 ⊢
    linarith
  · exfalso
    have := periodKey_inl_lt n' a t k' j' j
    omega
  · simp only [periodKey, Sum.elim_inr] at h
    simp only [periodCols, Sum.elim_inr]
    have : Ct j < Ct j' := hCt (by exact Fin.lt_def.mpr (by omega))
    linarith

section Boards

variable {R : Type*} [CommRing R]

/-- The full row enumeration of the board of `E_n`: the period rows, then the top row `k`. -/
noncomputable def boardRows (p n' a t : ℕ) (k : ℤ) (Rr : Fin a → ℤ) (Rt : Fin t → ℤ) :
    Fin (a * (n' + 1) + t + 1) → ℤ :=
  Fin.snoc (fun i => periodRows p n' a t Rr Rt ((periodEquiv n' a t).symm i)) k

/-- The full column enumeration: the grid column `0`, then the period columns. -/
noncomputable def boardCols (p n' a t : ℕ) (C₀ Cm : Fin a → ℤ) (Ct : Fin t → ℤ) :
    Fin (a * (n' + 1) + t + 1) → ℤ :=
  Fin.cons 0 (fun i => periodCols p n' a t C₀ Cm Ct ((periodEquiv n' a t).symm i))

theorem periodEquiv_symm_key (n' a t : ℕ) (i : Fin (a * (n' + 1) + t)) :
    periodKey n' a t ((periodEquiv n' a t).symm i) = (i : ℕ) := by
  have h := congrArg Fin.val ((periodEquiv n' a t).apply_symm_apply i)
  rwa [periodEquiv_val] at h

theorem boardRows_strictMono {p n' a t : ℕ} (k : ℤ) (Rr : Fin a → ℤ) (Rt : Fin t → ℤ)
    (hmono : ∀ i i', periodKey n' a t i < periodKey n' a t i' →
      periodRows p n' a t Rr Rt i < periodRows p n' a t Rr Rt i')
    (htop : ∀ i, periodRows p n' a t Rr Rt i < k) :
    StrictMono (boardRows p n' a t k Rr Rt) := by
  intro i i' hii
  rcases Fin.eq_castSucc_or_eq_last i' with ⟨i0', rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last i with ⟨i0, rfl⟩ | rfl
    · simp only [boardRows, Fin.snoc_castSucc]
      apply hmono
      rw [periodEquiv_symm_key, periodEquiv_symm_key]
      exact Fin.lt_def.mp (by simpa using hii)
    · exfalso
      have h1 := Fin.lt_def.mp hii
      have h2 := i0'.isLt
      simp only [Fin.val_last, Fin.coe_castSucc] at h1
      omega
  · rcases Fin.eq_castSucc_or_eq_last i with ⟨i0, rfl⟩ | rfl
    · simp only [boardRows, Fin.snoc_castSucc, Fin.snoc_last]
      exact htop _
    · exact absurd hii (lt_irrefl _)

theorem boardCols_strictMono {p n' a t : ℕ} (C₀ Cm : Fin a → ℤ) (Ct : Fin t → ℤ)
    (hmono : ∀ i i', periodKey n' a t i < periodKey n' a t i' →
      periodCols p n' a t C₀ Cm Ct i < periodCols p n' a t C₀ Cm Ct i')
    (hpos : ∀ i, 0 < periodCols p n' a t C₀ Cm Ct i) :
    StrictMono (boardCols p n' a t C₀ Cm Ct) := by
  intro i i' hii
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i0, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨i0', rfl⟩
    · exact absurd hii (lt_irrefl _)
    · simp only [boardCols, Fin.cons_zero, Fin.cons_succ]
      exact hpos _
  · rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨i0', rfl⟩
    · exfalso
      have := Fin.lt_def.mp hii
      simp at this
    · simp only [boardCols, Fin.cons_succ]
      apply hmono
      rw [periodEquiv_symm_key, periodEquiv_symm_key]
      exact Fin.lt_def.mp (by simpa using hii)

theorem periodRows_lt_top {p n' a t : ℕ} (hp : 0 < p) (w : ℤ) (hw : 0 ≤ w)
    (Rr : Fin a → ℤ) (Rt : Fin t → ℤ) (hRrp : ∀ j, Rr j < p) (hRtw : ∀ j, Rt j < w) :
    ∀ i, periodRows p n' a t Rr Rt i < ((n' + 1 : ℕ) : ℤ) * p + w := by
  rintro (⟨k0, j⟩ | j)
  · simp only [periodRows, Sum.elim_inl]
    have h1 : (((k0 : ℕ) + 1 : ℕ) : ℤ) ≤ ((n' + 1 : ℕ) : ℤ) := by exact_mod_cast k0.isLt
    have h2 : (((k0 : ℕ) + 1 : ℕ) : ℤ) * p ≤ ((n' + 1 : ℕ) : ℤ) * p :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    push_cast at h2 ⊢
    have := hRrp j
    nlinarith
  · simp only [periodRows, Sum.elim_inr]
    have := hRtw j
    push_cast
    linarith

theorem periodCols_pos {p n' a t : ℕ} (hp : 0 < p) (C₀ Cm : Fin a → ℤ) (Ct : Fin t → ℤ)
    (hC₀pos : ∀ j, 0 < C₀ j) (hCm0 : ∀ j, 0 ≤ Cm j) (hCt0 : ∀ j, 0 ≤ Ct j) :
    ∀ i, 0 < periodCols p n' a t C₀ Cm Ct i := by
  rintro (⟨k0, j⟩ | j)
  · simp only [periodCols, Sum.elim_inl]
    by_cases h0 : k0 = 0
    · simp only [h0, ite_true]
      exact hC₀pos j
    · simp only [h0, ite_false]
      have : 1 ≤ (k0 : ℕ) := Nat.one_le_iff_ne_zero.mpr (fun h' => h0 (Fin.ext h'))
      have h1 : ((1 : ℕ) : ℤ) ≤ ((k0 : ℕ) : ℤ) := by exact_mod_cast this
      have h2 : ((1 : ℕ) : ℤ) * p ≤ ((k0 : ℕ) : ℤ) * p :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have := hCm0 j
      push_cast at h2
      have hp' : (0 : ℤ) < p := by exact_mod_cast hp
      nlinarith
  · simp only [periodCols, Sum.elim_inr]
    have := hCt0 j
    have hp' : (0 : ℤ) < p := by exact_mod_cast hp
    push_cast
    nlinarith

/-- The row set has `N + 1` elements. -/
theorem rowSet_card {p n' a t : ℕ} (k : ℤ) (Rr : Fin a → ℤ) (Rt : Fin t → ℤ)
    (hmono : ∀ i i', periodKey n' a t i < periodKey n' a t i' →
      periodRows p n' a t Rr Rt i < periodRows p n' a t Rr Rt i')
    (htop : ∀ i, periodRows p n' a t Rr Rt i < k) (X : Finset ℤ)
    (hXmem : ∀ x, x ∈ X ↔ (x = k ∨ ∃ i, periodRows p n' a t Rr Rt i = x)) :
    X.card = a * (n' + 1) + t + 1 := by
  have hr := boardRows_strictMono (p := p) (n' := n') k Rr Rt hmono htop
  have hXe : X = Finset.univ.image (boardRows p n' a t k Rr Rt) := by
    ext x
    rw [hXmem, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨Fin.last _, Finset.mem_univ _, by simp [boardRows]⟩
      · exact ⟨Fin.castSucc (periodEquiv n' a t i), Finset.mem_univ _, by simp [boardRows]⟩
    · rintro ⟨i, -, rfl⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i0, rfl⟩ | rfl
      · exact Or.inr ⟨(periodEquiv n' a t).symm i0, by simp [boardRows]⟩
      · exact Or.inl (by simp [boardRows])
  rw [hXe, Finset.card_image_of_injective _ hr.injective]
  simp

/-- The column set has `N + 1` elements. -/
theorem colSet_card {p n' a t : ℕ} (C₀ Cm : Fin a → ℤ) (Ct : Fin t → ℤ)
    (hmono : ∀ i i', periodKey n' a t i < periodKey n' a t i' →
      periodCols p n' a t C₀ Cm Ct i < periodCols p n' a t C₀ Cm Ct i')
    (hpos : ∀ i, 0 < periodCols p n' a t C₀ Cm Ct i) (Y : Finset ℤ)
    (hYmem : ∀ y, y ∈ Y ↔ (y = 0 ∨ ∃ i, periodCols p n' a t C₀ Cm Ct i = y)) :
    Y.card = a * (n' + 1) + t + 1 := by
  have hc := boardCols_strictMono (p := p) (n' := n') C₀ Cm Ct hmono hpos
  have hYe : Y = Finset.univ.image (boardCols p n' a t C₀ Cm Ct) := by
    ext y
    rw [hYmem, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, Finset.mem_univ _, by simp [boardCols]⟩
      · exact ⟨Fin.succ (periodEquiv n' a t i), Finset.mem_univ _, by simp [boardCols]⟩
    · rintro ⟨i, -, rfl⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i0, rfl⟩
      · exact Or.inl (by simp [boardCols])
      · exact Or.inr ⟨(periodEquiv n' a t).symm i0, by simp [boardCols]⟩
  rw [hYe, Finset.card_image_of_injective _ hc.injective]
  simp

/-- The coefficient of the top raw in the determinant of the board with the explicit enumerations
`boardRows` and `boardCols`. -/
theorem top_raw_coefficient_board (h : ℤ → R) (hneg : ∀ d < 0, h d = 0) {p n' a t : ℕ}
    (hp : 0 < p) (w : ℤ) (hw : 0 ≤ w)
    (Rr C₀ Cm : Fin a → ℤ) (Rt Ct : Fin t → ℤ)
    (hRr : StrictMono Rr) (hRr0 : ∀ j, 0 ≤ Rr j) (hRrp : ∀ j, Rr j < p)
    (hRt : StrictMono Rt) (hRt0 : ∀ j, 0 ≤ Rt j) (hRtw : ∀ j, Rt j < w)
    (hC₀ : StrictMono C₀) (hC₀pos : ∀ j, 0 < C₀ j) (hC₀p : ∀ j, C₀ j < p)
    (hCm : StrictMono Cm) (hCm0 : ∀ j, 0 ≤ Cm j) (hCmp : ∀ j, Cm j < p)
    (hCt : StrictMono Ct) (hCt0 : ∀ j, 0 ≤ Ct j) (hCtp : ∀ j, Ct j < p)
    (t' : R) :
    (rawMatrix (Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) t')
        (boardRows p n' a t (((n' + 1 : ℕ) : ℤ) * p + w) Rr Rt)
        (boardCols p n' a t C₀ Cm Ct)).det =
      (rawMatrix (Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) 0)
        (boardRows p n' a t (((n' + 1 : ℕ) : ℤ) * p + w) Rr Rt)
        (boardCols p n' a t C₀ Cm Ct)).det +
        t' * ((-1) ^ (a * (n' + 1) + t) *
          ((rawMatrix (Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) 0) Rr C₀).det *
          (rawMatrix (Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) 0) Rr Cm).det ^ n' *
          (rawMatrix (Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) 0) Rt Ct).det)) := by
  set k : ℤ := ((n' + 1 : ℕ) : ℤ) * p + w with hk
  have hk0 : 0 ≤ k := by positivity
  have hrowmono := periodRows_strictMono_key (p := p) (n' := n') Rr Rt hRr hRr0 hRrp hRt hRt0
  have hcolmono := periodCols_strictMono_key (p := p) (n' := n') C₀ Cm Ct hC₀ hC₀p hCm hCm0
    hCmp hCt hCt0
  have htop := periodRows_lt_top (p := p) (n' := n') hp w hw Rr Rt hRrp hRtw
  have hpos := periodCols_pos (p := p) (n' := n') hp C₀ Cm Ct hC₀pos hCm0 hCt0
  have hr := boardRows_strictMono (p := p) (n' := n') k Rr Rt hrowmono htop
  have hc := boardCols_strictMono (p := p) (n' := n') C₀ Cm Ct hcolmono hpos
  have hrk : boardRows p n' a t k Rr Rt (Fin.last _) = k := by simp [boardRows]
  have hc0 : boardCols p n' a t C₀ Cm Ct 0 = 0 := by simp [boardCols]
  exact top_raw_coefficient h k hk0 (boardRows p n' a t k Rr Rt) (boardCols p n' a t C₀ Cm Ct)
    (fun i => by
      have := hr.monotone (Fin.le_last i)
      rwa [hrk] at this)
    (fun j => by
      have := hc.monotone (Fin.zero_le j)
      rwa [hc0] at this)
    hrk hc0
    (fun i hi => hr.injective (hi.trans hrk.symm))
    (fun j hj => hc.injective (hj.trans hc0.symm))
    hneg Rr C₀ Cm Rt Ct (periodEquiv n' a t)
    (fun i => by simp [boardRows])
    (fun i => by simp [boardCols])
    (fun j => ⟨hRr0 j, hRrp j⟩) (fun j => ⟨hCm0 j, hCmp j⟩) (fun j => ⟨hCt0 j, hCtp j⟩) t'


/-- The sorted enumerations of the row and column sets of `E_n` need no alignment hypothesis: the
coefficient of the top raw in the board determinant is the signed product of the first-period,
middle-period and terminal block determinants.  The sets are the lists of the board: rows are the
shifted period rows together with the top row `k = (n' + 1) p + w`; columns are `0` together with
the period columns. -/
theorem top_raw_coefficient_of_lists (h : ℤ → R) (hneg : ∀ d < 0, h d = 0) {p n' a t : ℕ}
    (hp : 0 < p) (w : ℤ) (hw : 0 ≤ w)
    (Rr C₀ Cm : Fin a → ℤ) (Rt Ct : Fin t → ℤ)
    (hRr : StrictMono Rr) (hRr0 : ∀ j, 0 ≤ Rr j) (hRrp : ∀ j, Rr j < p)
    (hRt : StrictMono Rt) (hRt0 : ∀ j, 0 ≤ Rt j) (hRtw : ∀ j, Rt j < w)
    (hC₀ : StrictMono C₀) (hC₀pos : ∀ j, 0 < C₀ j) (hC₀p : ∀ j, C₀ j < p)
    (hCm : StrictMono Cm) (hCm0 : ∀ j, 0 ≤ Cm j) (hCmp : ∀ j, Cm j < p)
    (hCt : StrictMono Ct) (hCt0 : ∀ j, 0 ≤ Ct j) (hCtp : ∀ j, Ct j < p)
    (X Y : Finset ℤ)
    (hXmem : ∀ x, x ∈ X ↔ (x = ((n' + 1 : ℕ) : ℤ) * p + w ∨
      ∃ i, periodRows p n' a t Rr Rt i = x))
    (hYmem : ∀ y, y ∈ Y ↔ (y = 0 ∨ ∃ i, periodCols p n' a t C₀ Cm Ct i = y))
    (hX : X.card = a * (n' + 1) + t + 1) (hY : Y.card = a * (n' + 1) + t + 1) (t' : R) :
    (rawMatrix (Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) t')
        (X.orderEmbOfFin hX) (Y.orderEmbOfFin hY)).det =
      (rawMatrix (Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) 0)
        (X.orderEmbOfFin hX) (Y.orderEmbOfFin hY)).det +
        t' * ((-1) ^ (a * (n' + 1) + t) *
          ((rawMatrix (Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) 0) Rr C₀).det *
          (rawMatrix (Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) 0) Rr Cm).det ^ n' *
          (rawMatrix (Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) 0) Rt Ct).det)) := by
  set k : ℤ := ((n' + 1 : ℕ) : ℤ) * p + w with hk
  have hk0 : 0 ≤ k := by positivity
  have hrowmono := periodRows_strictMono_key (p := p) (n' := n') Rr Rt hRr hRr0 hRrp hRt hRt0
  have hcolmono := periodCols_strictMono_key (p := p) (n' := n') C₀ Cm Ct hC₀ hC₀p hCm hCm0
    hCmp hCt hCt0
  have htop := periodRows_lt_top (p := p) (n' := n') hp w hw Rr Rt hRrp hRtw
  have hpos := periodCols_pos (p := p) (n' := n') hp C₀ Cm Ct hC₀pos hCm0 hCt0
  have hr := boardRows_strictMono (p := p) (n' := n') k Rr Rt hrowmono htop
  have hc := boardCols_strictMono (p := p) (n' := n') C₀ Cm Ct hcolmono hpos
  have hrk : boardRows p n' a t k Rr Rt (Fin.last _) = k := by simp [boardRows]
  have hc0 : boardCols p n' a t C₀ Cm Ct 0 = 0 := by simp [boardCols]
  have hXe : boardRows p n' a t k Rr Rt = X.orderEmbOfFin hX := by
    apply Finset.orderEmbOfFin_unique hX _ hr
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i0, rfl⟩ | rfl
    · rw [hXmem]
      exact Or.inr ⟨(periodEquiv n' a t).symm i0, by simp [boardRows]⟩
    · rw [hXmem, hrk]
      exact Or.inl rfl
  have hYe : boardCols p n' a t C₀ Cm Ct = Y.orderEmbOfFin hY := by
    apply Finset.orderEmbOfFin_unique hY _ hc
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i0, rfl⟩
    · rw [hYmem, hc0]
      exact Or.inl rfl
    · rw [hYmem]
      exact Or.inr ⟨(periodEquiv n' a t).symm i0, by simp [boardCols]⟩
  rw [← hXe, ← hYe]
  exact top_raw_coefficient h k hk0 (boardRows p n' a t k Rr Rt) (boardCols p n' a t C₀ Cm Ct)
    (fun i => by
      have := hr.monotone (Fin.le_last i)
      rwa [hrk] at this)
    (fun j => by
      have := hc.monotone (Fin.zero_le j)
      rwa [hc0] at this)
    hrk hc0
    (fun i hi => hr.injective (hi.trans hrk.symm))
    (fun j hj => hc.injective (hj.trans hc0.symm))
    hneg Rr C₀ Cm Rt Ct (periodEquiv n' a t)
    (fun i => by simp [boardRows])
    (fun i => by simp [boardCols])
    (fun j => ⟨hRr0 j, hRrp j⟩) (fun j => ⟨hCm0 j, hCmp j⟩) (fun j => ⟨hCt0 j, hCtp j⟩) t'

end Boards

end PeriodBand

end SkewRestorationBash
