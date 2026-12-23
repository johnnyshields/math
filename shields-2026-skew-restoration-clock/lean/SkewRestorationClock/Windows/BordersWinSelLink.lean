/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersMates

/-!
# The selection of the full board of a mate on the window of a component

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): the full board of a mate has row set `Q_r ∪ {e_0, …, e_r}` and column set
`Q_c ∪ {a_0, …, a_r}`.  On the window `[a_{k+1}, e_k]` of the component `k` it contains the
opening column `a_{k+1}` and the closing row `e_k` and no other opening or closing
(`MateData.cols_window_iff`, `rows_window_iff`).

`MateData.selection_window`: a board `(C, I)` whose selection is that of the full board shifted by
`t` (`z ∈ C ↔ t + z ∈ Q_c ∪ {a_i}`, `z ∈ I ↔ t + z ∈ Q_r ∪ {e_i}`) has, on `[g, g + s]` with
`t + g = a_{k+1}`, the column set of `{a_{k+1}} ∪ Q_c` and the row set of `{e_k} ∪ Q_r`, shifted by
`t`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing Finset

namespace MateData

variable {f : Lambda} {s : ℕ} (D : MateData f s)

theorem a_lt_of_lt {i j : ℕ} (hij : i < j) (hj : j ≤ D.r) : D.a i < D.a j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
    · exact (ih h (by omega)).trans (D.data.a_mono j (by omega))
    · exact D.data.a_mono i (by omega)

theorem e_lt_of_lt {i j : ℕ} (hij : i < j) (hj : j ≤ D.r) : D.e i < D.e j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
    · exact (ih h (by omega)).trans (D.data.e_mono j (by omega))
    · exact D.data.e_mono i (by omega)

theorem a_le_of_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ D.r) : D.a i ≤ D.a j := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (D.a_lt_of_lt h hj).le

theorem e_le_of_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ D.r) : D.e i ≤ D.e j := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (D.e_lt_of_lt h hj).le

/-- On `[a_{k+1}, e_k]` the only opening is `a_{k+1}`. -/
theorem a_window {k i : ℕ} (hk : k < D.r) (hi : i ≤ D.r) (h1 : D.a (k + 1) ≤ D.a i)
    (h2 : D.a i ≤ D.e k) : i = k + 1 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := D.a_lt_of_lt (show i < k + 1 by omega) (by omega)
    omega
  · have h3 := D.a_le_of_le (show k + 2 ≤ i by omega) hi
    have h4 := D.data.next_gt k (by omega)
    omega

/-- On `[a_{k+1}, e_k]` the only closing is `e_k`. -/
theorem e_window {k i : ℕ} (hk : k < D.r) (hi : i ≤ D.r) (h1 : D.a (k + 1) ≤ D.e i)
    (h2 : D.e i ≤ D.e k) : i = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h3 := D.a_le_of_le (show i + 2 ≤ k + 1 by omega) (by omega)
    have h4 := D.data.next_gt i (by omega)
    omega
  · have := D.e_lt_of_lt (show k < i by omega) hi
    omega

/-- **The columns of the full board on the window `[a_{k+1}, e_k]`.** -/
theorem cols_window_iff {k : ℕ} (hk : k < D.r) {x : ℕ} (h1 : D.a (k + 1) ≤ x) (h2 : x ≤ D.e k) :
    x ∈ D.Qc ∪ (range (D.r + 1)).image D.a ↔ x ∈ insert (D.a (k + 1)) D.Qc := by
  simp only [mem_union, mem_image, mem_range, mem_insert]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact Or.inr h
    · exact Or.inl (by rw [D.a_window hk (by omega) h1 h2])
  · rintro (rfl | h)
    · exact Or.inr ⟨k + 1, by omega, rfl⟩
    · exact Or.inl h

/-- **The rows of the full board on the window `[a_{k+1}, e_k]`.** -/
theorem rows_window_iff {k : ℕ} (hk : k < D.r) {x : ℕ} (h1 : D.a (k + 1) ≤ x) (h2 : x ≤ D.e k) :
    x ∈ D.Qr ∪ (range (D.r + 1)).image D.e ↔ x ∈ insert (D.e k) D.Qr := by
  simp only [mem_union, mem_image, mem_range, mem_insert]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact Or.inr h
    · exact Or.inl (by rw [D.e_window hk (by omega) h1 h2])
  · rintro (rfl | h)
    · exact Or.inr ⟨k, by omega, rfl⟩
    · exact Or.inl h

/-- **The selection of the full board on the window of the component `k`.**  If `(C, I)` is the
selection of the full board shifted by `t`, with `t + g = a_{k+1}` and `y = g + s`, then on
`[g, y]` the columns are those of `{a_{k+1}} ∪ Q_c` and the rows those of `{e_k} ∪ Q_r`, shifted
by `t`. -/
theorem selection_window {k : ℕ} (hk : k < D.r) {n : ℕ} {C I : Finset (Fin n)} {g y : Fin n}
    (t : ℕ) (hg : t + (g : ℕ) = D.a (k + 1)) (hy : (y : ℕ) = g + s)
    (hC : ∀ z : Fin n, z ∈ C ↔ t + (z : ℕ) ∈ D.Qc ∪ (range (D.r + 1)).image D.a)
    (hI : ∀ z : Fin n, z ∈ I ↔ t + (z : ℕ) ∈ D.Qr ∪ (range (D.r + 1)).image D.e) :
    t + (g : ℕ) = D.a (k + 1) ∧
      (∀ z : Fin n, (g : ℕ) ≤ z → (z : ℕ) ≤ y →
        (z ∈ C ↔ t + (z : ℕ) ∈ insert (D.a (k + 1)) D.Qc)) ∧
      (∀ z : Fin n, (g : ℕ) ≤ z → (z : ℕ) ≤ y →
        (z ∈ I ↔ t + (z : ℕ) ∈ insert (D.e k) D.Qr)) := by
  have hea := D.e_eq k hk
  refine ⟨hg, fun z hz1 hz2 => ?_, fun z hz1 hz2 => ?_⟩
  · rw [hC]; exact D.cols_window_iff hk (by omega) (by omega)
  · rw [hI]; exact D.rows_window_iff hk (by omega) (by omega)

end MateData

end SkewRestorationClock.Windows
