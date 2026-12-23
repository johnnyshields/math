/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryHeadMat.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.VaryGap

/-!
# Head flags: a later head is below the initial head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two actual caps» (`lem:smaller`): "In a
head each `Y`-bit is at most its initial counterpart.  For a positive local row the comparison with
preceding positive rows on columns in the head is the same as at the initial head, with no later
columns for these rows.  Extra preceding rows can only remove a rank increment ... Turning the board
gives both inequalities for `1 - X`."

`RowN`, `ColN` are `RowInPrev`, `ColInNext` with index and coefficients in `ℕ`
(`rowInPrev_iff_rowN`, `colInNext_iff_colN`).  For matrices `X`, `Z` whose positive rows `b + x`,
`1 ≤ x ≤ a`, of `X` in the head starting at `b` repeat the rows `x` of `Z` and vanish beyond the
head, and `Z` has row `0` zero:

* `rowN_head_up`: `RowN Z ρ → RowN X (b + ρ)` (`1 ≤ ρ ≤ a`);
* `colN_head_up`: `ColN X (b + ρ) → ColN Z ρ`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix Finset

variable {n : ℕ} {K : Type*} [Field K]

/-- `RowInPrev` with indices and coefficients in `ℕ`. -/
def RowN (X : Matrix (Fin n) (Fin n) K) (i : ℕ) : Prop :=
  ∃ c : ℕ → K, ∀ y, i ≤ y → y < n → ∑ x ∈ range i, c x * ent X x y = ent X i y

/-- `ColInNext` with indices and coefficients in `ℕ`. -/
def ColN (X : Matrix (Fin n) (Fin n) K) (i : ℕ) : Prop :=
  ∃ c : ℕ → K, ∀ x, x ≤ i → ∑ y ∈ Ico (i + 1) n, ent X x y * c y = ent X x i

theorem rowInPrev_iff_rowN (X : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    RowInPrev X i ↔ RowN X i := by
  constructor
  · rintro ⟨c, hc0, hc⟩
    obtain ⟨c', hc'⟩ : ∃ c' : ℕ → K, ∀ x : Fin n, c' x = c x :=
      ⟨fun x => if h : x < n then c ⟨x, h⟩ else 0, fun x => by simp [x.2]⟩
    refine ⟨c', fun y hy hyn => ?_⟩
    have h1 := hc ⟨y, hyn⟩ (Fin.le_def.mpr hy)
    have h2 : ∑ x : Fin n, c x * X x ⟨y, hyn⟩ = ∑ x ∈ range n, c' x * ent X x y := by
      rw [← sum_fin_eq c' X ⟨y, hyn⟩]
      exact Finset.sum_congr rfl fun x _ => by rw [hc']
    have h3 : ∑ x ∈ range i, c' x * ent X x y = ∑ x ∈ range n, c' x * ent X x y := by
      apply Finset.sum_subset
      · intro x hx; simp only [mem_range] at hx ⊢; have := i.2; omega
      · intro x hx hxi
        simp only [mem_range, not_lt] at hx hxi
        have := hc' ⟨x, hx⟩
        simp only at this
        rw [this, hc0 ⟨x, hx⟩ (Fin.le_def.mpr hxi), zero_mul]
    rw [h3, ← h2]
    exact h1.trans (ent_fin X i ⟨y, hyn⟩).symm
  · rintro ⟨c, hc⟩
    refine ⟨fun x => if (x : ℕ) < i then c x else 0, fun x hx => ?_, fun y hy => ?_⟩
    · simp only
      rw [if_neg (not_lt.mpr (Fin.le_def.mp hx))]
    · have hy' : (i : ℕ) ≤ y := Fin.le_def.mp hy
      have h1 := hc y hy' y.2
      have h2 : ∑ x : Fin n, (fun x : Fin n => if (x : ℕ) < i then c x else 0) x * X x y =
          ∑ x ∈ range i, c x * ent X x y := by
        rw [sum_fin_eq (fun x => if x < (i : ℕ) then c x else 0) X y]
        rw [← Finset.sum_subset (s₁ := range i) (s₂ := range n)]
        · refine Finset.sum_congr rfl fun x hx => ?_
          simp only [mem_range] at hx
          simp [hx]
        · intro x hx; simp only [mem_range] at hx ⊢; have := i.2; omega
        · intro x _ hxi
          simp only [mem_range, not_lt] at hxi
          simp [not_lt.mpr hxi]
      rw [h2, h1, ent_fin]

theorem colInNext_iff_colN (X : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    ColInNext X i ↔ ColN X i := by
  constructor
  · rintro ⟨c, hc0, hc⟩
    obtain ⟨c', hc'⟩ : ∃ c' : ℕ → K, ∀ x : Fin n, c' x = c x :=
      ⟨fun x => if h : x < n then c ⟨x, h⟩ else 0, fun x => by simp [x.2]⟩
    refine ⟨c', fun x hx => ?_⟩
    have hxn : x < n := by have := i.2; omega
    have h1 := hc ⟨x, hxn⟩ (Fin.le_def.mpr hx)
    have h2 : ∑ y : Fin n, X ⟨x, hxn⟩ y * c y = ∑ y ∈ range n, ent X x y * c' y := by
      rw [← sum_fin_eq' c' X ⟨x, hxn⟩]
      exact Finset.sum_congr rfl fun y _ => by rw [hc']
    have h3 : ∑ y ∈ Ico ((i : ℕ) + 1) n, ent X x y * c' y = ∑ y ∈ range n, ent X x y * c' y := by
      apply Finset.sum_subset
      · intro y hy; simp only [mem_Ico, mem_range] at hy ⊢; omega
      · intro y hy hyi
        simp only [mem_Ico, mem_range, not_and, not_lt] at hy hyi
        have h4 := hc' ⟨y, hy⟩
        simp only at h4
        rw [h4, hc0 ⟨y, hy⟩ (Fin.le_def.mpr (by change y ≤ (i : ℕ); omega)), mul_zero]
    rw [h3, ← h2]
    exact h1.trans (ent_fin X ⟨x, hxn⟩ i).symm
  · rintro ⟨c, hc⟩
    refine ⟨fun y => if (i : ℕ) < y then c y else 0, fun y hy => ?_, fun x hx => ?_⟩
    · simp only
      rw [if_neg (not_lt.mpr (Fin.le_def.mp hy))]
    · have hx' : (x : ℕ) ≤ i := Fin.le_def.mp hx
      have h1 := hc x hx'
      have h2 : ∑ y : Fin n, X x y * (fun y : Fin n => if (i : ℕ) < y then c y else 0) y =
          ∑ y ∈ Ico ((i : ℕ) + 1) n, ent X x y * c y := by
        rw [sum_fin_eq' (fun y => if (i : ℕ) < y then c y else 0) X x]
        rw [← Finset.sum_subset (s₁ := Ico ((i : ℕ) + 1) n) (s₂ := range n)]
        · refine Finset.sum_congr rfl fun y hy => ?_
          simp only [mem_Ico] at hy
          have : (i : ℕ) < y := by omega
          simp [this]
        · intro y hy; simp only [mem_Ico, mem_range] at hy ⊢; omega
        · intro y hy hyi
          simp only [mem_Ico, mem_range, not_and, not_lt] at hy hyi
          have : ¬ (i : ℕ) < y := by
            intro h; have := hyi (by omega); omega
          simp [this]
      rw [h2, h1, ent_fin]

/-- **Row flags go down to the initial head.** -/
theorem rowN_head_up {X Z : Matrix (Fin n) (Fin n) K} {b ρ a : ℕ} (hρ1 : 1 ≤ ρ) (hρa : ρ ≤ a)
    (hZ0 : ∀ y, ent Z 0 y = 0)
    (hloc : ∀ x y, 1 ≤ x → x ≤ y → y ≤ a → ent X (b + x) (b + y) = ent Z x y)
    (hzero : ∀ x y, 1 ≤ x → x ≤ a → b + a < y → ent X (b + x) y = 0) (hbn : b + a < n) :
    RowN Z ρ → RowN X (b + ρ) := by
  rintro ⟨c, hc⟩
  refine ⟨fun x => if b + 1 ≤ x then c (x - b) else 0, fun y hy hyn => ?_⟩
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun x => (if b + 1 ≤ x then c (x - b) else 0) * ent X x y) (show b + 1 ≤ b + ρ by omega)
  have h0 : ∑ x ∈ range (b + 1), (if b + 1 ≤ x then c (x - b) else 0) * ent X x y = 0 :=
    Finset.sum_eq_zero fun x hx => by
      simp only [mem_range] at hx
      simp [not_le.mpr hx]
  have h1 : ∑ x ∈ Ico (b + 1) (b + ρ), (if b + 1 ≤ x then c (x - b) else 0) * ent X x y =
      ∑ x ∈ Ico 1 ρ, c x * ent X (b + x) y := by
    have := Finset.sum_Ico_add' (fun x => (if b + 1 ≤ x then c (x - b) else 0) * ent X x y) 1 ρ b
    rw [show 1 + b = b + 1 by omega, show ρ + b = b + ρ by omega] at this
    rw [← this]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [mem_Ico] at hx
    simp [show b + 1 ≤ x + b by omega, Nat.add_comm b x]
  rw [← hsplit, h0, zero_add, h1]
  by_cases hyb : y ≤ b + a
  · obtain ⟨y', rfl⟩ : ∃ y', y = b + y' := ⟨y - b, by omega⟩
    have hy' : ρ ≤ y' := by omega
    have h2 := hc y' hy' (by omega)
    have h3 : ∑ x ∈ range ρ, c x * ent Z x y' = ∑ x ∈ Ico 1 ρ, c x * ent Z x y' := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), hZ0, mul_zero, zero_add]
    rw [hloc ρ y' hρ1 hy' (by omega), ← h2, h3]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [mem_Ico] at hx
    rw [hloc x y' hx.1 (by omega) (by omega)]
  · rw [hzero ρ y hρ1 hρa (by omega), Finset.sum_eq_zero]
    intro x hx
    simp only [mem_Ico] at hx
    rw [hzero x y hx.1 (by omega) (by omega), mul_zero]

/-- **Column flags go down to the initial head.** -/
theorem colN_head_up {X Z : Matrix (Fin n) (Fin n) K} {b ρ a : ℕ} (hρ1 : 1 ≤ ρ) (hρa : ρ ≤ a)
    (hZ0 : ∀ y, ent Z 0 y = 0)
    (hloc : ∀ x y, 1 ≤ x → x ≤ y → y ≤ a → ent X (b + x) (b + y) = ent Z x y)
    (hzero : ∀ x y, 1 ≤ x → x ≤ a → b + a < y → ent X (b + x) y = 0) (hbn : b + a < n) :
    ColN X (b + ρ) → ColN Z ρ := by
  rintro ⟨c, hc⟩
  refine ⟨fun y => if y ≤ a then c (b + y) else 0, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    rw [hZ0, Finset.sum_eq_zero]
    intro y _
    rw [hZ0, zero_mul]
  · have hx1 : 1 ≤ x := by omega
    have h1 := hc (b + x) (by omega)
    rw [hloc x ρ hx1 hx hρa] at h1
    -- reduce the sum over `Ico (b + ρ + 1) n` to the head columns
    have h2 : ∑ y ∈ Ico (b + ρ + 1) n, ent X (b + x) y * c y =
        ∑ y ∈ Ico (b + ρ + 1) (b + a + 1), ent X (b + x) y * c y := by
      symm
      apply Finset.sum_subset
      · intro y hy; simp only [mem_Ico] at hy ⊢; omega
      · intro y hy hyn
        simp only [mem_Ico, not_and, not_lt] at hy hyn
        rw [hzero x y hx1 (by omega) (by omega), zero_mul]
    have h3 : ∑ y ∈ Ico (ρ + 1) n, ent Z x y * (if y ≤ a then c (b + y) else 0) =
        ∑ y ∈ Ico (ρ + 1) (a + 1), ent Z x y * c (b + y) := by
      have e1 : ∑ y ∈ Ico (ρ + 1) (a + 1), ent Z x y * (if y ≤ a then c (b + y) else 0) =
          ∑ y ∈ Ico (ρ + 1) n, ent Z x y * (if y ≤ a then c (b + y) else 0) := by
        apply Finset.sum_subset
        · intro y hy; simp only [mem_Ico] at hy ⊢; omega
        · intro y hy hyn
          simp only [mem_Ico, not_and, not_lt] at hy hyn
          have : ¬ y ≤ a := by intro h; have := hyn (by omega); omega
          simp [this]
      rw [← e1]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [mem_Ico] at hy
      simp [show y ≤ a by omega]
    have h4 : ∑ y ∈ Ico (ρ + 1) (a + 1), ent Z x y * c (b + y) =
        ∑ y ∈ Ico (b + ρ + 1) (b + a + 1), ent X (b + x) y * c y := by
      have := Finset.sum_Ico_add' (fun y => ent X (b + x) y * c y) (ρ + 1) (a + 1) b
      rw [show ρ + 1 + b = b + ρ + 1 by omega, show a + 1 + b = b + a + 1 by omega] at this
      rw [← this]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [mem_Ico] at hy
      rw [Nat.add_comm y b, hloc x y hx1 (by omega) (by omega)]
    rw [h3, h4, ← h2]
    exact h1

end SkewRestorationClock.Domino
