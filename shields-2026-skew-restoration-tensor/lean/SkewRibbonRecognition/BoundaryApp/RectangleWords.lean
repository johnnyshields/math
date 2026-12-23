-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/RectangleWords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/RectangleWords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/RectangleWords.lean (dependency closure of the cell admission)
import Mathlib

/-!
# Closed words with one unit error under the shift

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A finite closed-word rectangle
construction" (`app:boundary`, `ge:rectangle`), the word-level computation.

For words `X, Y : ℕ → ℤ` on `0, …, N` with `N = m g + a` such that `X (x + g) - X x = 1_{x = s}` and
`Y (x + g) - Y x = -1_{x = t}` for `x + g ≤ N`, the words are determined along each residue chain
(`X_formula`, `Y_formula`), and the height `H k = ∑_{i ≤ k} (Y i - X i)` is given by the block
formula (`height_formula`).  The consequences of positivity are drawn in
`SkewRibbonRecognition.BoundaryApp.Rectangle`.

Sorry-free.
-/

namespace SkewRibbonRecognition

namespace RectangleWords

variable {X Y : ℕ → ℤ} {g m a s t N : ℕ}

/-- The height `H k = ∑_{i ≤ k} (Y i - X i)`. -/
def H (X Y : ℕ → ℤ) (k : ℕ) : ℤ := ∑ i ∈ Finset.range (k + 1), (Y i - X i)

/-- The number of blocks `j < k` after the block `ks`. -/
def after (ks k : ℕ) : ℤ := ((k - ks - 1 : ℕ) : ℤ)

/-- `A k = k - max(0, k - ks - 1) - max(0, k - kt - 1)`. -/
def A (ks kt k : ℕ) : ℤ := k - after ks k - after kt k

theorem X_formula (hg : 0 < g) (hX : ∀ x, x + g ≤ N → X (x + g) = X x + if x = s then 1 else 0)
    {k z : ℕ} (hz : z < g) (hkz : k * g + z ≤ N) :
    X (k * g + z) = X z + if z = s % g ∧ s / g < k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : k * g + z + g ≤ N := by nlinarith
    have h2 := hX (k * g + z) h1
    rw [show (k + 1) * g + z = k * g + z + g by ring, h2, ih (by omega)]
    have key : (k * g + z = s) ↔ (z = s % g ∧ s / g = k) := by
      constructor
      · intro h; subst h
        constructor
        · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
        · rw [Nat.mul_comm, Nat.mul_add_div hg, Nat.div_eq_of_lt hz]; simp
      · rintro ⟨h1, h2⟩
        have := Nat.div_add_mod s g
        rw [← h1, h2] at this
        rw [Nat.mul_comm]; exact this
    have e1 : (z = s % g ∧ s / g < k + 1) ↔ ((z = s % g ∧ s / g < k) ∨ (k * g + z = s)) := by
      rw [key]; constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h1, h⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by omega⟩
        · exact ⟨h1, by omega⟩
    have e2 : ¬ ((z = s % g ∧ s / g < k) ∧ (k * g + z = s)) := by
      rintro ⟨⟨_, h1⟩, h2⟩
      have := (key.1 h2).2
      omega
    have e3 : (if z = s % g ∧ s / g < k + 1 then (1 : ℤ) else 0) =
        (if z = s % g ∧ s / g < k then 1 else 0) + (if k * g + z = s then 1 else 0) := by
      by_cases p : z = s % g ∧ s / g < k
      · have q : ¬ k * g + z = s := fun q => e2 ⟨p, q⟩
        rw [ite_eq_left (e1.2 (Or.inl p)), ite_eq_left p, ite_eq_right q]; norm_num
      · by_cases q : k * g + z = s
        · rw [ite_eq_left (e1.2 (Or.inr q)), ite_eq_right p, ite_eq_left q]; norm_num
        · have : ¬ (z = s % g ∧ s / g < k + 1) := fun h => by
            rcases e1.1 h with h | h
            · exact p h
            · exact q h
          rw [ite_eq_right this, ite_eq_right p, ite_eq_right q]; norm_num
    rw [e3]; ring

theorem Y_formula (hg : 0 < g) (hY : ∀ x, x + g ≤ N → Y (x + g) = Y x - if x = t then 1 else 0)
    {k z : ℕ} (hz : z < g) (hkz : k * g + z ≤ N) :
    Y (k * g + z) = Y z - if z = t % g ∧ t / g < k then 1 else 0 := by
  have := X_formula (X := fun x => - Y x) (s := t) hg (fun x hx => by
    have := hY x hx; change -Y (x + g) = -Y x + _; rw [this]; ring) hz hkz
  linarith

theorem sum_indicator (σ m : ℕ) (c : Prop) [Decidable c] :
    ∑ z ∈ Finset.range m, (if z = σ ∧ c then (1 : ℤ) else 0) = if σ < m ∧ c then 1 else 0 := by
  by_cases hc : c
  · simp [hc, Finset.sum_ite_eq', Finset.mem_range]
  · simp [hc]

/-- The sum of `Y - X` over the first `m ≤ g` positions of block `k`. -/
theorem block_sum (hg : 0 < g) (hX : ∀ x, x + g ≤ N → X (x + g) = X x + if x = s then 1 else 0)
    (hY : ∀ x, x + g ≤ N → Y (x + g) = Y x - if x = t then 1 else 0) {k m : ℕ} (hm : m ≤ g)
    (hkm : k * g + m ≤ N + 1) :
    ∑ z ∈ Finset.range m, (Y (k * g + z) - X (k * g + z)) =
      ∑ z ∈ Finset.range m, (Y z - X z)
        - (if t % g < m ∧ t / g < k then 1 else 0) - (if s % g < m ∧ s / g < k then 1 else 0) := by
  have h1 : ∀ z ∈ Finset.range m, Y (k * g + z) - X (k * g + z) = (Y z - X z)
      - (if z = t % g ∧ t / g < k then 1 else 0) - (if z = s % g ∧ s / g < k then 1 else 0) := by
    intro z hz
    rw [Finset.mem_range] at hz
    rw [X_formula hg hX (by omega) (by omega), Y_formula hg hY (by omega) (by omega)]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_indicator, sum_indicator]

/-- The number of blocks `j < k` after block `c`. -/
def cnt (c k : ℕ) : ℤ := ∑ j ∈ Finset.range k, if c < j then 1 else 0

/-- The sum of `Y - X` over `k` complete blocks. -/
theorem blocks_sum (hg : 0 < g) (hX : ∀ x, x + g ≤ N → X (x + g) = X x + if x = s then 1 else 0)
    (hY : ∀ x, x + g ≤ N → Y (x + g) = Y x - if x = t then 1 else 0)
    (h1 : ∑ z ∈ Finset.range g, (Y z - X z) = 1) {k : ℕ} (hk : k * g ≤ N + 1) :
    ∑ i ∈ Finset.range (k * g), (Y i - X i) = k - cnt (t / g) k - cnt (s / g) k := by
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    have e : (k + 1) * g = k * g + g := by ring
    have hk' : k * g ≤ N + 1 := by nlinarith
    rw [e, Finset.sum_range_add, ih hk', block_sum hg hX hY le_rfl (by omega), h1]
    have ht : t % g < g := Nat.mod_lt _ hg
    have hs' : s % g < g := Nat.mod_lt _ hg
    simp only [cnt, Finset.sum_range_succ, ht, hs', true_and]
    push_cast
    ring

/-- **Block height formula.**  For `z < g` and `k * g + z ≤ N`. -/
theorem height_formula (hg : 0 < g) (hX : ∀ x, x + g ≤ N → X (x + g) = X x + if x = s then 1 else 0)
    (hY : ∀ x, x + g ≤ N → Y (x + g) = Y x - if x = t then 1 else 0)
    (h1 : ∑ z ∈ Finset.range g, (Y z - X z) = 1) {k z : ℕ} (hz : z < g) (hkz : k * g + z ≤ N) :
    H X Y (k * g + z) = k - cnt (t / g) k - cnt (s / g) k + H X Y z
      - (if t % g ≤ z ∧ t / g < k then 1 else 0) - (if s % g ≤ z ∧ s / g < k then 1 else 0) := by
  unfold H
  rw [show k * g + z + 1 = k * g + (z + 1) by ring, Finset.sum_range_add,
    blocks_sum hg hX hY h1 (by omega), block_sum hg hX hY (m := z + 1)
    (by omega) (by omega)]
  simp only [Nat.lt_succ_iff]
  ring

theorem cnt_eq (c k : ℕ) : cnt c k = ((k - c - 1 : ℕ) : ℤ) := by
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    simp only [cnt, Finset.sum_range_succ] at ih ⊢
    rw [ih]
    by_cases h : c < k
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h]; omega

end RectangleWords

end SkewRibbonRecognition
