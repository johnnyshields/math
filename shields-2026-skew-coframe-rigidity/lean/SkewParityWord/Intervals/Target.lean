/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Intervals/Target.lean (hop-history model for the chronological departure colors)
import SkewParityWord.Basic
import SkewParityWord.Intervals.Sorted

/-!
# The target and its displacements

Formalizes the first paragraphs of «Finite histories and interval ideals» (`sec:intervals`): the
height `H(j)`, the equivalence of the weak inequalities with nonnegativity of the height, the
count of target slots below a cut, the sorted target `b_0 < ⋯ < b_N` with `b_i ≥ 2 i`, and the
displacements `d_i = b_i - 2 i` with `d_N ≤ 1` and `d_{i+1} ≥ d_i - 1`.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

/-! ## Heights -/

/-- The height `H(j) = |Y ∩ [0,j]| - |X ∩ [0,j]|` of a pair of finite sets. -/
def hgt (X Y : Finset ℕ) (j : ℕ) : ℤ :=
  ((Y.filter (· ≤ j)).card : ℤ) - (X.filter (· ≤ j)).card

theorem FlagPair.height_eq (F : FlagPair N r) (j : ℕ) : F.height j = hgt F.X F.Y j := rfl

/-- The weak inequalities `x_i ≥ y_i` are equivalent to nonnegativity of the height. -/
theorem weak_iff_hgt_nonneg {X Y : Finset ℕ} (hX : X.card = r) (hY : Y.card = r) :
    (∀ i : Fin r, Y.orderEmbOfFin hY i ≤ X.orderEmbOfFin hX i) ↔ ∀ j, 0 ≤ hgt X Y j := by
  rw [orderEmbOfFin_le_iff_card_le hX hY]
  unfold hgt
  constructor <;> intro h j <;> have := h j <;> omega

theorem FlagPair.height_nonneg (F : FlagPair N r) (j : ℕ) : 0 ≤ F.height j :=
  (weak_iff_hgt_nonneg F.hX F.hY).1 F.weak j

/-- A flag pair from two sets of row ends and starts of equal size with nonnegative height. -/
def FlagPair.ofHeights (X Y : Finset ℕ) (hXI : X ⊆ range (N + 1)) (hYI : Y ⊆ range (N + 1))
    (hX : X.card = r) (hY : Y.card = r) (hH : ∀ j, 0 ≤ hgt X Y j) : FlagPair N r :=
  ⟨X, Y, hXI, hYI, hX, hY, (weak_iff_hgt_nonneg hX hY).2 hH⟩

/-! ## The target of a pair of sets -/

/-- The target slot set `B = {2 x : x ∈ X} ∪ {2 j + 1 : j ∈ I ∖ Y}` of a pair of sets. -/
def tgt (N : ℕ) (X Y : Finset ℕ) : Finset ℕ :=
  X.image (2 * ·) ∪ ((range (N + 1)) \ Y).image (fun j ↦ 2 * j + 1)

theorem FlagPair.target_eq_tgt (F : FlagPair N r) : F.target = tgt N F.X F.Y := rfl

theorem mem_tgt {X Y : Finset ℕ} {s : ℕ} :
    s ∈ tgt N X Y ↔ (s % 2 = 0 ∧ s / 2 ∈ X) ∨ (s % 2 = 1 ∧ s / 2 ≤ N ∧ s / 2 ∉ Y) := by
  unfold tgt
  simp only [mem_union, mem_image, mem_sdiff, mem_range]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨j, ⟨hj, hjY⟩, rfl⟩)
    · left; refine ⟨by omega, ?_⟩; simpa [Nat.mul_div_cancel_left] using hx
    · right; refine ⟨by omega, by omega, ?_⟩
      have : (2 * j + 1) / 2 = j := by omega
      rw [this]; exact hjY
  · rintro (⟨h0, hx⟩ | ⟨h1, hle, hY⟩)
    · left; exact ⟨s / 2, hx, by omega⟩
    · right; exact ⟨s / 2, ⟨by omega, hY⟩, by omega⟩

theorem tgt_disjoint (X Y : Finset ℕ) :
    Disjoint (X.image (2 * ·)) (((range (N + 1)) \ Y).image (fun j ↦ 2 * j + 1)) := by
  rw [Finset.disjoint_left]
  intro s hs hs'
  simp only [mem_image] at hs hs'
  obtain ⟨x, _, rfl⟩ := hs
  obtain ⟨j, _, hj⟩ := hs'
  omega

theorem card_tgt {X Y : Finset ℕ} (hYI : Y ⊆ range (N + 1)) :
    (tgt N X Y).card = X.card + (N + 1 - Y.card) := by
  unfold tgt
  rw [card_union_of_disjoint (tgt_disjoint X Y),
    card_image_of_injective _ (fun a b h ↦ by omega),
    card_image_of_injective _ (fun a b h ↦ by omega),
    card_sdiff_of_subset hYI, card_range]

theorem tgt_subset {X Y : Finset ℕ} (hXI : X ⊆ range (N + 1)) : tgt N X Y ⊆ range (2 * N + 2) := by
  intro s hs
  rw [mem_tgt] at hs
  simp only [mem_range]
  rcases hs with ⟨h0, hx⟩ | ⟨h1, hle, hY⟩
  · have := hXI hx; simp only [mem_range] at this; omega
  · omega

theorem FlagPair.mem_target {F : FlagPair N r} {s : ℕ} :
    s ∈ F.target ↔ (s % 2 = 0 ∧ s / 2 ∈ F.X) ∨ (s % 2 = 1 ∧ s / 2 ≤ N ∧ s / 2 ∉ F.Y) :=
  mem_tgt

theorem FlagPair.card_target (F : FlagPair N r) : F.target.card = N + 1 := by
  rw [F.target_eq_tgt, card_tgt F.hYI, F.hX, F.hY]
  have := card_le_card F.hYI
  rw [F.hY, card_range] at this
  omega

theorem FlagPair.target_subset (F : FlagPair N r) : F.target ⊆ range (2 * N + 2) :=
  tgt_subset F.hXI

/-- The number of target slots below a cut, split into even slots (row ends) and odd slots
(positions that are not row starts). -/
theorem card_tgt_filter_lt (X Y : Finset ℕ) (m : ℕ) :
    ((tgt N X Y).filter (· < m)).card =
      (X.filter fun x ↦ 2 * x < m).card +
        (((range (N + 1)) \ Y).filter fun t ↦ 2 * t + 1 < m).card := by
  unfold tgt
  rw [filter_union, card_union_of_disjoint
    (Finset.disjoint_filter_filter (tgt_disjoint X Y)), filter_image, filter_image,
    card_image_of_injective _ (fun a b h ↦ by omega),
    card_image_of_injective _ (fun a b h ↦ by omega)]

/-- Positions `t ≤ j` of the frame are split into row starts and the rest. -/
theorem card_nonStart_le {Y : Finset ℕ} {j : ℕ} (hj : j ≤ N) :
    (((range (N + 1)) \ Y).filter (· ≤ j)).card + (Y.filter (· ≤ j)).card = j + 1 := by
  have h1 : ((range (N + 1)) \ Y).filter (· ≤ j) =
      (range (j + 1)) \ (Y.filter (· ≤ j)) := by
    ext t
    simp only [mem_filter, mem_sdiff, mem_range]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨by omega, fun h ↦ h2 h.1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by omega, fun h ↦ h2 ⟨h, by omega⟩⟩, by omega⟩
  rw [h1, card_sdiff_of_subset (by intro t ht; simp only [mem_filter, mem_range] at ht ⊢; omega),
    card_range]
  have : (Y.filter (· ≤ j)).card ≤ j + 1 := by
    have := card_le_card (show Y.filter (· ≤ j) ⊆ range (j + 1) by
      intro t ht; simp only [mem_filter, mem_range] at ht ⊢; omega)
    simpa using this
  omega

/-- Exactly `j + 1 - H(j)` target slots lie through `2 j + 1`. -/
theorem card_tgt_lt_even {X Y : Finset ℕ} {j : ℕ} (hj : j ≤ N) :
    (((tgt N X Y).filter (· < 2 * (j + 1))).card : ℤ) = j + 1 - hgt X Y j := by
  rw [card_tgt_filter_lt]
  have hX : X.filter (fun x ↦ 2 * x < 2 * (j + 1)) = X.filter (· ≤ j) := by
    apply filter_congr; intro x _; omega
  have hY : ((range (N + 1)) \ Y).filter (fun t ↦ 2 * t + 1 < 2 * (j + 1)) =
      ((range (N + 1)) \ Y).filter (· ≤ j) := by
    apply filter_congr; intro x _; omega
  rw [hX, hY]
  have := card_nonStart_le (Y := Y) hj
  unfold hgt
  push_cast
  omega

theorem FlagPair.card_target_lt_even (F : FlagPair N r) {j : ℕ} (hj : j ≤ N) :
    ((F.target.filter (· < 2 * (j + 1))).card : ℤ) = j + 1 - F.height j :=
  card_tgt_lt_even hj

/-- For an occupied odd slot `2 t + 1`, the number of target slots below it is `t - H(t)`. -/
theorem FlagPair.card_target_lt_odd (F : FlagPair N r) {t : ℕ} (ht : t ∈ range (N + 1) \ F.Y) :
    ((F.target.filter (· < 2 * t + 1)).card : ℤ) = t - F.height t := by
  rw [mem_sdiff, mem_range] at ht
  obtain ⟨ht1, ht2⟩ := ht
  rw [F.target_eq_tgt, card_tgt_filter_lt]
  have hX : F.X.filter (fun x ↦ 2 * x < 2 * t + 1) = F.X.filter (· ≤ t) := by
    apply filter_congr; intro x _; omega
  have hY : ((range (N + 1)) \ F.Y).filter (fun s ↦ 2 * s + 1 < 2 * t + 1) =
      (((range (N + 1)) \ F.Y).filter (· ≤ t)).erase t := by
    ext s
    simp only [mem_filter, mem_erase, mem_sdiff, mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨by omega, ⟨h1, h2⟩, by omega⟩
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
      exact ⟨⟨h2, h3⟩, by omega⟩
  have hmem : t ∈ ((range (N + 1)) \ F.Y).filter (· ≤ t) := by
    simp only [mem_filter, mem_sdiff, mem_range]
    exact ⟨⟨ht1, ht2⟩, le_rfl⟩
  rw [hX, hY, card_erase_of_mem hmem]
  have := card_nonStart_le (Y := F.Y) (by omega : t ≤ N)
  have h1 : 1 ≤ (((range (N + 1)) \ F.Y).filter (· ≤ t)).card := card_pos.2 ⟨t, hmem⟩
  unfold FlagPair.height
  push_cast [Nat.cast_sub h1]
  omega

/-! ## The sorted target -/

/-- The `i`-th smallest slot `b_i` of the target, counting from `0`. -/
noncomputable def FlagPair.b (F : FlagPair N r) (i : Fin (N + 1)) : ℕ :=
  F.target.orderEmbOfFin F.card_target i

/-- The displacement `d_i = b_i - 2 i`, taken to be `0` outside the frame. -/
noncomputable def FlagPair.disp (F : FlagPair N r) (i : ℕ) : ℕ :=
  if h : i < N + 1 then F.b ⟨i, h⟩ - 2 * i else 0

/-- The height inequalities say precisely that `b_i ≥ 2 i`. -/
theorem FlagPair.two_mul_le_b (F : FlagPair N r) (i : Fin (N + 1)) : 2 * (i : ℕ) ≤ F.b i := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.2
  have hi1 : 1 ≤ (i : ℕ) := by omega
  have h1 := F.card_target_lt_even (j := (i : ℕ) - 1) (by omega)
  have hH := F.height_nonneg ((i : ℕ) - 1)
  have hsub : (F.target.filter (· < F.b i)) ⊂ F.target.filter (· < 2 * ((i : ℕ) - 1 + 1)) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨F.b i, ?_, ?_⟩
      · simp only [mem_filter]
        exact ⟨Finset.orderEmbOfFin_mem _ _ _, by omega⟩
      · simp
    · intro s hs
      simp only [mem_filter] at hs ⊢
      exact ⟨hs.1, by omega⟩
  have hcard := card_lt_card hsub
  have h2 : (F.target.filter (· < F.b i)).card = i := card_filter_lt_orderEmbOfFin _ i
  omega

theorem FlagPair.b_le (F : FlagPair N r) (i : Fin (N + 1)) : F.b i ≤ 2 * N + 1 := by
  have := F.target_subset (Finset.orderEmbOfFin_mem _ F.card_target i)
  simp only [mem_range] at this
  unfold FlagPair.b
  omega

theorem FlagPair.b_lt_b (F : FlagPair N r) {i j : Fin (N + 1)} (h : i < j) : F.b i < F.b j :=
  (F.target.orderEmbOfFin F.card_target).strictMono h

theorem FlagPair.two_mul_add_disp (F : FlagPair N r) {i : ℕ} (hi : i < N + 1) :
    2 * i + F.disp i = F.b ⟨i, hi⟩ := by
  have : 2 * i ≤ F.b ⟨i, hi⟩ := F.two_mul_le_b ⟨i, hi⟩
  simp only [FlagPair.disp, hi, dite_true]
  omega

theorem FlagPair.disp_last_le (F : FlagPair N r) : F.disp N ≤ 1 := by
  have := F.b_le ⟨N, by omega⟩
  simp only [FlagPair.disp, Nat.lt_succ_self, dite_true]
  omega

theorem FlagPair.disp_le_succ (F : FlagPair N r) {i : ℕ} (hi : i < N) :
    F.disp i ≤ F.disp (i + 1) + 1 := by
  have h1 := F.two_mul_add_disp (i := i) (by omega)
  have h2 := F.two_mul_add_disp (i := i + 1) (by omega)
  have h3 := F.b_lt_b (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) (by simp [Fin.lt_def])
  omega

theorem FlagPair.disp_le (F : FlagPair N r) {i : ℕ} (hi : i ≤ N) : F.disp i ≤ N + 1 - i := by
  obtain ⟨k, hk⟩ : ∃ k, N - i = k := ⟨_, rfl⟩
  induction k generalizing i with
  | zero =>
    have : i = N := by omega
    subst this
    have := F.disp_last_le
    omega
  | succ k ih =>
    have := F.disp_le_succ (i := i) (by omega)
    have := ih (i := i + 1) (by omega) (by omega)
    omega

/-- Along an increasing step, the displacement decreases by at most the step. -/
theorem FlagPair.disp_le_add (F : FlagPair N r) {i i' : ℕ} (h : i ≤ i') (hi' : i' ≤ N) :
    F.disp i ≤ F.disp i' + (i' - i) := by
  obtain ⟨k, hk⟩ : ∃ k, i' - i = k := ⟨_, rfl⟩
  induction k generalizing i with
  | zero =>
    have : i = i' := by omega
    subst this; omega
  | succ k ih =>
    have := F.disp_le_succ (i := i) (by omega)
    have := ih (i := i + 1) (by omega) (by omega)
    omega

/-- The target is the set of `2 i + d_i`. -/
theorem FlagPair.target_eq_image_disp (F : FlagPair N r) :
    F.target = (range (N + 1)).image fun i ↦ 2 * i + F.disp i := by
  conv_lhs => rw [← Finset.image_orderEmbOfFin_univ F.target F.card_target]
  ext s
  simp only [mem_image, mem_univ, true_and, mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.2, F.two_mul_add_disp i.2⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, (F.two_mul_add_disp hi).symm⟩

end SkewParityWord
