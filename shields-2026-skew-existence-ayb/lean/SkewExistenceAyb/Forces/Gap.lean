/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Items
import SkewExistenceAyb.Forces.Rows

/-!
# The weak mask of an interval between two cuts

For a connected diagram with cuts at `s - 1` and `s + n` the two labeled sets on `[s, s + n]`
form a weak mask whose weak inverse is the block of the proper inverse `L_A`, and whose stops are
the cuts of the diagram.

* `gapMask`: the mask.
* `gapMask_inverse`: `L_A` on the interval is the weak inverse.
* `gapMask_isStop_iff`: stops are cuts.
* `gapMask_stopFrom_lt`: a cut in `[s + w, s + b)` makes the whole touching `w` end before `b`.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask

variable {A : Diagram} {N s n : ℕ}

/-- The inputs of `[s, s + n]`, from position `s`. -/
noncomputable def gapS (A : Diagram) (s n : ℕ) : Finset (Fin (n + 1)) :=
  univ.filter fun k => s + k.val ∈ boundaryY A

/-- The tests of `[s, s + n]`, from position `s`. -/
noncomputable def gapP (A : Diagram) (s n : ℕ) : Finset (Fin (n + 1)) :=
  univ.filter fun k => s + k.val ∈ boundaryX A

private theorem card_split (B : Finset ℕ) (s0 : 0 < s) (k : Fin (n + 1)) :
    (B.filter (· ≤ s + k.val)).card = (B.filter (· ≤ s - 1)).card
      + ((univ.filter fun j : Fin (n + 1) => s + j.val ∈ B).filter (· ≤ k)).card := by
  set G := (univ.filter fun j : Fin (n + 1) => s + j.val ∈ B).filter (· ≤ k) with hG
  have inj : Set.InjOn (fun j : Fin (n + 1) => s + j.val) G := fun a _ b _ h =>
    Fin.ext (by simpa using h)
  rw [← card_image_of_injOn inj, ← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_filter, mem_union, mem_image, hG, mem_univ, true_and]
    constructor
    · rintro ⟨hx, le⟩
      by_cases h : x ≤ s - 1
      · exact Or.inl ⟨hx, h⟩
      have lt : x - s < n + 1 := by have := k.isLt; omega
      have e : s + (x - s) = x := by omega
      refine Or.inr ⟨⟨x - s, lt⟩, ⟨by simpa [e] using hx, ?_⟩, e⟩
      rw [Fin.le_def]
      change x - s ≤ k.val
      omega
    · rintro (⟨hx, h⟩ | ⟨j, ⟨hj, jk⟩, rfl⟩)
      · exact ⟨hx, by omega⟩
      · have : j.val ≤ k.val := jk
        exact ⟨hj, by omega⟩
  · refine disjoint_left.2 fun x h1 h2 => ?_
    obtain ⟨j, _, rfl⟩ := mem_image.1 h2
    have := (mem_filter.1 h1).2
    omega

/-- The excess of the interval through `k` is the height at `s + k` less one. -/
theorem gap_excess (hA : IsConnectedSkew A) (s0 : 0 < s) (cut : IsCut A (s - 1))
    (k : Fin (n + 1)) (hk : s + k.val ≤ span A) :
    heightB A (s + k.val) - 1
      = (((gapS A s n).filter (· ≤ k)).card : ℤ) - ((gapP A s n).filter (· ≤ k)).card := by
  have h1 := heightB_eq_card hA hk
  have h2 := heightB_eq_card hA (show s - 1 ≤ span A by have := cut.1; omega)
  rw [cut.2, card_split (n := n) (boundaryY A) s0 k, card_split (n := n) (boundaryX A) s0 k]
    at *
  unfold gapS gapP
  push_cast at h1
  omega

/-- **The weak mask of the interval `[s, s + n]` between two cuts.** -/
noncomputable def gapMask (hA : IsConnectedSkew A) (s0 : 0 < s) (cut₀ : IsCut A (s - 1))
    (cut₁ : IsCut A (s + n)) : WeakMask n where
  S := gapS A s n
  P := gapP A s n
  card_eq := by
    have e := gap_excess (n := n) hA s0 cut₀ (Fin.last n) (by
      have := cut₁.1
      simp only [Fin.val_last]
      omega)
    simp only [Fin.val_last] at e
    rw [cut₁.2, filter_true_of_mem fun x _ => Fin.le_last x,
      filter_true_of_mem fun x _ => Fin.le_last x] at e
    omega
  weak k := by
    have lt : s + k.val < span A := by
      have := cut₁.1
      have := k.isLt
      omega
    have e := gap_excess (n := n) hA s0 cut₀ k lt.le
    have := (closedWord_wordX_wordY hA).height_pos (s + k.val) lt
    change 0 < heightB A (s + k.val) at this
    omega

/-- **Stops are cuts.** -/
theorem gapMask_isStop_iff (hA : IsConnectedSkew A) (s0 : 0 < s) (cut₀ : IsCut A (s - 1))
    (cut₁ : IsCut A (s + n)) (k : Fin (n + 1)) :
    (gapMask hA s0 cut₀ cut₁).IsStop k ↔ IsCut A (s + k.val) := by
  have lt : s + k.val < span A := by
    have := cut₁.1
    have := k.isLt
    omega
  have e := gap_excess (n := n) hA s0 cut₀ k lt.le
  change ((gapS A s n).filter (· ≤ k)).card = ((gapP A s n).filter (· ≤ k)).card ↔ _
  unfold IsCut
  omega

/-- A cut of the diagram in `[s + w, s + b)` ends the whole touching `w` before `b`. -/
theorem gapMask_stopFrom_lt (hA : IsConnectedSkew A) (s0 : 0 < s) (cut₀ : IsCut A (s - 1))
    (cut₁ : IsCut A (s + n)) (w k : Fin (n + 1)) (wk : w ≤ k) {b : ℕ} (kb : k.val < b)
    (cut : IsCut A (s + k.val)) : ((gapMask hA s0 cut₀ cut₁).stopFrom w).val < b := by
  have : (gapMask hA s0 cut₀ cut₁).stopFrom w ≤ k :=
    min'_le _ _ (mem_filter.2 ⟨mem_univ _, wk,
      (gapMask_isStop_iff hA s0 cut₀ cut₁ k).2 cut⟩)
  exact lt_of_le_of_lt (Fin.le_def.1 this) kb

/-- **`L_A` between two cuts is the weak inverse of the mask.** -/
theorem gapMask_inverse (hA : IsConnectedSkew A) (hN : span A = N) (s0 : 0 < s)
    (cut₀ : IsCut A (s - 1)) (cut₁ : IsCut A (s + n)) (h : s + n < N) (x y : Fin (n + 1)) :
    (gapMask hA s0 cut₀ cut₁).inverse x y
      = lM hA hN ⟨s + x.val, by have := x.isLt; omega⟩ ⟨s + y.val, by have := y.isLt; omega⟩ := by
  set e : Fin (n + 1) → Fin (N + 1) := fun k => ⟨s + k.val, by have := k.isLt; omega⟩ with he
  have ev : ∀ k, (e k).val = s + k.val := fun _ => rfl
  have einj : Function.Injective e := fun a b c => by
    have := congrArg Fin.val c
    rw [ev, ev] at this
    exact Fin.ext (by omega)
  have hL := isProperInv_lM hA hN
  set L := lM hA hN with hLdef
  have heat : ∀ p q, heatSquare n p q = toep N hS (e p) (e q) := by
    intro p q
    rw [heatSquare_eq_toep]
    simp only [toep, of_apply, Fin.le_def, ev]
    exact if_congr (by omega) (by rw [Nat.add_sub_add_left]) rfl
  have restrict : ∀ g : Fin (N + 1) → HField,
      (∀ q : Fin (N + 1), (q.val < s ∨ s + n < q.val) → g q = 0) →
      ∑ p : Fin (n + 1), g (e p) = ∑ q, g q := by
    intro g hg
    refine sum_of_injOn e einj.injOn (fun _ _ => mem_coe.2 (mem_univ _)) (fun q _ hq => ?_)
      (fun _ _ => rfl)
    refine hg q ?_
    by_contra c
    have lt : q.val - s < n + 1 := by omega
    exact hq ⟨⟨q.val - s, lt⟩, mem_coe.2 (mem_univ _), Fin.ext (by rw [ev]; simp only; omega)⟩
  have inS : ∀ k, k ∈ gapS A s n → (e k).val ∈ boundaryY A ∧ (e k).val ≠ 0 := fun k hk =>
    ⟨(mem_filter.1 hk).2, by rw [ev]; omega⟩
  have inP : ∀ k : Fin (n + 1), k ∈ gapP A s n → (e k).val ∈ boundaryX A ∧ (e k).val ≠ N :=
    fun k hk => ⟨(mem_filter.1 hk).2, by rw [ev]; have := k.isLt; omega⟩
  have block : IsPaddedInverse (heatSquare n) (gapS A s n) (gapP A s n)
      (Matrix.of fun x y => L (e x) (e y)) := by
    refine ⟨fun x y hxy => ?_, fun x hx x' hx' => ?_, fun y hy y' hy' => ?_⟩
    · obtain ⟨⟨a, _⟩, b, _⟩ := hL.support _ _ hxy
      exact ⟨mem_filter.2 ⟨mem_univ _, a⟩, mem_filter.2 ⟨mem_univ _, b⟩⟩
    · have full := hL.left (e x) (e x') (inS x hx).1 (inS x hx).2 (inS x' hx').1
        (inS x' hx').2
      rw [mul_apply] at full ⊢
      simp only [of_apply, heat]
      rw [restrict (fun q => L (e x) q * toep N hS q (e x')) fun q hq => ?_, full]
      · simp only [one_apply, einj.eq_iff]
      rcases hq with hq | hq
      · have : toep N hS q (e x') = 0 := by
          rw [toep, of_apply, ite_eq_right]
          rw [Fin.le_def, ev]
          omega
        rw [this, mul_zero]
      · have : L (e x) q = 0 := lM_eq_zero_of_cut hA hN cut₁
          (by rw [ev]; have := x.isLt; omega) hq
        rw [this, zero_mul]
    · have full := hL.right (e y) (e y') (inP y hy).1 (inP y hy).2 (inP y' hy').1
        (inP y' hy').2
      rw [mul_apply] at full ⊢
      simp only [of_apply, heat]
      rw [restrict (fun q => toep N hS (e y) q * L q (e y')) fun q hq => ?_, full]
      · simp only [one_apply, einj.eq_iff]
      rcases hq with hq | hq
      · have : L q (e y') = 0 := lM_eq_zero_of_cut hA hN cut₀ (by omega)
          (by rw [ev]; omega)
        rw [this, mul_zero]
      · have : toep N hS (e y) q = 0 := by
          rw [toep, of_apply, ite_eq_right]
          rw [Fin.le_def, ev]
          have := y.isLt
          omega
        rw [this, zero_mul]
  rw [← (gapMask hA s0 cut₀ cut₁).eq_inverse (L := Matrix.of fun x y => L (e x) (e y)) block]
  rfl

end SkewExistenceAyb.Forces
