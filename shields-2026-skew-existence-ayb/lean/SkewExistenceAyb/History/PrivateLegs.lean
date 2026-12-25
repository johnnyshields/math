/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# `subsec:lag-row`: three private legs

Three functions whose sum vanishes on a slice `j₀ + j₁ + j₂ = T` of a box are affine on their
projections with a common slope.  If all three vanish at one point `τ` with `3 τ ≠ T`, they vanish
on their projections.  This is the case of the three private legs in which the lag clears the three
values at `τ = R - 1`.
-/

namespace SkewExistenceAyb.History

variable {K : Type*}

/-- **Affine with a common slope.**  `f`, `g`, `h` on the boxes `[0, X]`, `[0, Y]`, `[0, Z]` with
zero sum on the slice of level `T`: there is one slope `ξ` for the adjacent differences of all
three on their projections. -/
theorem common_slope [AddCommGroup K] {f g h : ℤ → K} {X Y Z T : ℤ} (X1 : 1 ≤ X) (Y1 : 1 ≤ Y)
    (Z1 : 1 ≤ Z) (XT : X ≤ T) (YT : Y ≤ T) (ZT : Z ≤ T)
    (top : T < X + Y + Z)
    (zero : ∀ i j k, 0 ≤ i → i ≤ X → 0 ≤ j → j ≤ Y → 0 ≤ k → k ≤ Z → i + j + k = T →
      f i + g j + h k = 0) :
    ∃ ξ : K, (∀ i, 0 ≤ i → T - Y - Z ≤ i → i < X → f (i + 1) - f i = ξ) ∧
      (∀ j, 0 ≤ j → T - X - Z ≤ j → j < Y → g (j + 1) - g j = ξ) ∧
      (∀ k, 0 ≤ k → T - X - Y ≤ k → k < Z → h (k + 1) - h k = ξ) := by
  have fg : ∀ i j, 0 ≤ i → i < X → 0 ≤ j → j < Y → 0 ≤ T - 1 - i - j → T - 1 - i - j ≤ Z →
      f (i + 1) - f i = g (j + 1) - g j := by
    intro i j i0 iX j0 jY k0 kZ
    have a := zero (i + 1) j (T - 1 - i - j) (by omega) (by omega) j0 (by omega) k0 kZ (by ring)
    have b := zero i (j + 1) (T - 1 - i - j) i0 (by omega) (by omega) (by omega) k0 kZ (by ring)
    rw [← sub_eq_zero]
    calc f (i + 1) - f i - (g (j + 1) - g j)
        = (f (i + 1) + g j + h (T - 1 - i - j)) - (f i + g (j + 1) + h (T - 1 - i - j)) := by abel
      _ = 0 := by rw [a, b, sub_zero]
  have fh : ∀ i k, 0 ≤ i → i < X → 0 ≤ k → k < Z → 0 ≤ T - 1 - i - k → T - 1 - i - k ≤ Y →
      f (i + 1) - f i = h (k + 1) - h k := by
    intro i k i0 iX k0 kZ j0 jY
    have a := zero (i + 1) (T - 1 - i - k) k (by omega) (by omega) j0 jY k0 (by omega) (by ring)
    have b := zero i (T - 1 - i - k) (k + 1) i0 (by omega) j0 jY (by omega) (by omega) (by ring)
    rw [← sub_eq_zero]
    calc f (i + 1) - f i - (h (k + 1) - h k)
        = (f (i + 1) + g (T - 1 - i - k) + h k) - (f i + g (T - 1 - i - k) + h (k + 1)) := by abel
      _ = 0 := by rw [a, b, sub_zero]
  set lo := max 0 (T - Y - Z) with hlo
  have lo0 : 0 ≤ lo := le_max_left _ _
  have loT : T - Y - Z ≤ lo := le_max_right _ _
  have loX : lo < X := max_lt (by omega) (by omega)
  have const : ∀ i, lo ≤ i → i < X → f (i + 1) - f i = f (lo + 1) - f lo := by
    intro i hi
    induction i, hi using Int.leInduction with
    | base => intro _; rfl
    | succ i hi ih =>
      intro iX
      rw [← ih (by omega)]
      -- a second leg linked to both `i` and `i + 1`
      set j := max 0 (T - 1 - i - Z) with hj
      rw [fg (i + 1) j (by omega) iX (by omega) (by omega) (by omega) (by omega),
        fg i j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  refine ⟨f (lo + 1) - f lo, fun i i0 il iX => const i (by omega) iX, ?_, ?_⟩
  · intro j j0 jl jY
    set i := max lo (T - 1 - j - Z) with hi
    rw [← const i (by omega) (by omega)]
    exact (fg i j (by omega) (by omega) j0 jY (by omega) (by omega)).symm
  · intro k k0 kl kZ
    set i := max lo (T - 1 - k - Y) with hi
    rw [← const i (by omega) (by omega)]
    exact (fh i k (by omega) (by omega) k0 kZ (by omega) (by omega)).symm

/-- A function with constant adjacent differences on `[a, b]` is affine there. -/
theorem affine_of_diff [AddCommGroup K] {f : ℤ → K} {a b : ℤ} {ξ : K}
    (diff : ∀ i, a ≤ i → i < b → f (i + 1) - f i = ξ) {x y : ℤ} (ax : a ≤ x) (xb : x ≤ b)
    (ay : a ≤ y) (yb : y ≤ b) : f y - f x = (y - x) • ξ := by
  have from_a : ∀ z, a ≤ z → z ≤ b → f z - f a = (z - a) • ξ := by
    intro z hz
    induction z, hz using Int.leInduction with
    | base => simp
    | succ z hz ih =>
      intro zb
      have h := diff z hz (by omega)
      rw [show z + 1 - a = (z - a) + 1 by ring, add_zsmul, one_zsmul, ← ih (by omega), ← h]
      abel
  rw [← sub_sub_sub_cancel_right (f y) (f x) (f a), from_a y ay yb, from_a x ax xb,
    sub_eq_iff_eq_add, ← add_zsmul]
  congr 1
  ring

/-- **The three private charges vanish.**  Under the hypotheses of `common_slope`, if all three
vanish at a point `τ` of their projections and `3 τ ≠ T`, then all three vanish on their
projections. -/
theorem private_legs_vanish [Field K] [CharZero K] {f g h : ℤ → K} {X Y Z T τ : ℤ}
    (X1 : 1 ≤ X) (Y1 : 1 ≤ Y) (Z1 : 1 ≤ Z) (XT : X ≤ T) (YT : Y ≤ T) (ZT : Z ≤ T)
    (top : T < X + Y + Z)
    (zero : ∀ i j k, 0 ≤ i → i ≤ X → 0 ≤ j → j ≤ Y → 0 ≤ k → k ≤ Z → i + j + k = T →
      f i + g j + h k = 0)
    (τ0 : 0 ≤ τ) (τX : τ ≤ X) (τY : τ ≤ Y) (τZ : τ ≤ Z) (τf : T - Y - Z ≤ τ)
    (τg : T - X - Z ≤ τ) (τh : T - X - Y ≤ τ) (hf : f τ = 0) (hg : g τ = 0) (hh : h τ = 0)
    (off : 3 * τ ≠ T) :
    (∀ i, 0 ≤ i → T - Y - Z ≤ i → i ≤ X → f i = 0) ∧
      (∀ j, 0 ≤ j → T - X - Z ≤ j → j ≤ Y → g j = 0) ∧
      (∀ k, 0 ≤ k → T - X - Y ≤ k → k ≤ Z → h k = 0) := by
  obtain ⟨ξ, df, dg, dh⟩ := common_slope X1 Y1 Z1 XT YT ZT top zero
  have vf : ∀ i, 0 ≤ i → T - Y - Z ≤ i → i ≤ X → f i = ((i - τ : ℤ) : K) * ξ := by
    intro i i0 il iX
    have := affine_of_diff (f := f) (a := max 0 (T - Y - Z)) (b := X) (ξ := ξ)
      (fun j hj jX => df j (by omega) (by omega) jX) (x := τ) (y := i) (by omega) τX (by omega) iX
    rwa [hf, sub_zero, zsmul_eq_mul] at this
  have vg : ∀ j, 0 ≤ j → T - X - Z ≤ j → j ≤ Y → g j = ((j - τ : ℤ) : K) * ξ := by
    intro j j0 jl jY
    have := affine_of_diff (f := g) (a := max 0 (T - X - Z)) (b := Y) (ξ := ξ)
      (fun i hi iY => dg i (by omega) (by omega) iY) (x := τ) (y := j) (by omega) τY (by omega) jY
    rwa [hg, sub_zero, zsmul_eq_mul] at this
  have vh : ∀ k, 0 ≤ k → T - X - Y ≤ k → k ≤ Z → h k = ((k - τ : ℤ) : K) * ξ := by
    intro k k0 kl kZ
    have := affine_of_diff (f := h) (a := max 0 (T - X - Y)) (b := Z) (ξ := ξ)
      (fun i hi iZ => dh i (by omega) (by omega) iZ) (x := τ) (y := k) (by omega) τZ (by omega) kZ
    rwa [hh, sub_zero, zsmul_eq_mul] at this
  -- one point of the slice
  set i := min X (T - max 0 (T - X - Y)) with hi
  set j := min Y (T - i - max 0 (T - X - Y)) with hj
  set k := T - i - j with hk
  have s := zero i j k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  rw [vf i (by omega) (by omega) (by omega), vg j (by omega) (by omega) (by omega),
    vh k (by omega) (by omega) (by omega), ← add_mul, ← add_mul] at s
  have e : ((i - τ : ℤ) : K) + ((j - τ : ℤ) : K) + ((k - τ : ℤ) : K)
      = ((T - 3 * τ : ℤ) : K) := by
    rw [← Int.cast_add, ← Int.cast_add]
    congr 1
    omega
  rw [e] at s
  have ξ0 : ξ = 0 := (mul_eq_zero.1 s).resolve_left (Int.cast_ne_zero.2 (by omega))
  exact ⟨fun i a b c => by rw [vf i a b c, ξ0, mul_zero],
    fun j a b c => by rw [vg j a b c, ξ0, mul_zero],
    fun k a b c => by rw [vh k a b c, ξ0, mul_zero]⟩

/-- The hypotheses are satisfiable, at the paper's ranges with `R = 5`. -/
example : ∃ (f : ℤ → ℚ) (X T τ : ℤ), 1 ≤ X ∧ X ≤ T ∧ T < X + X + X ∧ 3 * τ ≠ T ∧
    f τ = 0 ∧ ∀ i j k : ℤ, f i + f j + f k = 0 :=
  ⟨0, 5, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, rfl, by simp⟩

end SkewExistenceAyb.History
