/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cutoffs.WrappedCopy
import SkewExistenceAyb.DescLoad.TurnItem
import SkewExistenceAyb.Tests.ChildCuts

/-!
# The end strips of a wrapped leaf

For `lem:wrapped-copy`, a retained first-strip interval copies into the window through
`eq:owner-square`. At a short right margin an overhanging interval is instead read across
the actual cut one period earlier. It is zero there, not a copy of a nonexistent item.
-/

namespace SkewExistenceAyb.Wrapped

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words Cutoffs LastColumn

/-- Copy a strict first-strip entry into the actual interior window at the same pitch phase. -/
def StrictEndCopies {A : Diagram} (hA : IsConnectedSkew A) {N : ℕ} (hN : span A = N)
    (b c : ℕ) : Prop :=
  ∀ x T : ℕ, 0 < x → x < b → c < T → T ≤ b + c →
    ∃ y, b ≤ y ∧ y + T ≤ N - b ∧ y % b = x ∧
      kernelEntry hA hN y (y + T) = kernelEntry hA hN x (x + T)

/-- The width-`b+c` owner square gives the literal copy while it fits; otherwise
move one period earlier and use the genuine before-cut. -/
theorem strict_end_copies_of_owner {A : Diagram} (hA : IsConnectedSkew A) {N a b c : ℕ}
    (hN : span A = N) (left : b ≤ a) (right : a + (b + c) + b ≤ N) (ab : b ∣ a)
    (double : 2 * b ≤ a ∨ a + (b + c) + 2 * b ≤ N)
    (cut : IsCut A (a - 1)) (owner : OwnerSquare A hA hN a (b + c) b) :
    StrictEndCopies hA hN b c := by
  intro x T x0 xb cT Tb
  have home := owner x (x + T) x0 xb (by omega) (by omega)
  by_cases fits : a + x + T ≤ N - b
  · refine ⟨a + x, by omega, fits, ?_, ?_⟩
    · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd ab, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt xb]
    · simpa [kernelEntry, Nat.add_assoc] using home.1
  push Not at fits
  have dim : b + c < x + T := by omega
  have margin : 2 * b ≤ a := by
    rcases double with h | h
    · exact h
    · omega
  refine ⟨a - b + x, by omega, by omega, ?_, ?_⟩
  · have dv := Nat.dvd_sub ab (dvd_refl b)
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dv, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt xb]
  · have vanish := cM_eq_zero_of_cut hA hN cut
      (show a - b + x ≤ a - 1 by omega) (show a - 1 < a - b + x + T by omega)
      (show a - b + x + T ≤ N by omega)
    unfold kernelEntry
    rw [vanish, home.2 dim]

/-- The short-owner alternative of `lem:wrapped-copy` provides the first-strip comparison on
both actual words and their two turns, without assuming any leaf gauge. -/
theorem wrapped_leaf_end_copies {F G D D' : Diagram} {N b c e a l : ℕ} {h : Coequal F G N}
    {Fu : ℕ → ZMod b → HField} (W : WrappedData (D := D) (D' := D') h b c e a l Fu)
    (short : l < 2 * b + c) :
    StrictEndCopies h.left h.span_left b c ∧ StrictEndCopies h.right h.span_right b c ∧
      StrictEndCopies (isConnectedSkew_rotate h.left) (span_rotate.trans h.span_left) b c ∧
      StrictEndCopies (isConnectedSkew_rotate h.right) (span_rotate.trans h.span_right) b c := by
  rcases W.placement with h' | ⟨rfl, large, ownF, ownG, ownFT, ownGT⟩
  · exact absurd h'.1 (not_le_of_gt short)
  have left := W.left_margin
  have right := W.right_margin
  have right' : N - (a + (b + c)) + (b + c) + b ≤ N := by omega
  have double' : 2 * b ≤ N - (a + (b + c)) ∨
      N - (a + (b + c)) + (b + c) + 2 * b ≤ N := by
    rcases large with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have TF := SkewExistenceAyb.DescLoad.itemOf_turn h.left h.span_left W.item.left
  have TG := SkewExistenceAyb.DescLoad.itemOf_turn h.right h.span_right W.item.right
  exact ⟨strict_end_copies_of_owner h.left h.span_left left right W.left_dvd large
      W.item.left.cut_left ownF,
    strict_end_copies_of_owner h.right h.span_right left right W.left_dvd large
      W.item.right.cut_left ownG,
    strict_end_copies_of_owner (isConnectedSkew_rotate h.left) (span_rotate.trans h.span_left)
      (by omega) right' W.right_dvd double' TF.cut_left ownFT,
    strict_end_copies_of_owner (isConnectedSkew_rotate h.right) (span_rotate.trans h.span_right)
      (by omega) right' W.right_dvd double' TG.cut_left ownGT⟩

/-- An item of width at least `2b+c` closes far enough after the translated first strip.
No covering item opened before `b` may have width greater than `b+c`. -/
theorem strict_end_copies_of_calibration {A D : Diagram} (hA : IsConnectedSkew A)
    {N a l b c : ℕ} (hN : span A = N) (item : ItemOf A a l D)
    (left : b ≤ a) (right : a + l + b ≤ N) (ab : b ∣ a) (long : 2 * b + c ≤ l)
    (read : ∀ k < b, uA item.connected k = uA hA k)
    (readT : ∀ k < b, uA (isConnectedSkew_rotate item.connected) k =
      uA (isConnectedSkew_rotate hA) k)
    (width : ∀ i j, IsPositiveItem (wordX D) (wordY D) i j → i < b → j < l → j - i ≤ b + c) :
    StrictEndCopies hA hN b c := by
  intro x T x0 xb cT Tb
  refine ⟨a + x, by omega, by omega, ?_, ?_⟩
  · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd ab, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt xb]
  · have eq := Slab.first_strip_copy (T := T) hA hN item (by omega) read readT width x0 xb
      (by omega) (by omega) (by omega)
    simpa [kernelEntry, Nat.add_assoc] using eq.symm

/-- Recover the actual equalities of the two low inputs from calibrated gauges. On turning
the first and second equality exchange roles, with the intrinsic word turned as well. -/
private theorem read_calibrated {A D : Diagram} (hA : IsConnectedSkew A) {b a l : ℕ}
    (C : History.CalibratedItem A hA b a l D) :
    (∀ k < b, uA C.item.connected k = uA hA k) ∧
      (∀ k < b, uA (isConnectedSkew_rotate C.item.connected) k =
        uA (isConnectedSkew_rotate hA) k) := by
  refine ⟨fun k kb => ?_, fun k kb => ?_⟩
  · have eq := Tests.coeff_of_ratio (constantCoeff_uS hA)
      (constantCoeff_nu C.item hA).1 C.nu_one kb
    simpa only [uS, PowerSeries.coeff_mk] using eq
  · have eq := Tests.coeff_of_ratio (constantCoeff_uS (isConnectedSkew_rotate hA))
      (constantCoeff_nu C.item hA).2 C.mu_one kb
    simpa only [uS, PowerSeries.coeff_mk] using eq

/-- Both strict strip copies for any calibrated long item, assuming the actual nested
width bound on each of its two orientations. -/
theorem strict_end_copies_of_long {A D : Diagram} (hA : IsConnectedSkew A)
    {N a l b c : ℕ} (hN : span A = N) (C : History.CalibratedItem A hA b a l D)
    (left : b ≤ a) (right : a + l + b ≤ N) (ab : b ∣ a) (ba : b ∣ N - (a + l))
    (long : 2 * b + c ≤ l)
    (width : ∀ i j, IsPositiveItem (wordX D) (wordY D) i j → i < b → j < l → j - i ≤ b + c)
    (widthT : ∀ i j, IsPositiveItem (wordX (rotate D)) (wordY (rotate D)) i j →
      i < b → j < l → j - i ≤ b + c) :
    StrictEndCopies hA hN b c ∧
      StrictEndCopies (isConnectedSkew_rotate hA) (span_rotate.trans hN) b c := by
  obtain ⟨read, readT⟩ := read_calibrated hA C
  have T := SkewExistenceAyb.DescLoad.itemOf_turn hA hN C.item
  refine ⟨strict_end_copies_of_calibration hA hN C.item left right ab long read readT width,
    strict_end_copies_of_calibration (isConnectedSkew_rotate hA) (span_rotate.trans hN) T
      (by omega) (by omega) ba long readT ?_ widthT⟩
  intro k hk
  simp only [rotate_rotate]
  exact read k hk

end SkewExistenceAyb.Wrapped
