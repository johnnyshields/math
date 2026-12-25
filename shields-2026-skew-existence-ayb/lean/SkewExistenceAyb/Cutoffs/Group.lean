/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.Charges
import SkewExistenceAyb.History.ShortGroup

/-!
# The genuine simultaneous list from the arrays

`eq:short-group` and the disjointness `A_y J_y = 0` from `eq:polarized` at the total `2 R s` on grid
arguments, where `A_y = X (y s) ((R - y) s)` and `J_y = Y (y s) ((R - y) s)`.  The input is that a
protected argument has no direct partner through total `2 R s - n` other than the one at score `R`.
-/

namespace SkewExistenceAyb.Cutoffs

open Finset SkewGluing SkewExistenceAyb.Induction SkewExistenceAyb.Boxes
  SkewExistenceAyb.History

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N} {X Y : ℕ → ℕ → HField}

/-- A grid argument `y` (in units of `s`) is protected: `L ∤ y` or `y > R - L`. -/
def Protected (L R y : ℕ) : Prop := ¬L ∣ y ∨ R - L < y

/-- The argument `y s` has no direct partner through total `2 R s - n` except at score `R`. -/
def NoOtherPartner (X : ℕ → ℕ → HField) (n R s y : ℕ) : Prop :=
  ∀ q, y * s + q + n ≤ 2 * (R * s) → X (y * s) q ≠ 0 → y * s + q = R * s

/-- **No other partner from the grid.**  A protected argument has no direct partner through total
`2 R s - n` other than at score `R`: below `m` there is none, through `R s` an earlier score has
both ends on `L`, and past `R s` the absence of post pairs is assumed. -/
theorem noOtherPartner_of_grid (H : ArrayFacts N m n (ent h.xM) X Y) {R s L y : ℕ}
    (RN : R * s ≤ N) (yR : y ≤ R) (prot : Protected L R y)
    (grid : Grid N s (N + 1) X)
    (earlier : ∀ x z, x + z < R → X (x * s) (z * s) ≠ 0 → L ∣ x ∧ L ∣ z)
    (posts : ∀ q, R * s < y * s + q → y * s + q + n ≤ 2 * (R * s) → X (y * s) q = 0) :
    NoOtherPartner X n R s y := by
  intro q le ne
  rcases lt_trichotomy (y * s + q) (R * s) with lt | eq | gt
  swap
  · exact eq
  swap
  · exact absurd (posts q gt le) ne
  have yN : y * s ≤ N := (Nat.mul_le_mul_right s yR).trans RN
  obtain ⟨-, z, rfl⟩ := grid (y * s) q yN (by omega) (by omega) ne
  rw [Nat.mul_comm s z] at lt ne
  have yz : y + z < R := Nat.lt_of_mul_lt_mul_right (a := s) (by rwa [add_mul])
  obtain ⟨Ly, Lz⟩ := earlier y z yz ne
  have z0 : 0 < z := by
    refine Nat.pos_of_ne_zero fun c => ne ?_
    rw [c, zero_mul, H.X_skew, H.X_row, neg_zero]
  have := Nat.le_of_dvd z0 Lz
  rcases prot with p | p
  · exact absurd Ly p
  · omega

/-- One half of a leg collapses to the partner at score `R`. -/
private theorem leg_half (H : ArrayFacts N m n (ent h.xM) X Y) {R s x c d : ℕ} (xR : x ≤ R)
    (only : NoOtherPartner X n R s x) (total : x * s + c + d = 2 * (R * s)) :
    ∑ q ∈ range (c + 1), X (x * s) q * Y (c - q) d
      = if (R - x) * s ≤ c then X (x * s) ((R - x) * s) * Y (c - (R - x) * s) d else 0 := by
  have mx : x * s + (R - x) * s = R * s := by rw [← add_mul, Nat.add_sub_cancel' xR]
  have off : ∀ q ∈ range (c + 1), q ≠ (R - x) * s → X (x * s) q * Y (c - q) d = 0 := by
    intro q hq ne
    rw [mem_range] at hq
    by_cases near : x * s + q + n ≤ 2 * (R * s)
    · by_cases z : X (x * s) q = 0
      · rw [z, zero_mul]
      · have := only q near z
        omega
    · rw [H.Y_below (c - q) d (by omega), mul_zero]
  split_ifs with c0
  · exact sum_eq_single_of_mem _ (mem_range.2 (by omega)) off
  · exact sum_eq_zero fun q hq => off q hq (by rw [mem_range] at hq; omega)

/-- **`eq:short-group` from the arrays.**  With `a i = A_{R-i}` and `b i = J_{R-i}`, at
`0 < i, j` with `i + j < R` and the three arguments `R - i`, `R - j`, `i + j` without other
partner. -/
theorem short_group_eq (H : ArrayFacts N m n (ent h.xM) X Y) {R s i j : ℕ} (RN : R * s ≤ N)
    (i0 : 0 < i) (j0 : 0 < j) (ij : i + j < R)
    (hi : NoOtherPartner X n R s (R - i)) (hj : NoOtherPartner X n R s (R - j))
    (hij : NoOtherPartner X n R s (i + j)) :
    let a : ℕ → HField := fun i => X ((R - i) * s) (i * s)
    let b : ℕ → HField := fun i => Y ((R - i) * s) (i * s)
    (a i + a j) * b (i + j) + (b i + b j) * a (i + j) = a i * b j + a j * b i := by
  intro a b
  have le : ∀ y, y ≤ R → y * s ≤ N := fun y yR => (Nat.mul_le_mul_right s yR).trans RN
  have units : (R - i) * s + (R - j) * s + (i + j) * s = 2 * (R * s) := by
    rw [← add_mul, ← add_mul, show R - i + (R - j) + (i + j) = 2 * R by omega, mul_assoc]
  have leg : ∀ x y z : ℕ, x + y + z = 2 * R → x ≤ R → y ≤ R → z ≤ R →
      NoOtherPartner X n R s x →
      legTerm X Y (x * s) (y * s) (z * s)
        = X (x * s) ((R - x) * s)
          * (Y ((R - z) * s) (z * s) + Y ((R - y) * s) (y * s)) := by
    intro x y z sum xR yR zR only
    have tot : x * s + y * s + z * s = 2 * (R * s) := by
      rw [← add_mul, ← add_mul, sum, mul_assoc]
    unfold legTerm
    rw [leg_half H xR only tot, leg_half H xR only (show x * s + z * s + y * s = _ by omega),
      ite_eq_left (Nat.mul_le_mul_right s (by omega : R - x ≤ y)),
      ite_eq_left (Nat.mul_le_mul_right s (by omega : R - x ≤ z)),
      ← Nat.sub_mul, ← Nat.sub_mul, show y - (R - x) = R - z by omega,
      show z - (R - x) = R - y by omega, mul_add]
  have eq := legTerm_sum H (le (R - i) (by omega)) (le (R - j) (by omega)) (le (i + j) ij.le)
  rw [leg _ _ _ (by omega) (by omega) (by omega) ij.le hi,
    leg _ _ _ (by omega) (by omega) ij.le (by omega) hj,
    leg _ _ _ (by omega) ij.le (by omega) (by omega) hij] at eq
  rw [show R - (R - i) = i by omega, show R - (R - j) = j by omega,
    show R - (i + j) = R - i - j from by omega] at eq
  have skewX : X ((i + j) * s) ((R - i - j) * s) = -a (i + j) := by
    simp only [a]
    rw [H.X_skew, show R - (i + j) = R - i - j by omega]
  have skewY : ∀ k, k < R → Y (k * s) ((R - k) * s) = -b k := fun k _ => by
    simp only [b]
    rw [H.Y_skew]
  have bij : Y ((R - i - j) * s) ((i + j) * s) = b (i + j) := by
    simp only [b]
    rw [show R - (i + j) = R - i - j by omega]
  have ai : X ((R - i) * s) (i * s) = a i := rfl
  have aj : X ((R - j) * s) (j * s) = a j := rfl
  rw [skewY i (by omega), skewY j (by omega), bij, skewX, ai, aj] at eq
  linear_combination eq

/-- **`A_y J_y = 0`** when `y`, `R - y` and `R` have no other partner: the triple `(R, y, R -
    y)`. -/
theorem short_disjoint (H : ArrayFacts N m n (ent h.xM) X Y) {R s y : ℕ}
    (RN : R * s ≤ N) (y0 : 0 < y) (yR : y < R) (hR : NoOtherPartner X n R s R)
    (hy : NoOtherPartner X n R s y) (hz : NoOtherPartner X n R s (R - y)) :
    X (y * s) ((R - y) * s) * Y (y * s) ((R - y) * s) = 0 := by
  have le : ∀ y, y ≤ R → y * s ≤ N := fun y yR => (Nat.mul_le_mul_right s yR).trans RN
  have split : y * s + (R - y) * s = R * s := by rw [← add_mul, Nat.add_sub_cancel' yR.le]
  have eq := legTerm_sum H (le R le_rfl) (le y yR.le) (le (R - y) (by omega))
  have zeroX : X (R * s) 0 = 0 := by rw [H.X_skew, H.X_row, neg_zero]
  have legR : legTerm X Y (R * s) (y * s) ((R - y) * s) = 0 := by
    unfold legTerm
    rw [leg_half H le_rfl hR (by omega), leg_half H le_rfl hR (by omega),
      Nat.sub_self, zero_mul, ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _), zeroX,
      zero_mul, zero_mul, add_zero]
  have legy : legTerm X Y (y * s) ((R - y) * s) (R * s)
      = X (y * s) ((R - y) * s) * (Y 0 (R * s) + Y (y * s) ((R - y) * s)) := by
    unfold legTerm
    rw [leg_half H yR.le hy (by omega), leg_half H yR.le hy (by omega), ite_eq_left le_rfl,
      ite_eq_left (by omega : (R - y) * s ≤ R * s), Nat.sub_self,
      show R * s - (R - y) * s = y * s by omega, mul_add]
  have legz : legTerm X Y ((R - y) * s) (R * s) (y * s)
      = X ((R - y) * s) (y * s) * (Y ((R - y) * s) (y * s) + Y 0 (R * s)) := by
    unfold legTerm
    have e : R - (R - y) = y := by omega
    rw [leg_half H (by omega) hz (by omega), leg_half H (by omega) hz (by omega), e,
      ite_eq_left (by omega : y * s ≤ R * s), ite_eq_left le_rfl, Nat.sub_self,
      show R * s - y * s = (R - y) * s by omega, mul_add]
  rw [legR, legy, legz, H.X_skew ((R - y) * s), H.Y_skew ((R - y) * s), zero_add] at eq
  have two : (2 : HField) * (X (y * s) ((R - y) * s) * Y (y * s) ((R - y) * s)) = 0 := by
    linear_combination eq
  exact (mul_eq_zero.1 two).resolve_left two_ne_zero

/-- **The hypotheses of the cycle from the arrays.**  `eq:short-group` and the disjointness are
derived; the first nonzero `b w`, the pivot `a 1 ≠ 0` and the earlier repetition of `J` stay. -/
theorem shortGroup_of_arrays (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s L w : ℕ} (RN : R * s ≤ N) (L0 : 0 < L) (large : 3 * L + 1 ≤ R)
    (only : ∀ y, 0 < y → y ≤ R → Protected L R y → NoOtherPartner X n R s y)
    (w_pos : 0 < w) (w_lt : w < L) (b_w : Y ((R - w) * s) (w * s) ≠ 0)
    (first : ∀ i, 0 < i → i < w → Y ((R - i) * s) (i * s) = 0)
    (a_one : X ((R - 1) * s) (1 * s) ≠ 0)
    (rep : ∀ i, 0 < i → i + L < R → (L ∣ R → ¬L ∣ i) →
      Y ((R - (i + L)) * s) ((i + L) * s) = Y ((R - i) * s) (i * s)) :
    ShortGroup L R w (fun i => X ((R - i) * s) (i * s)) (fun i => Y ((R - i) * s) (i * s)) := by
  have prot : ∀ i, 0 < i → i < R → (¬L ∣ R - i ∨ i < L) → Protected L R (R - i) :=
    fun i _ _ h => h.imp id fun _ => by omega
  refine ⟨large, w_pos, w_lt, b_w, first, a_one, ?_, ?_, ?_, rep⟩
  · intro i j i0 j0 ij hi hj hij
    exact short_group_eq H RN i0 j0 ij
      (only _ (by omega) (by omega) (prot i i0 (by omega) hi))
      (only _ (by omega) (by omega) (prot j j0 (by omega) hj))
      (only _ (by omega) ij.le hij)
  · intro i i0 iR hi hi'
    have d := short_disjoint H RN (y := R - i) (by omega) (by omega)
      (only R (by omega) le_rfl (Or.inr (by omega)))
      (only _ (by omega) (by omega) (prot i i0 iR hi))
      (by rw [show R - (R - i) = i by omega]; exact only i i0 iR.le hi')
    rwa [show R - (R - i) = i by omega] at d
  · intro i _ iR
    change Y ((R - (R - i)) * s) ((R - i) * s) = -Y ((R - i) * s) (i * s)
    rw [show R - (R - i) = i by omega, H.Y_skew]

end SkewExistenceAyb.Cutoffs
