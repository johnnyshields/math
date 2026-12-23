/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.PrivateCost

/-!
# The reduced bracket equation, second case of `eq:private-square`

`reduced_row2`: with `T > 0`, `f = e(T - 1)`, `T < f`, `2 f ≤ m` and `b ≥ 2m - 2`, the bracket
equation summed over `t ≥ -T` holds on every private row `i = C + j + l ≤ b`, `j, l < m`.  The outputs
`k > b` vanish by the joint period `f` of the levels `v ≤ T - 1`: their columns lie at least `f - 1`
above the row.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators PowerSeries SkewGluing

variable {p : ℕ}

theorem reduced_row2 (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g m T b f : ℕ}
    (hL : LeastJoint g m T P) (hT : 1 ≤ T) (hf0 : 0 < f) (hgf : g ∣ f)
    (hJf : PrivJoint g f P ((T : ℤ) - 1)) (hTf : T < f) (h2f : 2 * f ≤ m)
    (hpos : Positioned P Q g b) (hbr : BracketData P Q g b) (hb : 2 * m - 2 ≤ b) {C : ℤ}
    (hC : C ≤ T) (hIH : CostIH P Q g m T b C) {j l : ℕ} (hj : j < m) (hl : l < m) {i : ℕ}
    (hi : (i : ℤ) = C + j + l) (hig : ¬ g ∣ i) (hib : i ≤ b) : ReducedRow P Q g b T C j l i := by
  have hn : 1 - (f : ℤ) ≤ (T : ℤ) - 1 := by omega
  have hbj : i + f ≤ j + b + 2 := by omega
  have hbl : i + f ≤ l + b + 2 := by omega
  have hsum : ∑ k ∈ (Finset.range (b + 1)).filter (fun k => g ∣ k),
      (lamEnt P Q k j * brk P i k l + lamEnt P Q k l * brk P i k j) = 0 := by
    exact bracket_restricted hp j l hpos hgf hf0 hJf hn hib hig hbj hbl (hbr j l i hib hig)
  unfold ReducedRow
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_filter.1 hk
  have hkb : k ≤ b := by have := Finset.mem_range.1 hk'.1; omega
  have hgk : g ∣ k := hk'.2
  have h1 : (if (j : ℤ) + C ≤ k + T then lamEnt P Q k j * brk P i k l else 0) =
      lamEnt P Q k j * brk P i k l := by
    split_ifs with h
    · rfl
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [brk_zero_left, mul_zero]
      · rw [lam_zero_of_small hL hC hIH hgk hk0 hkb hj (by omega), zero_mul]
  have h2 : (if (l : ℤ) + C ≤ k + T then lamEnt P Q k l * brk P i k j else 0) =
      lamEnt P Q k l * brk P i k j := by
    split_ifs with h
    · rfl
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [brk_zero_left, mul_zero]
      · rw [lam_zero_of_small hL hC hIH hgk hk0 hkb hl (by omega), zero_mul]
  rw [h1, h2]

end SkewRestorationClock.Compensation
