/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Periods.ShortReturn
import SkewExistenceAyb.FullDiagonal.Nested
import SkewExistenceAyb.Clocks.CenterLists
import SkewExistenceAyb.Reach.Alignment

/-!
# Individual gauges at grid part zero

The low calculation of `subsec:cell-gauges`. Below the excess of a genuine matched item, its
raw logarithmic difference is the parent's raw difference. At a private row the last term
cannot see the new paired coefficient, and the rectangle then detects the first new gauge
coefficient against the earlier activation. Both ends are advanced at the same order.
-/

namespace SkewExistenceAyb.ShortReturn

open Finset PowerSeries SkewGluing SkewRestorationClock.Words
open SkewExistenceAyb.FullDiagonal

variable {F G P Q : Diagram} {N a l b c ε L : ℕ} {Φ : ℕ → ℤ → HField}
variable {h : Coequal F G N} {φ : PowerSeries HField}

/-- The physical price comparisons at grid part zero. Both arguments move together by the
actual opening margin; only a private output is used, never a simultaneous grid pair. -/
structure ZeroPrices (h : Coequal F G N) (b c L : ℕ) : Prop where
  reach : h.ReachLE c
  grid : b ∣ L
  lead : ∀ i, diagList (ent h.xM) (N - c) i ≠ 0 → L ∣ i
  shift : ∀ a i j, b ∣ a → ¬ b ∣ i → 0 < i → i + a ≤ N → 0 < j → j + a < N →
    j ≤ i + c → i + c - j < b →
    ent h.xM (a + i) (N - (a + j)) = ent h.xM i (N - j)

private theorem ZeroPrices.turn (H : ZeroPrices h b c L) : ZeroPrices h.rot b c L := by
  refine ⟨Coequal.reachLE_rot H.reach, H.grid, ?_, ?_⟩
  · intro i ne
    unfold diagList at ne
    split_ifs at ne with hi
    · rw [h.ent_rot, neg_ne_zero] at ne
      exact H.lead i (by simpa only [diagList, ite_eq_left hi] using ne)
    · contradiction
  · intro a i j ab ib i0 iN j0 jN hi d
    rw [h.ent_rot, h.ent_rot, H.shift a i j ab ib i0 iN j0 jN hi d]

/-- The fitted live profiles and earlier axes give the actual prices, after substituting
back in the whole physical upper triangle. -/
theorem ZeroGridLive.prices (X : ZeroGridLive h φ b c ε L Φ) (cN : c ≤ N) (Ln : L ∣ N - c)
    (cL : c < L) (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0) : ZeroPrices h b c L := by
  have width := X.width
  have cb := X.pitch
  have oldzero : ∀ i j, i ≤ N → j ≤ N → N - c < i + j → i + j < N - ε →
      substXY φ (ent h.xM) i j = 0 := by
    intro i j iN jN lo hi
    by_contra ne
    obtain ⟨iL, jL⟩ := X.old i j iN jN hi ne
    exact (not_le_of_gt (show i + j - (N - c) < L by omega))
      (Nat.le_of_dvd (by omega) (Nat.dvd_sub (dvd_add iL jL) Ln))
  refine ⟨X.below, X.grid, ?_, ?_⟩
  · intro i ne
    unfold diagList at ne
    split_ifs at ne with hi
    · refine (X.old i (N - c - i) (by omega) (by omega) (by omega) ?_).1
      rwa [physical_triangle X.below cN cb h₀ h₁ flat (by omega)]
    · contradiction
  · intro a i j ab ib i0 iN j0 jN ji gap
    rw [← physical_window_entries X.below h₀ h₁ flat (by omega) (by omega) (by omega),
      ← physical_window_entries X.below h₀ h₁ flat (by omega) (by omega) (by omega)]
    have ib' : ¬ b ∣ a + i := fun d => ib ((Nat.dvd_add_right ab).mp d)
    by_cases neg : i + ε < j
    · rcases lt_or_eq_of_le ji with ht | ht
      · rw [oldzero _ _ (by omega) (by omega) (by omega) (by omega),
          oldzero _ _ (by omega) (by omega) (by omega) (by omega)]
      · have z : ∀ r s, r ≤ N → s ≤ N → r + s = N - c → ¬ b ∣ r →
            substXY φ (ent h.xM) r s = 0 := by
          intro r s rN sN rs off
          by_contra ne
          exact off (X.grid.trans (X.old _ _ rN sN (by omega) ne).1)
        rw [z _ _ (by omega) (by omega) (by omega) ib', z _ _ (by omega) (by omega) (by omega) ib]
    · rw [X.lists (a + i) (a + j) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) ib', X.lists i j (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) ib, show a + i + ε - (a + j) = i + ε - j by omega]
      obtain ⟨k, hk⟩ := ab
      rw [Nat.cast_add, hk, Nat.cast_mul, mul_comm (b : ℤ), add_comm ((k : ℤ) * b)]
      exact (X.periodic _).int_mul k i

private theorem Matched.raw_price (M : Matched (D := P) (D' := Q) h a l) (H : h.ReachLE c)
    {x s : ℕ} (x0 : 0 < x) (xl : x + c < l) (s0 : 0 < s) (sl : s ≤ l) :
    ent M.coequal.dQ x s = ent h.dQ x s := by
  have aN := M.lt_top
  let u : ℕ+ := ⟨s, s0⟩
  change ent M.coequal.dQ x (u : ℕ) = ent h.dQ x (u : ℕ)
  rw [M.coequal.ent_dQ (by omega) u sl, h.ent_dQ (by omega) u (by change s ≤ N; omega)]
  exact M.reach_raw H x0 xl u

private theorem raw_bound {h : Coequal F G N} (H : h.ReachLE c) (cN : c ≤ N)
    {x s : ℕ} (xN : x ≤ N) (hs : x + c < s) : ent h.dQ x s = 0 := by
  by_cases hN : s ≤ N
  · let u : ℕ+ := ⟨s, by omega⟩
    change ent h.dQ x (u : ℕ) = 0
    rw [h.ent_dQ xN u hN]
    exact h.reach_bound H u hN xN (by change x + (N - (N - c)) < s; omega)
  · unfold ent
    rw [dite_eq_right (by omega)]

private theorem raw_lead {h : Coequal F G N} (H : h.ReachLE c) (cN : c ≤ N)
    {x : ℕ} (last : x + c ≤ N) (pos : 0 < x + c) :
    ent h.dQ x (x + c) = diagList (ent h.xM) (N - c) x := by
  let u : ℕ+ := ⟨x + c, pos⟩
  change ent h.dQ x (u : ℕ) = _
  rw [h.ent_dQ (by omega) u last]
  exact h.reach_eq (by omega) H u (by omega) (by change x + c = x + (N - (N - c)); omega)

private theorem ccoeff_nu (M : Matched (D := P) (D' := Q) h a l) :
    coeff 0 (M.left.nu h.left) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).1]

private theorem ccoeff_mu (M : Matched (D := P) (D' := Q) h a l) :
    coeff 0 (M.left.mu h.left) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).2]

/-- Paid individual gauges identify the paired compensator below their common order. -/
theorem matched_paired_low (M : Matched (D := P) (D' := Q) h a l) {j : ℕ} (j0 : 0 < j)
    (left : ∀ k, 0 < k → k < j → coeff k (M.left.nu h.left) = 0)
    (right : ∀ k, 0 < k → k < j → coeff k (M.left.mu h.left) = 0) :
    Agree (j - 1) (wS M.left.connected) (wS h.left) := by
  have id : wS M.left.connected = (M.left.nu h.left * M.left.mu h.left) * wS h.left := by
    unfold ItemOf.nu ItemOf.mu wS
    calc
      _ = (uS M.left.connected * uS (isConnectedSkew_rotate M.left.connected)) *
          (((uS h.left)⁻¹ * uS h.left) *
            ((uS (isConnectedSkew_rotate h.left))⁻¹ * uS (isConnectedSkew_rotate h.left))) := by
        rw [PowerSeries.inv_mul_cancel _ (constantCoeff_uS h.left),
          PowerSeries.inv_mul_cancel _ (constantCoeff_uS (isConnectedSkew_rotate h.left)),
          one_mul, mul_one]
      _ = _ := by ring
  have cν : Agree (j - 1) (M.left.nu h.left) 1 := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · simpa using ccoeff_nu M
    · rw [left k k0 (by omega), coeff_one, ite_eq_right k0.ne']
  have cμ : Agree (j - 1) (M.left.mu h.left) 1 := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · simpa using ccoeff_mu M
    · rw [right k k0 (by omega), coeff_one, ite_eq_right k0.ne']
  intro k hk
  rw [id]
  simpa only [one_mul] using ((cν.mul cμ).mul (fun _ _ => rfl : Agree (j - 1) (wS h.left) _)) k hk

private theorem Matched.private_price (M : Matched (D := P) (D' := Q) h a l)
    (H : ZeroPrices h b c L) {x y j : ℕ} (x0 : 0 < x) (y0 : 0 < y)
    (xl : x + c < l) (xy : y + j = x + c) (j0 : 0 < j) (xb : ¬ b ∣ x)
    (left : ∀ k, 0 < k → k < j → coeff k (M.left.nu h.left) = 0)
    (right : ∀ k, 0 < k → k < j → coeff k (M.left.mu h.left) = 0) :
    ent M.coequal.xM x (l - y) = ent h.xM x (N - y) := by
  have room := M.lt_top
  have raw0 : ent h.dQ x (x + c) = 0 := by
    rw [raw_lead H.reach (by omega) (by omega) (by omega)]
    by_contra ne
    exact xb (H.grid.trans (H.lead x ne))
  have low := (matched_paired_low M j0 left right).inv
    (constantCoeff_wS M.left.connected) (constantCoeff_wS h.left)
  rw [Clocks.CenterLists.entry_formula M.coequal (i := x) (j := y) (g := j) (by omega) (by omega)
      (fun k hk => raw_bound (M.reach_interior H.reach) (by omega) (by omega) (by omega)),
    Clocks.CenterLists.entry_formula h (i := x) (j := y) (g := j) (by omega) (by omega)
      (fun k hk => raw_bound H.reach (by omega) (by omega) (by omega))]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [Matched.raw_price M H.reach x0 xl (by omega) (by omega)]
  rcases eq_or_lt_of_le (show k ≤ j by omega) with rfl | kj
  · rw [xy, raw0, zero_mul, zero_mul]
  · rw [low k (by omega)]

private theorem Matched.window_block (M : Matched (D := P) (D' := Q) h a l) (H : h.ReachLE c)
    {x y : ℕ} (xl : x + c < l) (yl : y ≤ l - c) :
    ent h.xM (a + x) (N - (a + l - y))
      = (∑ p ∈ range (x + 1), ∑ q ∈ range (y + 1),
          coeff (x - p) (M.left.nu h.left) * coeff (y - q) (M.left.mu h.left)
            * ent M.coequal.xM p q)
        + if y = l - c then
            coeff x (M.left.nu h.left) * ent h.xM a (N - (a + c)) else 0 := by
  rw [xM_local M (by omega) (by omega)]
  congr 1
  let k := l - c
  have edge : ent h.xM a (N - (a + c)) =
      -((coeff k (M.right.mu h.right) - coeff k (M.left.mu h.left)) *
        (chi M.left.connected)⁻¹) := by
    have e : a + l - k = a + c := by dsimp [k]; omega
    rw [← e, h.ent_xM, M.left.opening_row h.left h.span_left (by omega),
      M.right.opening_row h.right h.span_right (by omega), M.chi_eq]
    ring
  have term : ∀ p ∈ range (x + 1), ∀ q ∈ range (y + 1),
      (coeff (x - p) (M.right.nu h.right) * coeff (y - q) (M.right.mu h.right) -
        coeff (x - p) (M.left.nu h.left) * coeff (y - q) (M.left.mu h.left)) *
        (ent (cM M.right.connected M.right.span_eq) p q -
          if p = 0 ∧ q = 0 then (chi M.left.connected)⁻¹ else 0)
      = if p = 0 ∧ q = 0 ∧ y = k then
          coeff x (M.left.nu h.left) * ent h.xM a (N - (a + c)) else 0 := by
    intro p hp q hq
    rw [mem_range] at hp hq
    rw [← M.reach_nu H (x - p) (by omega)]
    by_cases low : y - q < k
    · rw [← M.reach_mu H (y - q) (by dsimp [k] at low; omega), sub_self, zero_mul,
        ite_eq_right (by rintro ⟨-, rfl, rfl⟩; omega)]
    · have e : q = 0 ∧ y = k := by dsimp [k] at *; omega
      obtain ⟨rfl, rfl⟩ := e
      rw [Nat.sub_zero, ent_cM_col_zero]
      by_cases p0 : p = 0
      · simp only [p0, Nat.sub_zero, true_and, ite_true, edge]
        ring
      · simp [p0]
  rw [sum_congr rfl (fun p hp => sum_congr rfl (term p hp)),
    sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp [k]
    · intro q _ neq
      simp [neq]
  · intro p _ nep
    simp [nep]

private theorem Matched.leading_off (M : Matched (D := P) (D' := Q) h a l)
    (H : ZeroPrices h b c L) {x : ℕ} (x0 : 0 < x) (xl : x + c < l) (xb : ¬ b ∣ x) :
    ent M.coequal.xM x (l - (x + c)) = 0 := by
  have room := M.lt_top
  have amb := raw_lead H.reach (by omega) (x := x) (by omega) (by omega)
  have intr := raw_lead (M.reach_interior H.reach) (by omega) (x := x) (by omega) (by omega)
  rw [Matched.raw_price M H.reach x0 xl (s := x + c) (by omega) (by omega), amb] at intr
  have z : diagList (ent h.xM) (N - c) x = 0 := by
    by_contra ne
    exact xb (H.grid.trans (H.lead x ne))
  rwa [z, diagList, ite_eq_left (by omega : x ≤ l - c),
    show l - c - x = l - (x + c) by omega, eq_comm] at intr

private theorem Matched.convolution_price (M : Matched (D := P) (D' := Q) h a l)
    (H : ZeroPrices h b c L) {i j : ℕ} (j0 : 0 < j) (room : i + j + c < l)
    (off : ¬ b ∣ i + j)
    (left : ∀ k, 0 < k → k < j → coeff k (M.left.nu h.left) = 0)
    (right : ∀ k, 0 < k → k < j → coeff k (M.left.mu h.left) = 0) :
    (∑ p ∈ range (i + j + 1), ∑ q ∈ range (l - (i + c) + 1),
      coeff (i + j - p) (M.left.nu h.left) *
        coeff (l - (i + c) - q) (M.left.mu h.left) * ent M.coequal.xM p q)
      = ent M.coequal.xM (i + j) (l - (i + c)) +
          coeff j (M.left.nu h.left) * ent M.coequal.xM i (l - (i + c)) := by
  let x := i + j
  let y := l - (i + c)
  have low := M.reach_interior H.reach
  have inner : ∀ p ∈ range (x + 1),
      (∑ q ∈ range (y + 1), coeff (x - p) (M.left.nu h.left) *
          coeff (y - q) (M.left.mu h.left) * ent M.coequal.xM p q)
        = coeff (x - p) (M.left.nu h.left) * ent M.coequal.xM p y := by
    intro p hp
    rw [mem_range] at hp
    rw [sum_eq_single_of_mem y (mem_range.mpr (by omega)), Nat.sub_self, ccoeff_mu M, mul_one]
    intro q hq neq
    rw [mem_range] at hq
    by_cases reach : p + q < l - c
    · rw [low p q (by dsimp [x] at hp; omega) (by dsimp [y] at hq; omega) reach, mul_zero]
    by_cases small : y - q < j
    · rw [right _ (by omega) small, mul_zero, zero_mul]
    have eq : p = x ∧ q = l - (x + c) := by dsimp [x, y] at *; omega
    rw [eq.1, eq.2, Matched.leading_off M H (x := i + j) (by omega) room off, mul_zero]
  change (∑ p ∈ range (x + 1), ∑ q ∈ range (y + 1), _) = _
  rw [sum_congr rfl inner]
  have term : ∀ p ∈ range (x + 1), coeff (x - p) (M.left.nu h.left) * ent M.coequal.xM p y
      = (if p = x then ent M.coequal.xM x y else 0)
        + if p = i then coeff j (M.left.nu h.left) * ent M.coequal.xM i y else 0 := by
    intro p hp
    rw [mem_range] at hp
    rcases eq_or_ne p x with pxe | px
    · rw [pxe, ite_eq_left rfl, ite_eq_right (show x ≠ i by dsimp [x]; omega),
        Nat.sub_self, ccoeff_nu M, one_mul, add_zero]
    rcases eq_or_ne p i with pie | pi
    · rw [ite_eq_right px, pie, ite_eq_left rfl, zero_add, show x - i = j by dsimp [x]; omega]
    rw [ite_eq_right px, ite_eq_right pi, add_zero]
    by_cases pi' : p < i
    · rw [low p y (by dsimp [x] at hp; omega) (by dsimp [y]; omega)
          (by dsimp [y]; omega), mul_zero]
    · rw [left _ (by omega) (by dsimp [x] at hp px ⊢; omega), zero_mul]
  rw [sum_congr rfl term, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    ite_eq_left (mem_range.mpr (by omega)), ite_eq_left (mem_range.mpr (by dsimp [x]; omega))]

/-- The actual price at `i + j` determines the first unknown near multiplier. At an interior
activation the coefficient multiplies its genuine intrinsic value; at an entering edge it
multiplies the difference of the two borders. -/
private theorem Matched.near_step (M : Matched (D := P) (D' := Q) h a l)
    (H : ZeroPrices h b c L) (ab : b ∣ a) (c0 : 0 < c)
    {i j : ℕ} (j0 : 0 < j) (jb : j < b) (room : i + j + c < l) (ib : b ∣ i)
    (active : diagList (ent h.xM) (N - c) (a + i) ≠ 0)
    (left : ∀ k, 0 < k → k < j → coeff k (M.left.nu h.left) = 0)
    (right : ∀ k, 0 < k → k < j → coeff k (M.left.mu h.left) = 0) :
    coeff j (M.left.nu h.left) = 0 := by
  have alN := M.lt_top
  have off : ¬ b ∣ i + j := fun d =>
    (not_le_of_gt jb) (Nat.le_of_dvd j0 ((Nat.dvd_add_right ib).1 d))
  have shifted := H.shift a (i + j) (i + c) ab off (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have actual := Matched.window_block M H.reach (x := i + j) (y := l - (i + c))
    (by omega) (by omega)
  rw [show a + l - (l - (i + c)) = a + (i + c) by omega, shifted,
    Matched.convolution_price M H j0 room off left right,
    Matched.private_price M H (x := i + j) (y := i + c) (by omega) (by omega) (by omega)
      (by omega) j0 off left right] at actual
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · have row0 : ent M.coequal.xM 0 (l - c) = 0 := by
      rw [M.coequal.ent_xM, ent_cM_row_zero, ent_cM_row_zero, sub_zero]
    simp only [zero_add, row0, mul_zero, add_zero, ite_true] at actual
    have ne : ent h.xM a (N - (a + c)) ≠ 0 := by
      simpa only [Nat.add_zero, diagList, ite_eq_left (show a ≤ N - c by omega),
        show N - c - a = N - (a + c) by omega] using active
    exact (mul_eq_zero.mp (show coeff j (M.left.nu h.left) * ent h.xM a (N - (a + c)) = 0 by
      linear_combination -actual)).resolve_right ne
  · rw [ite_eq_right (by omega : l - (i + c) ≠ l - c), add_zero, ← sub_eq_zero] at actual
    have eq := (h.active_interior M (m := N - c) (H := c) (by omega) H.reach (by omega)).2
      i i0 (by omega)
    have nz : ent M.coequal.xM i (l - (i + c)) ≠ 0 := by
      have q := raw_lead (M.reach_interior H.reach) (by omega) (x := i) (by omega) (by omega)
      rw [Matched.raw_price M H.reach i0 (by omega) (by omega) (by omega),
        raw_lead H.reach (by omega) (x := i) (by omega) (by omega)] at q
      rw [eq, q, diagList, ite_eq_left (show i ≤ l - c by omega),
        show l - c - i = l - (i + c) by omega] at active
      exact active
    apply (mul_eq_zero.mp _).resolve_right nz
    linear_combination -actual

/-- Both physical low gauges on a genuine matched earlier-active item, on both words. Each
conjugation uses its own raw inputs and the two inductions at opposite ends advance together. -/
theorem matched_zero_grid_gauges (M : Matched (D := P) (D' := Q) h a l)
    (H : ZeroPrices h b c L) (c0 : 0 < c)
    (aL : L ∣ a) (zL : L ∣ N - (a + l)) (kL : L ∣ l - c) (cl : c < l)
    {x : ℕ} (ax : a ≤ x) (xe : x + c ≤ a + l)
    (active : diagList (ent h.xM) (N - c) x ≠ 0) :
    ∀ j, 0 < j → j < b →
      coeff j (M.left.nu h.left) = 0 ∧ coeff j (M.left.mu h.left) = 0 ∧
      coeff j (M.right.nu h.right) = 0 ∧ coeff j (M.right.mu h.right) = 0 := by
  have alN := M.lt_top
  have hbL := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos kL (by omega)) H.grid
  have bk := hbL.trans (Nat.le_of_dvd (by omega) kL)
  have select : ∀ {F G P Q : Diagram} {a x : ℕ} {h : Coequal F G N}
      (M : Matched (D := P) (D' := Q) h a l) (H : ZeroPrices h b c L),
      L ∣ a → a ≤ x → x + c ≤ a + l → diagList (ent h.xM) (N - c) x ≠ 0 →
      ∃ i, i < l - c ∧ L ∣ i ∧ diagList (ent h.xM) (N - c) (a + i) ≠ 0 := by
    intro F G P Q a x h M H aL ax xe ne
    have alN := M.lt_top
    by_cases edge : x = a + (l - c)
    · have ends := (h.active_interior M (m := N - c) (H := c) (by omega) H.reach cl).1
      rw [edge, ends, neg_ne_zero] at ne
      exact ⟨0, by omega, dvd_zero _, by simpa using ne⟩
    · refine ⟨x - a, by omega, Nat.dvd_sub (H.lead x ne) aL, ?_⟩
      rwa [Nat.add_sub_of_le ax]
  obtain ⟨i, ik, iL, ia⟩ := select M H aL ax xe active
  have activeR : diagList (ent h.rot.xM) (N - c) (N - c - x) ≠ 0 := by
    have xm : x ≤ N - c := by omega
    simp only [diagList, ite_eq_left, Nat.sub_le, h.ent_rot, neg_ne_zero]
    rw [show N - c - (N - c - x) = x by omega, h.ent_skew, neg_ne_zero]
    simpa only [diagList, ite_eq_left xm] using active
  obtain ⟨u, uk, uL, uz⟩ := select M.turn H.turn zL (by omega) (by omega) activeR
  have step : ∀ j, 0 < j → j < b → coeff j (M.left.nu h.left) = 0 ∧
      coeff j (M.left.mu h.left) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro j0 jb
      have id := Nat.le_of_dvd (show 0 < l - c - i by omega) (Nat.dvd_sub kL iL)
      have ud := Nat.le_of_dvd (show 0 < l - c - u by omega) (Nat.dvd_sub kL uL)
      refine ⟨Matched.near_step M H (H.grid.trans aL) c0 j0 jb (by omega) (H.grid.trans iL) ia
        (fun k k0 kj => (ih k kj k0 (by omega)).1) (fun k k0 kj => (ih k kj k0 (by omega)).2), ?_⟩
      have q := Matched.near_step M.turn H.turn (H.grid.trans zL) c0 j0 jb (by omega)
        (H.grid.trans uL) uz (fun k k0 kj => (ih k kj k0 (by omega)).2)
        (fun k k0 kj => ?_)
      · exact q
      · change coeff k (uS (isConnectedSkew_rotate (isConnectedSkew_rotate M.left.connected)) *
          (uS (isConnectedSkew_rotate (isConnectedSkew_rotate h.left)))⁻¹) = 0
        rw [rotate_rotate_uS, rotate_rotate_uS]
        exact (ih k kj k0 (by omega)).1
  intro j j0 jb
  obtain ⟨gν, gμ⟩ := step j j0 jb
  exact ⟨gν, gμ, (M.reach_nu H.reach j (by omega)).symm.trans gν,
    (M.reach_mu H.reach j (by omega)).symm.trans gμ⟩

/-- With the two low gauges paid, a relative row strictly before the last head of the child
carries the parent's compensated difference at the same positive input, through the fitted
costs. Here the raw rows agree before compensation, and every multiplier used is below `b`. -/
theorem matched_prefix_price (M : Matched (D := P) (D' := Q) h a l) (H : h.ReachLE c)
    (b0 : 0 < b)
    (near : ∀ k, 0 < k → k < b → coeff k (M.left.nu h.left) = 0)
    (far : ∀ k, 0 < k → k < b → coeff k (M.left.mu h.left) = 0)
    {i j : ℕ} (i0 : 0 < i) (j0 : 0 < j) (il : i + c < l) (jl : j ≤ l)
    (cost : i + c - j < b) :
    ent M.coequal.xM i (l - j) = ent h.xM i (N - j) := by
  have room := M.lt_top
  by_cases beyond : i + c < j
  · rw [(M.reach_interior H).entry beyond jl, H.entry beyond (by omega)]
  let g := i + c - j
  have e : j + g = i + c := by dsimp [g]; omega
  have low := (matched_paired_low M b0 near far).inv
    (constantCoeff_wS M.left.connected) (constantCoeff_wS h.left)
  rw [Clocks.CenterLists.entry_formula M.coequal (i := i) (j := j) (g := g) (by omega) jl
      (fun k hk => raw_bound (M.reach_interior H) (by omega) (by omega) (by omega)),
    Clocks.CenterLists.entry_formula h (i := i) (j := j) (g := g) (by omega) (by omega)
      (fun k hk => raw_bound H (by omega) (by omega) (by omega))]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [Matched.raw_price M H i0 il (by omega) (by omega), low k (by omega)]

/-- The child inherits the physical older axes through the start of the live pulse.
Either the output is strictly before its last head or the reflected output is; the margins of
the actual matched item supply the change of column origin. -/
theorem matched_child_older_axes (M : Matched (D := P) (D' := Q) h a l)
    (X : ZeroGridLive h φ b c ε L Φ) (margins : L ∣ N - l) (wide : b + c ≤ l)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    (near : ∀ k, 0 < k → k < b → coeff k (M.left.nu h.left) = 0)
    (far : ∀ k, 0 < k → k < b → coeff k (M.left.mu h.left) = 0) :
    ∀ i s, i + s < l - ε → ent M.coequal.xM i s ≠ 0 → L ∣ i ∧ L ∣ s := by
  have room := M.lt_top
  have cb := X.pitch
  have width := X.width
  have forward : ∀ i s, i + s < l - ε → i < l - c → ent M.coequal.xM i s ≠ 0 → L ∣ i ∧ L ∣ s := by
    intro i s lt ik nz
    have i0 : 0 < i := by
      by_contra no
      have eq : i = 0 := by omega
      apply nz
      rw [eq, ent_of_lt _ (Nat.succ_pos l) (by omega)]
      exact M.coequal.xM_zero_row _
    have eq := matched_prefix_price M X.below (by omega) near far
      (i := i) (j := l - s) i0 (by omega) (by omega) (by omega) (by omega)
    rw [show l - (l - s) = s by omega, show N - (l - s) = N - l + s by omega] at eq
    have H := X.old i (N - l + s) (by omega) (by omega) (by omega) (by
      rwa [physical_triangle X.below (by omega) cb h₀ h₁ flat (by omega), ← eq])
    exact ⟨H.1, (Nat.dvd_add_right margins).1 H.2⟩
  intro i s lt nz
  rcases lt_or_ge i (l - c) with ik | ik
  · exact forward i s lt ik nz
  have sk : s < l - c := by omega
  have opp : ent M.coequal.xM s i ≠ 0 := by
    rw [M.coequal.ent_skew]
    exact neg_ne_zero.mpr nz
  exact (forward s i (by omega) sk opp).symm

/-- There is no older contribution at the fixed direction in `eq:exterior-arms`,
on the fitted range for positive phase at grid part zero. The potential mate is either an
axis or a positive integer below `L`. -/
theorem ZeroGridLive.fixed_direction (X : ZeroGridLive h φ b c ε L Φ) (bL : b ≤ L)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    {s i : ℕ} (sN : s ≤ N) (smax : s ≤ b + ε) (old : i + (N - s) < N - ε) :
    ent h.xM i (N - s) = 0 := by
  by_contra ne
  have iN : i ≤ N := by omega
  have i0 : 0 < i := by
    by_contra no
    have z : i = 0 := by omega
    refine ne ?_
    rw [z, ent_of_lt _ (Nat.succ_pos N) (by omega)]
    exact h.xM_zero_row _
  have width := X.width
  have cb := X.pitch
  have iL := (X.old i (N - s) iN (by omega) old (by
    rwa [physical_window_entries X.below h₀ h₁ flat iN (by omega) (by omega)])).1
  exact (not_le_of_gt (show i < L by omega)) (Nat.le_of_dvd i0 iL)

/-- The exit data of a genuine shorter matched child with paid individual gauges. The prefix
mask and the turned prefix mask both agree with the corresponding ambient reference. -/
structure ChildEndMasks (A P : Diagram) (b : ℕ) : Prop where
  initial : Caps.labels P 0 (b - 1) = Caps.labels A 0 (b - 1)
  final : Caps.labels (rotate P) 0 (b - 1) = Caps.labels (rotate A) 0 (b - 1)

private theorem inputs_of_gauge {A D : Diagram} (hA : IsConnectedSkew A) (hD : IsConnectedSkew D)
    (unit : ∀ k, 0 < k → k < b → coeff k (uS hD * (uS hA)⁻¹) = 0) :
    ∀ k < b, uA hD k = uA hA k := by
  have e : uS hD - uS hA = (uS hD * (uS hA)⁻¹ - 1) * uS hA := by
    rw [sub_mul, one_mul, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS hA), mul_one]
  have dv : (PowerSeries.X : PowerSeries HField) ^ b ∣ uS hD - uS hA := by
    rw [e]
    refine (PowerSeries.X_pow_dvd_iff.mpr fun k kb => ?_).mul_right _
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · simp only [coeff_zero_eq_constantCoeff_apply, map_sub, map_mul, constantCoeff_inv,
        Coefficient.constantCoeff_uS_one, inv_one, mul_one, map_one, sub_self]
    · rw [map_sub, unit k k0 kb, coeff_one, ite_eq_right k0.ne', sub_zero]
  intro k kb
  have eq := PowerSeries.X_pow_dvd_iff.mp dv k kb
  rwa [map_sub, sub_eq_zero, uS, uS, coeff_mk, coeff_mk] at eq

/-- Low gauges identify the child's two actual end masks with those of the ambient word. -/
theorem child_end_masks {A D : Diagram} {p : ℕ} (hA : IsConnectedSkew A) (I : ItemOf A p l D)
    (b0 : 0 < b) (bl : b ≤ l)
    (near : ∀ k, 0 < k → k < b → coeff k (I.nu hA) = 0)
    (far : ∀ k, 0 < k → k < b → coeff k (I.mu hA) = 0) : ChildEndMasks A D b := by
  have top := I.lt_span
  exact ⟨Caps.labels_of_uA_eq I.connected hA (by rw [I.span_eq]; omega) (by omega)
    (fun k hk => inputs_of_gauge hA I.connected near k (by have := I.one_le; omega)),
    Caps.labels_of_uA_eq (isConnectedSkew_rotate I.connected) (isConnectedSkew_rotate hA)
      (by rw [span_rotate, I.span_eq]; omega) (by rw [span_rotate]; omega)
      (fun k hk => inputs_of_gauge (isConnectedSkew_rotate hA) (isConnectedSkew_rotate I.connected)
        far k (by have := I.one_le; omega))⟩

/-- A matched earlier-active cover from the actual `t = b`, `H = 0` short return carries the
ambient end masks on both headings, and its individual near and far gauges have been paid. -/
theorem matched_child_at_pitch (W : WindowData) (Y : DirectLayer W.pair W.b W.b W.ρ φ)
    (X : ZeroGridLive W.pair.turn φ W.b W.ρ ε L Φ) {P Q : Diagram} {x a l : ℕ}
    (active : diagList (ent W.pair.turn.xM) (W.N - W.ρ) x ≠ 0)
    (M : Matched (D := P) (D' := Q) W.pair.turn a l)
    (aL : L ∣ a) (zL : L ∣ W.N - (a + l)) (kL : L ∣ l - W.ρ) (cl : W.ρ < l)
    (ax : a ≤ x) (xe : x + W.ρ ≤ a + l) :
    ChildEndMasks W.F P W.b ∧ ChildEndMasks (rotate W.G) Q W.b ∧
      ∀ j, 0 < j → j < W.b →
        coeff j (M.left.nu W.pair.turn.left) = 0 ∧ coeff j (M.left.mu W.pair.turn.left) = 0 ∧
        coeff j (M.right.nu W.pair.turn.right) = 0 ∧
        coeff j (M.right.mu W.pair.turn.right) = 0 := by
  have cN := Nat.mod_le W.N W.b
  rw [← W.rem] at cN
  have width := X.width
  have ⟨xL, oxL⟩ := X.active_support (by omega) Y.zero Y.one Y.flat active
  have fit : x ≤ W.N - W.ρ := by
    by_contra bad
    exact active (by simp [diagList, bad])
  have nL : L ∣ W.N - W.ρ := by simpa only [Nat.sub_add_cancel fit] using dvd_add oxL xL
  have bL := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos kL (by omega)) X.grid
  have bl := bL.trans ((Nat.le_of_dvd (by omega) kL).trans (Nat.sub_le _ _))
  have H := X.prices (by omega) nL (X.pitch.trans_le bL) Y.zero Y.one Y.flat
  have paid := matched_zero_grid_gauges M H (by omega) aL zL kL cl ax xe active
  have b0 : 0 < W.b := lt_of_lt_of_le (by decide : 0 < 2) W.two_le
  exact ⟨child_end_masks W.pair.turn.left M.left b0 bl (fun j j0 jb => (paid j j0 jb).1)
      (fun j j0 jb => (paid j j0 jb).2.1),
    child_end_masks W.pair.turn.right M.right b0 bl (fun j j0 jb => (paid j j0 jb).2.2.1)
      (fun j j0 jb => (paid j j0 jb).2.2.2), paid⟩

end SkewExistenceAyb.ShortReturn
