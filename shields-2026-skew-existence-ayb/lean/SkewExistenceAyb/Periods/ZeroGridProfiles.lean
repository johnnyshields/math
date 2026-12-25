/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Periods.ZeroGridGauge

/-!
# Inheriting the live profiles at grid part zero

The matched-child step of `subsec:cell-gauges` and `subsec:cell-completion`. For each prescribed
output the paired compensator only uses the low orders in the live profile. On substitution a
nontrivial row shift can read an earlier input, but it has the same row coefficient in both
words; a second nontrivial shift would be below the first total. Thus no high angular coefficient
is assumed to vanish.
-/

namespace SkewExistenceAyb.ShortReturn

open Finset PowerSeries SkewGluing SkewRestorationClock.Words
open SkewExistenceAyb.Layers

variable {F G P Q : Diagram} {N l a b c ε L : ℕ} {φ : PowerSeries HField}
variable {h : Coequal F G N} {Φ : ℕ → ℤ → HField}

private theorem short_power_zero (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0) {p i : ℕ} (lt : p < i) (gap : i - p < b) :
    powC φ i p = 0 := by
  have d : 0 < i - p := by omega
  have e := Coefficient.powC_near h₀ h₁ d (fun k k2 kd => flat k k2 (by omega)) p (i - p) le_rfl
  rwa [show p + (i - p) = i by omega, ite_eq_right d.ne', ite_eq_left rfl,
    flat (i - p + 1) (by omega) (by omega), mul_zero, add_zero] at e

private theorem collapse_column (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    (w : HField) (f : ℕ → HField) {s : ℕ} (quiet : ∀ q < s, b ≤ s - q → f q = 0) :
    (∑ q ∈ range (s + 1), w * powC φ s q * f q) = w * f s := by
  rw [sum_eq_single_of_mem s (self_mem_range_succ _), powC_self h₀ h₁, mul_one]
  intro q hq ne
  have qlt : q < s := by rw [mem_range] at hq; omega
  rcases lt_or_ge (s - q) b with lo | hi
  · rw [short_power_zero h₀ h₁ flat qlt lo, mul_zero, zero_mul]
  · rw [quiet q qlt hi, mul_zero]

private theorem row_log_bound {i : ℕ} (quiet : ∀ q ≤ N, i + q < N - ε → ent h.xM i q = 0)
    (iN : i ≤ N) {s : ℕ} (hi : i + ε < s) : ent h.dQ i s = 0 := by
  by_cases sN : s ≤ N
  · let u : ℕ+ := ⟨s, by omega⟩
    change ent h.dQ i (u : ℕ) = 0
    rw [h.ent_dQ iN u sN, h.log_row u sN iN]
    refine sum_eq_zero fun q hq => ?_
    rw [mem_range, show (u : ℕ) = s from rfl] at hq
    rw [quiet q (by omega : q ≤ N) (by omega), zero_mul]
  · unfold ent
    rw [dite_eq_right (by omega)]

private theorem matched_raw_equal (M : Matched (D := P) (D' := Q) h a l) (H : h.ReachLE c)
    {i s : ℕ} (i0 : 0 < i) (ic : i + c < l) (s0 : 0 < s) (sl : s ≤ l) :
    ent M.coequal.dQ i s = ent h.dQ i s := by
  have room := M.lt_top
  let k : ℕ+ := ⟨s, s0⟩
  change ent M.coequal.dQ i (k : ℕ) = ent h.dQ i (k : ℕ)
  rw [M.coequal.ent_dQ (by omega) k sl, h.ent_dQ (by omega) k (by change s ≤ N; omega)]
  exact M.reach_raw H i0 ic k

private theorem matched_quiet_cell (M : Matched (D := P) (D' := Q) h a l) (H : h.ReachLE c)
    (b0 : 0 < b)
    (near : ∀ k, 0 < k → k < b → coeff k (M.left.nu h.left) = 0)
    (far : ∀ k, 0 < k → k < b → coeff k (M.left.mu h.left) = 0)
    {i s : ℕ} (i0 : 0 < i) (ic : i + c < l) (sl : s ≤ l) (width : ε < c)
    (v : i + ε - (l - s) < b)
    (quiet : ∀ q ≤ N, i + q < N - ε → ent h.xM i q = 0)
    (quietC : ∀ q ≤ l, i + q < l - ε → ent M.coequal.xM i q = 0) :
    ent M.coequal.xM i s = ent h.xM i (N - l + s) := by
  have room := M.lt_top
  by_cases neg : i + ε < l - s
  · rw [quietC s (by omega) (by omega), quiet _ (by omega) (by omega)]
  let j := l - s
  let g := i + ε - j
  have gfit : j + g = i + ε := by dsimp [g, j]; omega
  have low := (matched_paired_low M b0 near far).inv
    (constantCoeff_wS M.left.connected) (constantCoeff_wS h.left)
  have raws : ∀ z ≤ i + ε, ent M.coequal.dQ i z = ent h.dQ i z := by
    intro z zb
    rcases Nat.eq_zero_or_pos z with rfl | z0
    · rw [Clocks.CenterLists.dQ_zero M.coequal (i := i) (M := i + ε) (by omega)
        (fun _ hk => row_log_bound quietC (by omega) hk),
        Clocks.CenterLists.dQ_zero h (i := i) (M := i + ε) (by omega)
        (fun _ hk => row_log_bound quiet (by omega) hk)]
      congr 1
      exact sum_congr rfl fun q hq => by
        rw [mem_range] at hq
        rw [matched_raw_equal M H i0 ic (by omega) (by omega)]
    · exact matched_raw_equal M H i0 ic z0 (by omega)
  rw [show s = l - j by dsimp [j]; omega, show N - l + (l - j) = N - j by dsimp [j]; omega]
  rw [Clocks.CenterLists.entry_formula M.coequal (i := i) (j := j) (g := g) (by omega) (by omega)
      (fun k hk => row_log_bound (i := i) quietC (by omega) (by omega)),
    Clocks.CenterLists.entry_formula h (i := i) (j := j) (g := g) (by omega) (by omega)
      (fun k hk => row_log_bound (i := i) quiet (by omega) (by omega))]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [raws _ (by omega), low k (by dsimp [g, j] at *; omega)]

/-- The normalized fitted entry of a child at a quiet prefix output is precisely the parent's
entry at the same relative input. The shift can pass order `b`: the only extra row terms reach
old data and are preserved by `matched_prefix_price`. The column shift from the quiet output
is zero, not assumed equal between the two coordinate origins. -/
theorem matched_normalized_prefix (M : Matched (D := P) (D' := Q) h a l)
    (X : ZeroGridLive h φ b c ε L Φ) (margins : L ∣ N - l) (wide : b + c ≤ l)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    (near : ∀ k, 0 < k → k < b → coeff k (M.left.nu h.left) = 0)
    (far : ∀ k, 0 < k → k < b → coeff k (M.left.mu h.left) = 0)
    {i s : ℕ} (i0 : 0 < i) (ic : i + c < l) (sl : s ≤ l)
    (cost : i + s < l - ε + b) (priv : ¬ L ∣ i) :
    substXY φ (ent M.coequal.xM) i s = substXY φ (ent h.xM) i (N - l + s) := by
  have room := M.lt_top
  have width := X.width
  have cb := X.pitch
  have b0 : 0 < b := by omega
  have oldC := matched_child_older_axes M X margins wide h₀ h₁ flat near far
  have reachC := M.reach_interior X.below
  have quiet : ∀ q ≤ N, i + q < N - ε → ent h.xM i q = 0 := by
    intro q qN old
    by_contra ne
    exact priv (X.old i q (by omega) qN old (by
      rwa [physical_triangle X.below (by omega) cb h₀ h₁ flat (by omega)])).1
  have quietC : ∀ q ≤ l, i + q < l - ε → ent M.coequal.xM i q = 0 :=
    fun q _ old => not_not.mp (fun ne => priv (oldC i q old ne).1)
  have raw := matched_quiet_cell M X.below b0 near far i0 ic sl width (by omega) quiet quietC
  unfold substXY
  refine sum_congr rfl fun p hp => ?_
  rw [mem_range] at hp
  rcases eq_or_lt_of_le (show p ≤ i by omega) with rfl | pi
  · rw [collapse_column h₀ h₁ flat _ _ (fun q qlt d => quietC q (by omega) (by omega)),
      collapse_column h₀ h₁ flat _ _ (fun q qlt d => quiet q (by omega) (by omega)), raw]
  by_cases step : i - p < b
  · simp [short_power_zero h₀ h₁ flat pi step]
  have eq : ent M.coequal.xM p s = ent h.xM p (N - l + s) := by
    rcases Nat.eq_zero_or_pos p with rfl | p0
    · rw [ent_of_lt _ (Nat.succ_pos l) (by omega), ent_of_lt _ (Nat.succ_pos N) (by omega)]
      exact (M.coequal.xM_zero_row _).trans (h.xM_zero_row _).symm
    · have e := matched_prefix_price M X.below b0 near far (i := p) (j := l - s)
        p0 (by omega) (by omega) (by omega) (by omega)
      rwa [show l - (l - s) = s by omega, show N - (l - s) = N - l + s by omega] at e
  rw [collapse_column h₀ h₁ flat _ _ (fun q qlt d => reachC p q (by omega) (by omega) (by omega)),
    collapse_column h₀ h₁ flat _ _
      (fun q qlt d => X.below p q (by omega) (by omega) (by omega)), eq]

/-- An aligned child of width at least `L + c` inherits exactly the prescribed normalized
private-output profiles (including their mixed input classes). At the last head the reflected
output is strictly before `L`; thus it is quiet in the older layer even if it is on `b`. -/
theorem matched_child_profiles (M : Matched (D := P) (D' := Q) h a l)
    (X : ZeroGridLive h φ b c ε L Φ) (margins : L ∣ N - l) (wide : L + c ≤ l)
    (big : 2 * b ≤ L)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    (near : ∀ k, 0 < k → k < b → coeff k (M.left.nu h.left) = 0)
    (far : ∀ k, 0 < k → k < b → coeff k (M.left.mu h.left) = 0) :
    ZeroGridLive M.coequal φ b c ε L Φ := by
  have room := M.lt_top
  have cb := X.pitch
  have width := X.width
  have w : b + c ≤ l := by omega
  have child := M.reach_interior X.below
  have oldC := matched_child_older_axes M X margins w h₀ h₁ flat near far
  have pref := fun i s =>
    matched_normalized_prefix M X margins w h₀ h₁ flat near far (i := i) (s := s)
  refine ⟨child, width, cb, X.grid, ?_, X.periodic, ?_, X.blank⟩
  · intro i s iN sN lt ne
    exact oldC i s lt (by rwa [physical_triangle child (by omega) cb h₀ h₁ flat (by omega)] at ne)
  · intro i j i0 iN j0 jl ij v priv
    by_cases early : i + c < l
    · have e := pref i (l - j) i0 early (by omega) (by omega)
        (fun u => priv (X.grid.trans u))
      rw [show N - l + (l - j) = N - j by omega] at e
      rw [e]
      exact X.lists i j i0 (by omega) j0 (by omega) ij v priv
    · have e := pref (l - j) i (by omega) (by omega) (by omega) (by omega)
        (fun u => (not_le_of_gt (show l - j < L by omega)) (Nat.le_of_dvd (by omega) u))
      have sC := substXY_skew φ (ent M.coequal.xM) M.coequal.ent_skew i (l - j)
      have sA := substXY_skew φ (ent h.xM) h.ent_skew (l - j) (N - l + i)
      rw [sC, e, sA, neg_neg]
      have bm := X.grid.trans margins
      have off : ¬ b ∣ N - l + i := fun u => priv ((Nat.dvd_add_right bm).mp u)
      have v' : N - l + i + ε - (N - l + j) = i + ε - j := by omega
      rw [show l - j = N - (N - l + j) by omega,
        X.lists (N - l + i) (N - l + j) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) off, v']
      obtain ⟨k, hk⟩ := bm
      rw [Nat.cast_add, hk, Nat.cast_mul, mul_comm (b : ℤ), add_comm ((k : ℤ) * b)]
      exact (X.periodic _).int_mul k i

/-- Both words turn together, so the same live profiles change only in sign. -/
theorem ZeroGridLive.turn (X : ZeroGridLive h φ b c ε L Φ) :
    ZeroGridLive h.rot φ b c ε L (fun v x => -Φ v x) := by
  refine ⟨Coequal.reachLE_rot X.below, X.width, X.pitch, X.grid, ?_, ?_, ?_, ?_⟩
  · intro i j iN jN deg ne
    rw [LagMarker.substXY_rot h, neg_ne_zero] at ne
    exact X.old i j iN jN deg ne
  · intro v x
    exact congrArg Neg.neg (X.periodic v x)
  · intro i j i0 iN j0 jl fit v priv
    rw [LagMarker.substXY_rot h, X.lists i j i0 iN j0 jl fit v priv]
  · intro v vl x pos
    rw [X.blank v vl x pos, neg_zero]

/-- The actual `t = b`, `H = 0` matched-child entrance inherits the complete prescribed
normalized live profile and the signed profile on the turn. In particular the mixed-input
values with private output do not need a new normalization. -/
theorem matched_profiles_at_pitch (W : WindowData) (Y : DirectLayer W.pair W.b W.b W.ρ φ)
    (X : ZeroGridLive W.pair.turn φ W.b W.ρ ε L Φ) (big : 2 * W.b ≤ L)
    {P Q : Diagram} {x a l : ℕ} (M : Matched (D := P) (D' := Q) W.pair.turn a l)
    (aL : L ∣ a) (zL : L ∣ W.N - (a + l)) (kL : L ∣ l - W.ρ) (cl : W.ρ < l)
    (ax : a ≤ x) (xe : x + W.ρ ≤ a + l)
    (active : diagList (ent W.pair.turn.xM) (W.N - W.ρ) x ≠ 0) :
    ZeroGridLive M.coequal φ W.b W.ρ ε L Φ ∧
      ZeroGridLive M.coequal.rot φ W.b W.ρ ε L (fun v x => -Φ v x) := by
  obtain ⟨-, -, paid⟩ := matched_child_at_pitch W Y X active M aL zL kL cl ax xe
  have top := M.lt_top
  have margins : L ∣ W.N - l := by
    rw [show W.N - l = a + (W.N - (a + l)) by omega]
    exact dvd_add aL zL
  have k := Nat.le_of_dvd (show 0 < l - W.ρ by omega) kL
  have child := matched_child_profiles M X margins (by omega) big Y.zero Y.one Y.flat
    (fun j j0 jb => (paid j j0 jb).1) (fun j j0 jb => (paid j j0 jb).2.1)
  exact ⟨child, child.turn⟩

/-- In the retained band the only correction made by the flat substitution is a shift of an
actual leading contact on one axis. Both-shift terms are below the first total. The formula
uses `powC` directly, so no new coefficient of the angular variable is asserted zero. -/
theorem zero_grid_normalization_spill (X : ZeroGridLive h φ b c ε L Φ)
    (Ln : L ∣ N - c) (wide : c < L) (cN : c ≤ N)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ m, 2 ≤ m → m ≤ b → coeff m φ = 0)
    {i s k : ℕ} (iN : i ≤ N) (sN : s ≤ N) (grade : i + s = N - c + k)
    (bound : k < c - ε + b) :
    substXY φ (ent h.xM) i s = ent h.xM i s
      + (if b ≤ k ∧ k ≤ i then powC φ i (i - k) * ent h.xM (i - k) s else 0)
      + (if b ≤ k ∧ k ≤ s then powC φ s (s - k) * ent h.xM i (s - k) else 0) := by
  have cb := X.pitch
  have ec := X.width
  have gap : ∀ p q, p ≤ N → q ≤ N → p + q < N - ε → p + q ≠ N - c → ent h.xM p q = 0 := by
    intro p q pN qN old ne
    by_cases below : p + q < N - c
    · exact X.below p q pN qN below
    by_contra nz
    obtain ⟨pL, qL⟩ := X.old p q pN qN old (by
      rwa [physical_triangle X.below cN cb h₀ h₁ flat (by omega)])
    exact (not_le_of_gt (show p + q - (N - c) < L by omega))
      (Nat.le_of_dvd (by omega) (Nat.dvd_sub (dvd_add pL qL) Ln))
  have diagonal : (∑ q ∈ range (s + 1), powC φ i i * powC φ s q * ent h.xM i q)
      = ent h.xM i s +
          if b ≤ k ∧ k ≤ s then powC φ s (s - k) * ent h.xM i (s - k) else 0 := by
    rw [powC_self h₀ h₁]
    have entry : ∀ q ∈ range (s + 1), 1 * powC φ s q * ent h.xM i q
        = (if q = s then ent h.xM i s else 0)
          + if (b ≤ k ∧ k ≤ s) ∧ q = s - k then
              powC φ s (s - k) * ent h.xM i (s - k) else 0 := by
      intro q hq
      rw [mem_range] at hq
      rcases eq_or_lt_of_le (show q ≤ s by omega) with rfl | qs
      · rw [powC_self h₀ h₁, one_mul, one_mul, ite_eq_left rfl,
          ite_eq_right (by have := X.pitch; omega), add_zero]
      rw [one_mul, ite_eq_right qs.ne, zero_add]
      by_cases low : s - q < b
      · rw [short_power_zero h₀ h₁ flat qs low, zero_mul, ite_eq_right (by omega)]
      by_cases hit : i + q = N - c
      · have eq : q = s - k := by omega
        rw [ite_eq_left (by omega), eq]
      · rw [gap i q iN (by omega) (by omega) hit, mul_zero, ite_eq_right (by omega)]
    rw [sum_congr rfl entry, sum_add_distrib, sum_ite_eq', ite_eq_left (self_mem_range_succ _)]
    by_cases z : b ≤ k ∧ k ≤ s
    · simp [z, sum_ite_eq', show s - k < s + 1 by omega]
    · simp [z]
  have row : ∀ p ∈ range (i + 1),
      (∑ q ∈ range (s + 1), powC φ i p * powC φ s q * ent h.xM p q)
        = (if p = i then ent h.xM i s +
            (if b ≤ k ∧ k ≤ s then powC φ s (s - k) * ent h.xM i (s - k) else 0) else 0)
          + if (b ≤ k ∧ k ≤ i) ∧ p = i - k then
              powC φ i (i - k) * ent h.xM (i - k) s else 0 := by
    intro p hp
    rw [mem_range] at hp
    rcases eq_or_lt_of_le (show p ≤ i by omega) with rfl | pi
    · rw [diagonal, ite_eq_left rfl,
        ite_eq_right (show ¬ ((b ≤ k ∧ k ≤ p) ∧ p = p - k) by omega), add_zero]
    rw [ite_eq_right pi.ne, zero_add]
    by_cases low : i - p < b
    · simp [short_power_zero h₀ h₁ flat pi low, show ¬ ((b ≤ k ∧ k ≤ i) ∧ p = i - k) by omega]
    rw [collapse_column h₀ h₁ flat _ _ (fun q qs d => X.below p q (by omega) (by omega) (by omega))]
    by_cases hit : p + s = N - c
    · have eq : p = i - k := by omega
      rw [ite_eq_left (by omega), eq]
    · rw [gap p s (by omega) sN (by omega) hit, mul_zero, ite_eq_right (by omega)]
  rw [substXY, sum_congr rfl row, sum_add_distrib, sum_ite_eq', ite_eq_left (self_mem_range_succ _)]
  by_cases z : b ≤ k ∧ k ≤ i
  · rw [show (∑ p ∈ range (i + 1), if (b ≤ k ∧ k ≤ i) ∧ p = i - k then
        powC φ i (i - k) * ent h.xM (i - k) s else 0)
        = powC φ i (i - k) * ent h.xM (i - k) s by
      simp [z, sum_ite_eq', show i - k < i + 1 by omega]]
    rw [ite_eq_left z]
    ring
  · simp [z]

/-- At the joint cost `b` every spill from an old grid entry stays on both `b`-axes;
off the joint class the physical value is the normalized value. -/
theorem physical_off_joint (X : ZeroGridLive h φ b c ε L Φ)
    (Ln : L ∣ N - c) (wide : c < L) (cN : c ≤ N)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ m, 2 ≤ m → m ≤ b → coeff m φ = 0)
    {i s : ℕ} (iN : i ≤ N) (sN : s ≤ N) (grade : i + s = N - c + b)
    (off : ¬ b ∣ i ∨ ¬ b ∣ s) :
    substXY φ (ent h.xM) i s = ent h.xM i s := by
  have ec := X.width
  rw [zero_grid_normalization_spill X Ln wide cN h₀ h₁ flat iN sN grade (by omega)]
  have axis : ∀ p q, p + q = N - c → ent h.xM p q ≠ 0 → b ∣ p ∧ b ∣ q := by
    intro p q eq nz
    have z := X.old p q (by omega) (by omega) (by omega) (by
      rwa [physical_triangle X.below cN X.pitch h₀ h₁ flat (by omega)])
    exact ⟨X.grid.trans z.1, X.grid.trans z.2⟩
  have hi : (if b ≤ b ∧ b ≤ i then powC φ i (i - b) * ent h.xM (i - b) s else 0) = 0 := by
    split_ifs with yes
    swap
    · rfl
    refine mul_eq_zero.mpr (Or.inr ?_)
    by_contra nz
    obtain ⟨p, q⟩ := axis (i - b) s (by omega) nz
    have d := dvd_add p (dvd_refl b)
    rw [Nat.sub_add_cancel yes.2] at d
    exact off.elim (fun no => no d) (fun no => no q)
  have hs : (if b ≤ b ∧ b ≤ s then powC φ s (s - b) * ent h.xM i (s - b) else 0) = 0 := by
    split_ifs with yes
    swap
    · rfl
    refine mul_eq_zero.mpr (Or.inr ?_)
    by_contra nz
    obtain ⟨p, q⟩ := axis i (s - b) (by omega) nz
    have d := dvd_add q (dvd_refl b)
    rw [Nat.sub_add_cancel yes.2] at d
    exact off.elim (fun no => no p) (fun no => no d)
  rw [hi, hs, add_zero, add_zero]

/-- A fitted pair with two private exponents sees no angular spill throughout the retained
band: every possible correction leaves one of these exponents unchanged. -/
theorem physical_two_private (X : ZeroGridLive h φ b c ε L Φ)
    (Ln : L ∣ N - c) (wide : c < L) (cN : c ≤ N)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ m, 2 ≤ m → m ≤ b → coeff m φ = 0)
    {i s k : ℕ} (iN : i ≤ N) (sN : s ≤ N) (grade : i + s = N - c + k)
    (bound : k < c - ε + b) (pi : ¬ b ∣ i) (ps : ¬ b ∣ s) :
    substXY φ (ent h.xM) i s = ent h.xM i s := by
  have width := X.width
  rw [zero_grid_normalization_spill X Ln wide cN h₀ h₁ flat iN sN grade bound]
  have axis : ∀ p q, p + q = N - c → ent h.xM p q ≠ 0 → b ∣ p ∧ b ∣ q := by
    intro p q eq nz
    have z := X.old p q (by omega) (by omega) (by omega) (by
      rwa [physical_triangle X.below cN X.pitch h₀ h₁ flat (by omega)])
    exact ⟨X.grid.trans z.1, X.grid.trans z.2⟩
  have left : (if b ≤ k ∧ k ≤ i then powC φ i (i - k) * ent h.xM (i - k) s else 0) = 0 := by
    split_ifs with yes
    swap
    · rfl
    refine mul_eq_zero.mpr (Or.inr ?_)
    by_contra nz
    exact ps (axis (i - k) s (by omega) nz).2
  have right : (if b ≤ k ∧ k ≤ s then powC φ s (s - k) * ent h.xM i (s - k) else 0) = 0 := by
    split_ifs with yes
    swap
    · rfl
    refine mul_eq_zero.mpr (Or.inr ?_)
    by_contra nz
    exact pi (axis i (s - k) (by omega) nz).1
  rw [left, right, add_zero, add_zero]

/-- An inactive complementary column also sees no angular spill at a private output. The
column need not be off the grid: its actual earlier leading entry is required to vanish. -/
theorem physical_inactive_column (X : ZeroGridLive h φ b c ε L Φ)
    (Ln : L ∣ N - c) (wide : c < L) (cN : c ≤ N)
    (h₀ : constantCoeff φ = 0) (h₁ : coeff 1 φ = 1)
    (flat : ∀ m, 2 ≤ m → m ≤ b → coeff m φ = 0)
    {i s k : ℕ} (iN : i ≤ N) (sN : s ≤ N) (grade : i + s = N - c + k)
    (bound : k < c - ε + b) (pi : ¬ b ∣ i)
    (quiet : ∀ p, p + s = N - c → ent h.xM p s = 0) :
    substXY φ (ent h.xM) i s = ent h.xM i s := by
  have width := X.width
  rw [zero_grid_normalization_spill X Ln wide cN h₀ h₁ flat iN sN grade bound]
  have left : (if b ≤ k ∧ k ≤ i then powC φ i (i - k) * ent h.xM (i - k) s else 0) = 0 := by
    split_ifs with yes
    · rw [quiet (i - k) (by omega), mul_zero]
    · rfl
  have right : (if b ≤ k ∧ k ≤ s then powC φ s (s - k) * ent h.xM i (s - k) else 0) = 0 := by
    split_ifs with yes
    swap
    · rfl
    refine mul_eq_zero.mpr (Or.inr ?_)
    by_contra nz
    have nz' : substXY φ (ent h.xM) i (s - k) ≠ 0 := by
      rwa [physical_triangle X.below cN X.pitch h₀ h₁ flat (by omega)]
    exact pi (X.grid.trans (X.old i (s - k) iN (by omega) (by omega) nz').1)
  rw [left, right, add_zero, add_zero]

end SkewExistenceAyb.ShortReturn
