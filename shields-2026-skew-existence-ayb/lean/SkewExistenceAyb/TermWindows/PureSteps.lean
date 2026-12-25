/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.Band

/-!
# The gridded positions on the long side

The part of `subsec:projected-grid` called "A longer difference of totals", at a cost `s` above the
span.  The inputs are the pure comparisons with the older component, taken as hypotheses
(`PureInputs`): the period `p` of the current list, an anchor at which `p` is a step of every
earlier cost and the older terms agree, and the vanishing of the mean of the older terms.

* `Band.Z_period` : the `p`-step of `Z^r` on the regular classes, from the anchor;
* `Band.gridded_of_pure` : the vanishing at every gridded position;
* `griddedVanishing_of_pure` : `GriddedVanishing`, from `PureInputs` at every cost above the span.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal

variable {K : Type*} [Field K]

/-- The inputs of the pure comparisons at cost `s`, with leading period `p` and anchor `i₀`. -/
structure PureInputs (X Y : ℕ → ℕ → K) (n e H δ d t s p i₀ : ℕ) : Prop where
  p_pos : 0 < p
  d_p : d ∣ p
  i₀_pos : 0 < i₀
  i₀_le : i₀ ≤ p
  d_i₀ : d ∣ i₀
  room : 2 * p + s ≤ n
  /-- The anchor lies in the direct range of its own reflection. -/
  anchor_room : p + 2 * i₀ + s ≤ n + δ
  lag_room : p + t < n
  /-- The leading coefficient at the anchor is not zero. -/
  anchor_ne : tabC Y n 0 i₀ ≠ 0
  /-- `p` is a step of every cost up to `s` at the anchor. -/
  anchor : ∀ u ≤ s, tabC Y n u ((i₀ : ℤ) + p) = tabC Y n u i₀
  /-- The older terms of `eq:projected-private` agree at `(i₀ + p, j)` and `(i₀, j + p)`: both
  vanish at an anchor off the older grid, and they cancel by the older period at a lift of it. -/
  old_anchor : ∀ r ≤ s, d ∣ s - r → ∀ j : ℤ, 0 ≤ j → j + p + i₀ + r ≤ (n : ℤ) + δ →
    (j : ZMod d) ≠ 0 → (j : ZMod d) ≠ δ - r →
    ∑ y ∈ range (H - δ), tabX X n H y ((i₀ : ℤ) + p) *
        (tabC Y n (H - δ + r - y) j + tabC Y n (H - δ + r - y) (n + δ - r - i₀ - (j + p)))
      = ∑ y ∈ range (H - δ), tabX X n H y i₀ *
        (tabC Y n (H - δ + r - y) (j + p) + tabC Y n (H - δ + r - y) (n + δ - r - i₀ - (j + p)))
  /-- The full `p`-period of the current list, second exponents in `[s - e, n + e]`. -/
  period : ∀ i : ℤ, -(e : ℤ) ≤ i → i + p ≤ (n : ℤ) + e - s → tabC Y n s (i + p) = tabC Y n s i
  /-- `eq:old-regular`: the older terms have mean zero over a class of probes. -/
  old_mean : ∀ i : ℤ, (d : ℤ) ∣ i → 0 < i → i < p → ∀ c : ℕ, c < d →
    (c : ZMod d) ≠ 0 → (c : ZMod d) ≠ δ - s →
    ∑ k ∈ range (p / d), ∑ y ∈ range (H - δ), tabX X n H y i *
      (tabC Y n (H - δ + s - y) ((c : ℤ) + k * d)
        + tabC Y n (H - δ + s - y) (n + δ - s - i - ((c : ℤ) + k * d))) = 0
  /-- The value at zero (lag or post row). -/
  zero : tabC Y n s 0 = 0

/-- Regular post tests through one current cost. -/
def PostRowsUpTo (Y : ℕ → ℕ → K) (n e d t bound : ℕ) : Prop :=
  ∀ s ≤ bound, (∀ u < s, BandAt Y n d t u) → ∀ i : ℤ,
    ¬(d : ℤ) ∣ i → ¬(d : ℤ) ∣ i + s → i + e < d → tabC Y n s i = 0

/-- The original all-cost post condition projects to any admissible prefix. -/
theorem PostRows.upTo {Y : ℕ → ℕ → K} {n e d t bound : ℕ}
    (post : PostRows Y n e d t) (bound_le : bound ≤ t + e) :
    PostRowsUpTo Y n e d t bound :=
  fun s hs ih => post s (by omega) ih

namespace Band

variable {X Y : ℕ → ℕ → K} {n e H δ d t : ℕ} {f : ZMod d → K}

/-- The reflection `Z_j^r = -Z_{n+δ-r-j}^r`. -/
theorem Z_skew (B : Band X Y n e H δ d t f) (r : ℕ) (j : ℤ) :
    tabX X n δ r j = -tabX X n δ r ((n : ℤ) + δ - r - j) := by
  unfold tabX
  rw [zent_skew B.X_skew]
  congr 2 <;> omega

/-- The terms of `eq:projected-private` at the earlier costs off `dℤ` vanish at a gridded site. -/
private theorem grid_cost {Y : ℕ → ℕ → K} {s u : ℕ} {i : ℤ} (ih : ∀ u < s, BandAt Y n d t u)
    (B : Band X Y n e H δ d t f) (us : u < s) (grid : (d : ℤ) ∣ i) (i1 : i < n - t)
    (off : ¬d ∣ u) : tabC Y n u i = 0 := by
  by_contra c
  rcases le_or_gt u t with h | h
  · have := ((ih u us).1 h i c).2
    exact off (Int.natCast_dvd_natCast.1 (by simpa using this.sub grid))
  · rcases (ih u us).2 h i c with e1 | e1
    · omega
    · have h1 : (d : ℤ) ∣ (t : ℤ) - u := e1 ▸ grid
      have h2 := (Int.natCast_dvd_natCast.2 B.d_t).sub h1
      rw [sub_sub_cancel] at h2
      exact off (Int.natCast_dvd_natCast.1 h2)

/-- **The `p`-step of `Z^r` on the regular classes**, for the costs `r ≤ s` congruent to `s`:
compare `eq:projected-private` at `(i₀ + p, j)` and `(i₀, j + p)`. -/
theorem Z_period_through [CharZero K] (B : Band X Y n e H δ d t f)
    {s p i₀ : ℕ} (post : PostRowsUpTo Y n e d t s)
    (pulse : δ ≠ 0 → ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (off : ¬d ∣ s)
    (ih : ∀ u < s, BandAt Y n d t u) (P : PureInputs X Y n e H δ d t s p i₀) :
    ∀ r ≤ s, d ∣ s - r → ∀ j : ℤ, 0 ≤ j → j + p + r ≤ (n : ℤ) + δ →
      (j : ZMod d) ≠ 0 → (j : ZMod d) ≠ δ - r →
      tabX X n δ r (j + p) = tabX X n δ r j := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r IH =>
    intro rs cong
    have width := B.width
    have : NeZero d := ⟨by omega⟩
    have offr : ¬d ∣ r := fun c => off (by
      have := dvd_add cong c
      rwa [Nat.sub_add_cancel rs] at this)
    have lower := B.lower_of_bandAt (s := r) fun u hu => ih u (by omega)
    have reg : ∀ y : ℤ, ¬(d : ℤ) ∣ y → ¬(d : ℤ) ∣ y + r → tabC Y n r y = 0 :=
      B.regular lower (post r rs fun u hu => ih u (by omega))
    have cp : (p : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff p d).2 P.d_p
    have cn : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff n d).2 B.d_n
    have dp : (d : ℤ) ∣ p := Int.natCast_dvd_natCast.2 P.d_p
    have di : (d : ℤ) ∣ i₀ := Int.natCast_dvd_natCast.2 P.d_i₀
    have i0p := P.i₀_le
    have room := P.room
    have room' := P.anchor_room
    -- the direct range
    have direct : ∀ j : ℤ, 0 ≤ j → j + p + i₀ + r ≤ (n : ℤ) + δ →
        (j : ZMod d) ≠ 0 → (j : ZMod d) ≠ δ - r →
        tabX X n δ r (j + p) = tabX X n δ r j := by
      intro j j0 j1 ja jb
      have δd : δ < i₀ := by
        have := Nat.le_of_dvd P.i₀_pos P.d_i₀
        omega
      have cjp : ((j + p : ℤ) : ZMod d) = j := by
        rw [Int.cast_add, Int.cast_natCast, cp, add_zero]
      have E1 := B.gridded_eq (i := (i₀ : ℤ) + p) (j := j) pulse lower reg (dvd_add di dp)
        (by omega) (by omega) j0 (by omega) (by omega) (by omega) ja jb
      have E2 := B.gridded_eq (i := (i₀ : ℤ)) (j := j + p) pulse lower reg di
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rwa [cjp])
        (by rwa [cjp])
      rw [P.anchor r rs] at E1
      rw [cjp] at E2
      unfold residual at E1 E2
      have l12 : (n : ℤ) + δ - r - ((i₀ : ℤ) + p) - j = n + δ - r - i₀ - (j + p) := by ring
      rw [l12] at E1
      set l : ℤ := (n : ℤ) + δ - r - i₀ - (j + p) with hl
      have old := P.old_anchor r rs cong j j0 j1 ja jb
      rw [← hl] at old
      -- the earlier costs cancel, apart from the unshifted anchor cost
      have r0 : 0 < r := Nat.pos_of_ne_zero fun c => offr (c ▸ dvd_zero d)
      have split : ∀ g : ℕ → K, ∑ u ∈ range r, g u = g 0 + ∑ u ∈ Ico 1 r, g u := fun g => by
        rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot r0]
      rw [split] at E1 E2
      have rest : ∑ u ∈ Ico 1 r, tabC Y n u ((i₀ : ℤ) + p) *
            (tabX X n δ (r - u) j + tabX X n δ (r - u) l)
          = ∑ u ∈ Ico 1 r, tabC Y n u (i₀ : ℤ) *
            (tabX X n δ (r - u) (j + p) + tabX X n δ (r - u) l) := by
        refine sum_congr rfl fun u hu => ?_
        rw [mem_Ico] at hu
        rw [P.anchor u (by omega)]
        by_cases du : d ∣ u
        swap
        · have := P.lag_room
          rw [B.grid_cost ih (show u < s by omega) di (by omega) du, zero_mul,
            zero_mul]
        have cu : ((r - u : ℕ) : ZMod d) = r := by
          rw [Nat.cast_sub (by omega), (ZMod.natCast_eq_zero_iff u d).2 du, sub_zero]
        have := IH (r - u) (by omega) (by omega)
          (by rw [show s - (r - u) = (s - r) + u by omega]; exact dvd_add cong du)
          j j0 (by omega) ja (by rwa [cu])
        rw [this]
      have c0 : tabC Y n 0 ((i₀ : ℤ) + p) = tabC Y n 0 i₀ := P.anchor 0 (by omega)
      simp only [Nat.sub_zero, c0] at E1
      simp only [Nat.sub_zero] at E2
      refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left P.anchor_ne)
      linear_combination E2 - E1 + rest + old
    intro j j0 j1 ja jb
    by_cases c : j + p + i₀ + r ≤ (n : ℤ) + δ
    · exact direct j j0 c ja jb
    -- the other range, by reflection
    set j' : ℤ := (n : ℤ) + δ - r - p - j with hj'
    have cj' : (j' : ZMod d) = δ - r - j := by
      rw [hj']
      push_cast
      rw [cp, cn]
      ring
    have := direct j' (by omega) (by omega) (fun h => jb (by
      rw [cj', sub_eq_zero] at h
      exact h.symm)) (fun h => ja (by
      rw [cj'] at h
      linear_combination -h))
    rw [B.Z_skew r (j + p), B.Z_skew r j,
      show (n : ℤ) + δ - r - (j + p) = j' by omega,
      show (n : ℤ) + δ - r - j = j' + p by omega, this]

/-- **The gridded positions on the long side.** -/
theorem gridded_of_pure_through [CharZero K] (B : Band X Y n e H δ d t f)
    {s p i₀ : ℕ} (post : PostRowsUpTo Y n e d t s)
    (pulse : δ ≠ 0 → ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (below : ∀ x < t, ∀ q, Y x q = 0) (es : e < s) (se : s ≤ t + e) (off : ¬d ∣ s)
    (ih : ∀ u < s, BandAt Y n d t u)
    (P : PureInputs X Y n e H δ d t s p i₀) (i : ℤ) (grid : (d : ℤ) ∣ i) : tabC Y n s i = 0 := by
  have width := B.width
  have : NeZero d := ⟨by omega⟩
  have d0 : 0 < d := by omega
  have p0 := P.p_pos
  have room := P.room
  have dp : (d : ℤ) ∣ p := Int.natCast_dvd_natCast.2 P.d_p
  -- outside `[0, n]`
  rcases lt_or_ge i 0 with neg | i0
  · have h1 : i ≤ -(d : ℤ) := by
      have := Int.le_of_dvd (by omega : 0 < -i) (dvd_neg.2 grid)
      omega
    unfold tabC zent
    split_ifs with c
    swap
    · rfl
    rw [B.Y_skew, below, neg_zero]
    omega
  rcases lt_or_ge (n : ℤ) i with big | i1
  · unfold tabC
    exact zent_neg_left Y (by omega)
  by_cases far : (n : ℤ) + e - s < i
  · unfold tabC zent
    split_ifs with c
    swap
    · rfl
    exact below _ (by omega) _
  -- reduction modulo `p`
  have red : ∀ (k : ℕ) (x : ℤ), 0 ≤ x → x + k * p ≤ (n : ℤ) + e - s →
      tabC Y n s (x + k * p) = tabC Y n s x := by
    intro k x x0
    induction k with
    | zero => intro _; rw [Nat.cast_zero, zero_mul, add_zero]
    | succ k ih' =>
      intro h
      have e1 : x + ((k + 1 : ℕ) : ℤ) * p = x + k * p + p := by push_cast; ring
      have k0 : 0 ≤ (k : ℤ) * p := by positivity
      rw [e1] at h ⊢
      rw [P.period _ (by omega) h, ih' (by omega)]
  set i' : ℤ := i % p with hi'
  have i'0 : 0 ≤ i' := Int.emod_nonneg _ (by omega)
  have i'p : i' < p := Int.emod_lt_of_pos _ (by omega)
  have ei : i = i' + ((i / p).toNat : ℕ) * (p : ℤ) := by
    have h : 0 ≤ i / (p : ℤ) := Int.ediv_nonneg i0 (by omega)
    rw [Int.toNat_of_nonneg h, hi', Int.emod_add_ediv_mul]
  have grid' : (d : ℤ) ∣ i' := by
    rw [hi', Int.emod_def]
    exact grid.sub (dp.mul_right _)
  rw [show tabC Y n s i = tabC Y n s i' by
    conv_lhs => rw [ei]
    exact red _ _ i'0 (by rw [← ei]; omega)]
  rcases i'0.eq_or_lt with c | ipos
  · rw [← c, P.zero]
  -- the mean over a class of probes
  obtain ⟨c, ca, cb, move⟩ := B.probe off
  set c₀ : ℕ := c.val with hc₀
  have c₀d : c₀ < d := ZMod.val_lt c
  have cc : (c₀ : ZMod d) = c := ZMod.natCast_zmod_val c
  set M : ℕ := p / d with hM
  have Md : M * d = p := Nat.div_mul_cancel P.d_p
  have M0 : 0 < M := Nat.div_pos (Nat.le_of_dvd p0 P.d_p) d0
  set g : ℕ → ℤ := fun k => (c₀ : ℤ) + k * d with hg
  have cg : ∀ k, ((g k : ℤ) : ZMod d) = c := fun k => by
    rw [hg]
    push_cast
    rw [ZMod.natCast_self, mul_zero, add_zero, cc]
  have g0 : ∀ k, 0 ≤ g k := fun k => by
    rw [hg]
    positivity
  have gp : ∀ k < M, g k < p := fun k hk => by
    have h1 : (k + 1) * d ≤ M * d := Nat.mul_le_mul_right d hk
    rw [Md, add_mul, one_mul] at h1
    change (c₀ : ℤ) + k * d < p
    exact_mod_cast (show c₀ + k * d < p by omega)
  have ginj : Set.InjOn g (range M) := fun a _ b _ h => by
    have h' : (a : ℤ) * d = b * d := add_left_cancel h
    exact_mod_cast mul_right_cancel₀ (by omega : (d : ℤ) ≠ 0) h'
  have lower := B.lower_of_bandAt ih
  have reg : ∀ y : ℤ, ¬(d : ℤ) ∣ y → ¬(d : ℤ) ∣ y + s → tabC Y n s y = 0 :=
    B.regular lower (post s le_rfl ih)
  refine B.gridded_of_mean (i := i') pulse lower reg grid' i'0 (by omega) ((range M).image g)
    (fun j hj => ?_) ?_ ?_
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hj
    have := g0 k
    have := gp k (mem_range.1 hk)
    have := Int.le_of_dvd ipos grid'
    exact ⟨g0 k, by omega, by omega, by omega, by rwa [cg], by rwa [cg]⟩
  swap
  · rw [sum_image ginj, sum_congr rfl fun k _ => by rw [cg k], sum_const, card_range,
      nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 M0.ne') move
  rw [sum_image ginj]
  unfold residual
  rw [sum_add_distrib]
  have old := P.old_mean i' grid' ipos i'p c₀ c₀d (by rwa [cc]) (by rwa [cc])
  rw [show (∑ k ∈ range M, ∑ y ∈ range (H - δ), tabX X n H y i' *
      (tabC Y n (H - δ + s - y) (g k) + tabC Y n (H - δ + s - y) (n + δ - s - i' - g k))) = 0
    from old, add_zero, sum_comm]
  refine sum_eq_zero fun u hu => ?_
  rw [mem_range] at hu
  by_cases uu : d ∣ u
  swap
  · have := P.lag_room
    rw [← mul_sum, B.grid_cost ih hu grid' (by omega) uu, zero_mul]
  rw [← mul_sum]
  refine mul_eq_zero_of_right _ ?_
  set r : ℕ := s - u with hr
  -- `Z_l = -Z_{j+i+u}`, and `i + u` is a multiple of `d`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, i' + u = m * d := by
    obtain ⟨a, ha⟩ := grid'.add (Int.natCast_dvd_natCast.2 uu)
    have a0 : 0 ≤ a := by
      by_contra c'
      have : (d : ℤ) * a < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
      omega
    exact ⟨a.toNat, by rw [Int.toNat_of_nonneg a0, mul_comm, ha]⟩
  set h : ℕ → K := fun k => tabX X n δ r (g k) with hh
  have refl : ∀ k, tabX X n δ r (n + δ - s - i' - g k) = -h (k + m) := fun k => by
    rw [B.Z_skew, hh]
    congr 2
    have : g (k + m) = g k + m * d := by
      rw [hg]
      push_cast
      ring
    change (n : ℤ) + δ - r - (n + δ - s - i' - g k) = g (k + m)
    rw [this, ← hm, hr, Nat.cast_sub hu.le]
    ring
  have per : ∀ k < m, h (M + k) = h k := fun k hk => by
    have e1 : g (M + k) = g k + p := by
      have : (M : ℤ) * d = p := by exact_mod_cast Md
      rw [hg, ← this]
      push_cast
      ring
    have h1 : g k < i' + u := by
      have h2 : (k + 1) * d ≤ m * d := Nat.mul_le_mul_right d hk
      have h3 : (((k + 1) * d : ℕ) : ℤ) ≤ ((m * d : ℕ) : ℤ) := by exact_mod_cast h2
      rw [hm]
      push_cast at h3
      change (c₀ : ℤ) + k * d < m * d
      rw [add_mul, one_mul] at h3
      omega
    have cr : (r : ZMod d) = s := by
      rw [hr, Nat.cast_sub hu.le, (ZMod.natCast_eq_zero_iff u d).2 uu, sub_zero]
    change tabX X n δ r (g (M + k)) = tabX X n δ r (g k)
    rw [e1]
    exact B.Z_period_through post pulse off ih P r (by omega)
      (by rwa [show s - r = u by omega]) (g k) (g0 k) (by omega) (by rwa [cg])
      (by rwa [cg, cr])
  have shift : ∀ a ≤ m, ∑ k ∈ range M, h (k + a) = ∑ k ∈ range M, h k := by
    intro a
    induction a with
    | zero => intro _; rfl
    | succ a ih' =>
      intro am
      have h1 := sum_range_succ' (fun k => h (k + a)) M
      rw [sum_range_succ] at h1
      simp only [zero_add] at h1
      rw [per a (by omega)] at h1
      rw [← ih' (by omega)]
      simp only [show ∀ k, k + (a + 1) = k + 1 + a from fun k => by ring]
      exact (add_right_cancel h1).symm
  rw [sum_add_distrib, sum_congr rfl fun k _ => refl k, sum_neg_distrib, shift m le_rfl]
  exact add_neg_cancel _

/-- The all-cost interface is the projection of the prefix theorem. -/
theorem Z_period [CharZero K] (B : Band X Y n e H δ d t f) (post : PostRows Y n e d t)
    (pulse : δ ≠ 0 → ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    {s p i₀ : ℕ} (se : s ≤ t + e) (off : ¬d ∣ s)
    (ih : ∀ u < s, BandAt Y n d t u) (P : PureInputs X Y n e H δ d t s p i₀) :
    ∀ r ≤ s, d ∣ s - r → ∀ j : ℤ, 0 ≤ j → j + p + r ≤ (n : ℤ) + δ →
      (j : ZMod d) ≠ 0 → (j : ZMod d) ≠ δ - r →
      tabX X n δ r (j + p) = tabX X n δ r j :=
  B.Z_period_through (post.upTo se) pulse off ih P

/-- The all-cost gridded interface is the projection of the prefix theorem. -/
theorem gridded_of_pure [CharZero K] (B : Band X Y n e H δ d t f) (post : PostRows Y n e d t)
    (pulse : δ ≠ 0 → ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (below : ∀ x < t, ∀ q, Y x q = 0) {s p i₀ : ℕ} (es : e < s) (se : s ≤ t + e) (off : ¬d ∣ s)
    (ih : ∀ u < s, BandAt Y n d t u)
    (P : PureInputs X Y n e H δ d t s p i₀) (i : ℤ) (grid : (d : ℤ) ∣ i) : tabC Y n s i = 0 :=
  B.gridded_of_pure_through (post.upTo se) pulse below es se off ih P i grid

end Band

/-- The vanishing at the gridded positions at one cost: the conclusion of
`GriddedVanishing` there.  It is what is left to prove above the pure range, at the costs `s > R`
when `H ≤ t`. -/
def GriddedAt (Y : ℕ → ℕ → K) (n d t s : ℕ) : Prop :=
  ∀ i : ℤ, (d : ℤ) ∣ i → (t < s → i ≠ (n : ℤ) - t) → tabC Y n s i = 0

/-- **`GriddedVanishing` from the pure comparisons**: from the grades through `e`, the rows below
the lag, and at every cost above the span either the pure comparisons (which apply on the long
side at every cost, and otherwise through `R`) or the vanishing itself. -/
theorem griddedVanishing_of_pure [CharZero K] {X Y : ℕ → ℕ → K} {n e H δ d t : ℕ}
    {f : ZMod d → K} (B : Band X Y n e H δ d t f) (post : PostRows Y n e d t)
    (pulse : δ ≠ 0 → ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (below : ∀ x < t, ∀ q, Y x q = 0)
    (grades : ∀ s, s ≤ e → ¬d ∣ s → ∀ i : ℤ, tabC Y n s i = 0)
    (pure : ∀ s, e < s → s ≤ t + e → ¬d ∣ s → (∀ u < s, BandAt Y n d t u) →
      (∃ p i₀, PureInputs X Y n e H δ d t s p i₀) ∨ GriddedAt Y n d t s) :
    GriddedVanishing Y n e d t := by
  intro s se off ih i grid permit
  rcases le_or_gt s e with h | h
  · exact grades s h off i
  obtain ⟨p, i₀, P⟩ | late := pure s h se off ih
  · exact B.gridded_of_pure post pulse below h se off ih P i grid
  · exact late i grid permit

end SkewExistenceAyb.TermWindows
