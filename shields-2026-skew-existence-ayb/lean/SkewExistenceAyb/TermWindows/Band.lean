/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Terminal.Start
import SkewExistenceAyb.Terminal.Cycle

/-!
# The band below the projected end

`eq:projected-band` of `subsec:projected-grid`.  In the coordinates `V_i^u = Y'_{n-i, i+u}`
(`tabC Y n u i`) and `Z_i^0 = X'_{n-i, i-δ}` (`tabX X n δ 0 i`):

* `Band.regular` : the regular positions vanish;
* `Band.probe` : the pulse admits a probe at every cost off `d`;
* `Band.gridded_eq` : `eq:projected-private` at a gridded position;
* `Band.projected_band` : `eq:projected-band`, from the post rows and the gridded positions.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal

variable {K : Type*} [Field K]

/-- The setting of `subsec:projected-grid`: the identity of `eq:projected-full`, the pulse `f` of
`eq:projected-start` of least period `d`, its actual values off `d`, and the older grid on `X'`. -/
structure Band (X Y : ℕ → ℕ → K) (n e H δ d t : ℕ) (f : ZMod d → K) : Prop where
  X_skew : ∀ i j, X i j = -X j i
  Y_skew : ∀ i j, Y i j = -Y j i
  X_low : ∀ i j, i + j < n - H → X i j = 0
  Y_low : ∀ i j, i + j < n → Y i j = 0
  pol : ∀ α ≤ n + e, ∀ β ≤ n + e, ∀ γ ≤ n + e,
    (∑ p ∈ range (β + 1), X α p * Y (β - p) γ + ∑ p ∈ range (α + 1), X p β * Y γ (α - p))
      + (∑ p ∈ range (γ + 1), X β p * Y (γ - p) α
        + ∑ p ∈ range (β + 1), X p γ * Y α (β - p))
      + (∑ p ∈ range (α + 1), X γ p * Y (α - p) β
        + ∑ p ∈ range (γ + 1), X p α * Y β (γ - p)) = 0
  δ_le : δ ≤ H
  d_n : d ∣ n
  d_t : d ∣ t
  width : 2 * e + δ + 3 ≤ d
  odd : ∀ x, f (δ - x) = -f x
  blank : ∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ δ + e → f x = 0
  least : ∀ i : ℤ, (∀ x, f x = f (x - i)) → (d : ℤ) ∣ i
  actual : ∀ j : ℤ, 0 ≤ j → j ≤ n → ¬(d : ℤ) ∣ j → tabX X n δ 0 j = f j
  old : ∀ a b, X a b ≠ 0 → a + b < n - δ → d ∣ a ∧ d ∣ b

namespace Band

variable {X Y : ℕ → ℕ → K} {n e H δ d t : ℕ} {f : ZMod d → K}

/-- The reflection `V_i^s = -V_{n-s-i}^s`. -/
theorem V_skew (B : Band X Y n e H δ d t f) (s : ℕ) (i : ℤ) :
    tabC Y n s i = -tabC Y n s ((n : ℤ) - s - i) := by
  unfold tabC
  rw [zent_skew B.Y_skew]
  congr 2 <;> omega

/-- An older coefficient at a site off `d` vanishes. -/
theorem old_zero (B : Band X Y n e H δ d t f) {y : ℕ} (hy : y < H - δ) {i : ℤ}
    (off : ¬(d : ℤ) ∣ i) : tabX X n H y i = 0 := by
  unfold tabX zent
  split_ifs with c
  swap
  · rfl
  by_contra h
  have h1 := (B.old _ _ h (by omega)).1
  have h2 : (d : ℤ) ∣ (n : ℤ) - i := by
    have := Int.natCast_dvd_natCast.2 h1
    rwa [Int.toNat_of_nonneg c.1] at this
  have h3 := (Int.natCast_dvd_natCast.2 B.d_n).sub h2
  rw [sub_sub_cancel] at h3
  exact off h3

/-- **The regular positions of `eq:projected-band`.**  At cost `s`, with the earlier costs
supported on `dℤ` in their first index and the post rows below `d - e`, the list `V^s` vanishes at
every position with both indices off `d`. -/
theorem regular [CharZero K] (B : Band X Y n e H δ d t f) {s : ℕ}
    (lower : ∀ u < s, ∀ y : ℤ, 0 ≤ y → y ≤ n → ¬(d : ℤ) ∣ y → tabC Y n u y = 0)
    (post : ∀ i : ℤ, ¬(d : ℤ) ∣ i → ¬(d : ℤ) ∣ i + s → i + e < d → tabC Y n s i = 0)
    (i : ℤ) (off : ¬(d : ℤ) ∣ i) (off' : ¬(d : ℤ) ∣ i + s) : tabC Y n s i = 0 := by
  by_contra hi
  have width := B.width
  have : NeZero d := ⟨by omega⟩
  -- the least regular position with a nonzero value
  obtain ⟨i₀, ⟨h1, h2, h3⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun i => ¬(d : ℤ) ∣ i ∧ ¬(d : ℤ) ∣ i + s ∧ tabC Y n s i ≠ 0)
    ⟨(d : ℤ) - e, fun z hz => by
      by_contra c
      exact hz.2.2 (post z hz.1 hz.2.1 (by omega))⟩ ⟨i, off, off', hi⟩
  clear hi off off' i
  rename' i₀ => i
  have dn : (d : ℤ) ∣ n := Int.natCast_dvd_natCast.2 B.d_n
  have low : (d : ℤ) - e ≤ i := by
    by_contra c
    exact h3 (post i h1 h2 (by omega))
  -- the reflected position
  set I : ℤ := (n : ℤ) - s - i with hI
  have VI : tabC Y n s I ≠ 0 := fun c => h3 (by rw [B.V_skew, ← hI, c, neg_zero])
  have offI : ¬(d : ℤ) ∣ I := fun c => h2 <| by
    have := dn.sub c
    rwa [show (n : ℤ) - I = i + s by omega] at this
  have offI' : ¬(d : ℤ) ∣ I + s := fun c => h1 <| by
    have := dn.sub c
    rwa [show (n : ℤ) - (I + s) = i by omega] at this
  have iI : i ≤ I := hmin I ⟨offI, offI', VI⟩
  -- the loss of the pulse
  obtain ⟨x, x0, xloss, xne⟩ := exists_loss (f := f) (δ := (δ : ZMod d)) (i := (i : ZMod d))
    B.odd (by
      by_contra c
      exact h1 (B.least i fun x => by_contra fun h => c ⟨x, h⟩))
  set j : ℤ := (x.val : ℤ) with hj
  have jx : (j : ZMod d) = x := by rw [hj, Int.cast_natCast, ZMod.natCast_zmod_val]
  have jd : j < d := by
    rw [hj]
    exact_mod_cast ZMod.val_lt x
  have jlow : (δ : ℤ) + e < j := by
    by_contra c
    exact x0 (jx ▸ B.blank j (by omega) (by omega))
  have jup : j < (d : ℤ) - e := by
    by_contra c
    have h := B.blank (j - d) (by omega) (by omega)
    rw [Int.cast_sub, jx, Int.cast_natCast, ZMod.natCast_self, sub_zero] at h
    exact x0 h
  set L : ℤ := i + δ - j with hL
  have offj : ¬(d : ℤ) ∣ j := fun c => by
    have := Int.le_of_dvd (by omega) c
    omega
  have offL : ¬(d : ℤ) ∣ L := fun c => xne <| by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd L d).2 c
    rw [hL, Int.cast_sub, Int.cast_add, Int.cast_natCast, jx, sub_eq_zero] at h
    exact h.symm
  have dn' : (d : ℤ) ≤ n := Int.le_of_dvd (by omega) dn
  have P := projected_full (s := s) (δ := δ) (H := H) (e := e) (n := n) B.X_skew B.Y_skew B.δ_le
    B.X_low B.Y_low B.pol (i := I) (j := j) (l := L)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have Z : ∀ W : ℤ, 0 ≤ W → W ≤ n → ¬(d : ℤ) ∣ W → tabX X n δ 0 W = f W := B.actual
  have site : ∀ W A C : ℤ, 0 ≤ W → W ≤ n → ¬(d : ℤ) ∣ W →
      (∑ u ∈ range (s + 1), tabC Y n u W * (tabX X n δ (s - u) A + tabX X n δ (s - u) C))
        + ∑ y ∈ range (H - δ),
            tabX X n H y W * (tabC Y n (H - δ + s - y) A + tabC Y n (H - δ + s - y) C)
      = tabC Y n s W * (tabX X n δ 0 A + tabX X n δ 0 C) := by
    intro W A C W0 Wn offW
    rw [sum_range_succ, sum_eq_zero, sum_eq_zero (s := range (H - δ)), zero_add, add_zero,
      Nat.sub_self]
    · intro y hy
      rw [B.old_zero (mem_range.1 hy) offW, zero_mul]
    · intro u hu
      rw [lower u (mem_range.1 hu) W W0 Wn offW, zero_mul]
  simp only [cyc] at P
  rw [site I j L (by omega) (by omega) offI, site j L I (by omega) (by omega) offj,
    site L I j (by omega) (by omega) offL, Z j (by omega) (by omega) offj,
    Z L (by omega) (by omega) offL, Z I (by omega) (by omega) offI] at P
  have cI : (I : ZMod d) = -(s : ZMod d) - (i : ZMod d) := by
    rw [hI, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff n d).2 B.d_n, zero_sub]
  have cL : (L : ZMod d) = (i : ZMod d) + δ - x := by
    rw [hL, Int.cast_sub, Int.cast_add, Int.cast_natCast, jx]
  -- the two other sites
  have Vj : tabC Y n s j * (f L + f I) = 0 := by
    by_cases c : (d : ℤ) ∣ j + s
    · have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).2 c
      rw [Int.cast_add, jx, Int.cast_natCast] at h
      rw [cL, cI, show (i : ZMod d) + δ - x = δ - (-(s : ZMod d) - i) by
        linear_combination -h, B.odd, neg_add_cancel, mul_zero]
    · rw [show tabC Y n s j = 0 from by_contra fun v => by
        have := hmin j ⟨offj, c, v⟩
        omega, zero_mul]
  have VL : tabC Y n s L * (f I + f j) = 0 := by
    by_cases c : (d : ℤ) ∣ L + s
    · have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).2 c
      rw [Int.cast_add, Int.cast_natCast, cL] at h
      rw [jx, cI, show x = δ - (-(s : ZMod d) - i) by linear_combination -h, B.odd,
        add_neg_cancel, mul_zero]
    · rw [show tabC Y n s L = 0 from by_contra fun v => by
        have := hmin L ⟨offL, c, v⟩
        omega, zero_mul]
  rw [Vj, VL, add_zero, add_zero] at P
  have mult : f j + f L = f x - f (x - i) := by
    rw [jx, cL, show (i : ZMod d) + δ - x = δ - (x - i) by ring, B.odd, ← sub_eq_add_neg]
  rw [mult] at P
  exact (mul_eq_zero.1 P).elim VI (sub_ne_zero.2 xloss)

/-- **A probe.**  At a cost `s` off `d` there is a class `j`, other than `0` and `δ - s`, at which
the multiplier `f j - f (j + s)` of `eq:projected-private` is not zero. -/
theorem probe [CharZero K] (B : Band X Y n e H δ d t f) {s : ℕ} (off : ¬d ∣ s) :
    ∃ j : ZMod d, j ≠ 0 ∧ j ≠ δ - s ∧ f j - f (j + s) ≠ 0 := by
  classical
  have width := B.width
  have : NeZero d := ⟨by omega⟩
  by_contra none
  have keep : ∀ j : ZMod d, j ≠ 0 → j ≠ δ - s → f j = f (j + s) := fun j a b =>
    by_contra fun c => none ⟨j, a, b, sub_ne_zero.2 c⟩
  have f0 : f 0 = 0 := by
    have := B.blank 0 (by omega) (by omega)
    rwa [Int.cast_zero] at this
  have fδ : f δ = 0 := by
    have := B.blank δ (by omega) (by omega)
    rwa [Int.cast_natCast] at this
  have fr : f (δ - s) = -f s := B.odd _
  have s0 : (s : ZMod d) ≠ 0 := fun c => off ((ZMod.natCast_eq_zero_iff s d).1 c)
  have fs : f s = 0 := by
    set r := addOrderOf (s : ZMod d) with hr
    have r0 : 0 < r := addOrderOf_pos _
    have total : ∑ k ∈ range r, (f ((k + 1) • (s : ZMod d)) - f (k • (s : ZMod d))) = 0 := by
      rw [sum_range_sub fun k => f (k • (s : ZMod d)), hr, addOrderOf_nsmul_eq_zero, zero_nsmul,
        sub_self]
    have step : ∀ k, f ((k + 1) • (s : ZMod d)) - f (k • (s : ZMod d))
        = f (k • (s : ZMod d) + s) - f (k • (s : ZMod d)) := fun k => by rw [succ_nsmul]
    have rest : ∀ k, k • (s : ZMod d) ≠ 0 → k • (s : ZMod d) ≠ δ - s →
        f ((k + 1) • (s : ZMod d)) - f (k • (s : ZMod d)) = 0 := fun k a b => by
      rw [step, ← keep _ a b, sub_self]
    have inj : ∀ k < r, ∀ k' < r, k • (s : ZMod d) = k' • (s : ZMod d) → k = k' :=
      fun k hk k' hk' h => nsmul_injOn_Iio_addOrderOf hk hk' h
    have first : ∀ k ∈ range r, k ≠ 0 → k • (s : ZMod d) ≠ 0 := fun k hk k0 c =>
      k0 (inj k (mem_range.1 hk) 0 r0 (by rw [c, zero_nsmul]))
    have z : f ((0 + 1) • (s : ZMod d)) - f (0 • (s : ZMod d)) = f s := by
      rw [zero_add, one_nsmul, zero_nsmul, f0, sub_zero]
    by_cases h : ∃ k ∈ range r, k ≠ 0 ∧ k • (s : ZMod d) = δ - s
    · obtain ⟨k, hk, k0, ek⟩ := h
      rw [sum_eq_add_of_mem 0 k (mem_range.2 r0) hk (Ne.symm k0) fun c hc ne =>
        rest c (first c hc ne.1) fun ec => ne.2 (inj c (mem_range.1 hc) k (mem_range.1 hk)
          (ec.trans ek.symm)), z, step, ek, sub_add_cancel, fδ, fr, zero_sub, neg_neg] at total
      have h2 : (2 : K) * f s = 0 := by linear_combination total
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    · rw [sum_eq_single_of_mem 0 (mem_range.2 r0) fun c hc c0 =>
        rest c (first c hc c0) fun ec => h ⟨c, hc, c0, ec⟩, z] at total
      exact total
  refine off (Int.natCast_dvd_natCast.1 (dvd_neg.1 (B.least (-(s : ℤ)) fun j => ?_)))
  rw [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add]
  by_cases a : j = 0
  · rw [a, zero_add, f0, fs]
  by_cases b : j = δ - s
  · rw [b, sub_add_cancel, fr, fs, neg_zero, fδ]
  exact keep j a b

/-- The terms of `eq:projected-private` other than the current pulse: the earlier costs at the
gridded site `i`, and its older terms. -/
def residual (X Y : ℕ → ℕ → K) (n H δ s : ℕ) (i j : ℤ) : K :=
  (∑ u ∈ range s, tabC Y n u i *
      (tabX X n δ (s - u) j + tabX X n δ (s - u) (n + δ - s - i - j)))
    + ∑ y ∈ range (H - δ), tabX X n H y i *
        (tabC Y n (H - δ + s - y) j + tabC Y n (H - δ + s - y) (n + δ - s - i - j))

/-- **`eq:projected-private`** at a gridded position `i`, on probes `j` other than `0` and
`δ - s` modulo `d` whose third position is nonnegative:
`V_i^s (f j - f (j + s)) + residual = 0`.  At `δ > 0` the grid values of `Z^0` vanish. -/
theorem gridded_eq [CharZero K] (B : Band X Y n e H δ d t f)
    (pulse : δ ≠ 0 → ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    {s : ℕ}
    (lower : ∀ u < s, ∀ y : ℤ, 0 ≤ y → y ≤ n → ¬(d : ℤ) ∣ y → tabC Y n u y = 0)
    (reg : ∀ y : ℤ, ¬(d : ℤ) ∣ y → ¬(d : ℤ) ∣ y + s → tabC Y n s y = 0)
    {i j : ℤ} (grid : (d : ℤ) ∣ i) (i0 : 0 ≤ i) (i1 : i ≤ n) (j0 : 0 ≤ j) (j1 : j ≤ n)
    (l0 : 0 ≤ (n : ℤ) + δ - s - i - j) (l1 : (n : ℤ) + δ - s - i - j ≤ n)
    (ja : (j : ZMod d) ≠ 0) (jb : (j : ZMod d) ≠ δ - s) :
    tabC Y n s i * (f j - f ((j : ZMod d) + s)) + residual X Y n H δ s i j = 0 := by
  have width := B.width
  have : NeZero d := ⟨by omega⟩
  set l : ℤ := (n : ℤ) + δ - s - i - j with hl
  have ci : (i : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd i d).2 grid
  have cl : (l : ZMod d) = δ - ((j : ZMod d) + s) := by
    rw [hl]
    push_cast
    rw [(ZMod.natCast_eq_zero_iff n d).2 B.d_n, ci]
    ring
  have offj : ¬(d : ℤ) ∣ j := fun c => ja ((ZMod.intCast_zmod_eq_zero_iff_dvd j d).2 c)
  have offl : ¬(d : ℤ) ∣ l := fun c => jb <| by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd l d).2 c
    rw [cl, sub_eq_zero] at h
    rw [h, add_sub_cancel_right]
  have P := projected_full (s := s) (δ := δ) (H := H) (e := e) (n := n) B.X_skew B.Y_skew B.δ_le
    B.X_low B.Y_low B.pol (i := i) (j := j) (l := l)
    (by omega) i1 (by omega) j1 (by omega) l1 (by omega)
  have site : ∀ W A C : ℤ, 0 ≤ W → W ≤ n → ¬(d : ℤ) ∣ W →
      (∑ u ∈ range (s + 1), tabC Y n u W * (tabX X n δ (s - u) A + tabX X n δ (s - u) C))
        + ∑ y ∈ range (H - δ),
            tabX X n H y W * (tabC Y n (H - δ + s - y) A + tabC Y n (H - δ + s - y) C)
      = tabC Y n s W * (tabX X n δ 0 A + tabX X n δ 0 C) := by
    intro W A C W0 Wn offW
    rw [sum_range_succ, sum_eq_zero, sum_eq_zero (s := range (H - δ)), zero_add, add_zero,
      Nat.sub_self]
    · intro y hy
      rw [B.old_zero (mem_range.1 hy) offW, zero_mul]
    · intro u hu
      rw [lower u (mem_range.1 hu) W W0 Wn offW, zero_mul]
  -- the current values at the two private sites vanish
  have cur : ∀ W V : ℤ, 0 ≤ V → V ≤ n → ¬(d : ℤ) ∣ V →
      ((d : ℤ) ∣ W + s → δ ≠ 0 ∧ (V : ZMod d) = δ) → ¬(d : ℤ) ∣ W →
      tabC Y n s W * (tabX X n δ 0 V + tabX X n δ 0 i) = 0 := by
    intro W V V0 V1 offV h offW
    by_cases c : (d : ℤ) ∣ W + s
    · obtain ⟨δ0, hV⟩ := h c
      have fδ : f δ = 0 := by
        have := B.blank δ (by omega) (by omega)
        rwa [Int.cast_natCast] at this
      rw [B.actual V V0 V1 offV, hV, fδ, pulse δ0 i i0 i1 grid, add_zero, mul_zero]
    · rw [reg W offW c, zero_mul]
  have Vj : tabC Y n s j * (tabX X n δ 0 l + tabX X n δ 0 i) = 0 := by
    refine cur j l l0 l1 offl (fun c => ?_) offj
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).2 c
    rw [Int.cast_add, Int.cast_natCast] at h
    have e1 : (j : ZMod d) = -(s : ZMod d) := by linear_combination h
    refine ⟨fun δ0 => jb (by rw [e1, δ0, Nat.cast_zero, zero_sub]), ?_⟩
    rw [cl, e1, neg_add_cancel, sub_zero]
  have Vl : tabC Y n s l * (tabX X n δ 0 i + tabX X n δ 0 j) = 0 := by
    rw [add_comm]
    refine cur l j j0 j1 offj (fun c => ?_) offl
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).2 c
    rw [Int.cast_add, Int.cast_natCast, cl] at h
    have e1 : (j : ZMod d) = δ := by linear_combination -h
    exact ⟨fun δ0 => ja (by rw [e1, δ0, Nat.cast_zero]), e1⟩
  simp only [cyc] at P
  rw [site j l i j0 j1 offj, site l i j l0 l1 offl, Vj, Vl, add_zero, add_zero, sum_range_succ,
    Nat.sub_self, B.actual j j0 j1 offj, B.actual l l0 l1 offl, cl, B.odd, ← sub_eq_add_neg] at P
  unfold residual
  rw [← hl]
  linear_combination P

/-- A gridded value vanishes if on some finite set of probes the residuals of
`eq:projected-private` have sum zero and the multipliers do not. -/
theorem gridded_of_mean [CharZero K] (B : Band X Y n e H δ d t f)
    (pulse : δ ≠ 0 → ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    {s : ℕ}
    (lower : ∀ u < s, ∀ y : ℤ, 0 ≤ y → y ≤ n → ¬(d : ℤ) ∣ y → tabC Y n u y = 0)
    (reg : ∀ y : ℤ, ¬(d : ℤ) ∣ y → ¬(d : ℤ) ∣ y + s → tabC Y n s y = 0)
    {i : ℤ} (grid : (d : ℤ) ∣ i) (i0 : 0 ≤ i) (i1 : i ≤ n) (P : Finset ℤ)
    (adm : ∀ j ∈ P, 0 ≤ j ∧ j ≤ n ∧ 0 ≤ (n : ℤ) + δ - s - i - j ∧ (n : ℤ) + δ - s - i - j ≤ n ∧
      (j : ZMod d) ≠ 0 ∧ (j : ZMod d) ≠ δ - s)
    (mean : ∑ j ∈ P, residual X Y n H δ s i j = 0)
    (moving : ∑ j ∈ P, (f j - f ((j : ZMod d) + s)) ≠ 0) : tabC Y n s i = 0 := by
  have h : ∑ j ∈ P, (tabC Y n s i * (f j - f ((j : ZMod d) + s)) + residual X Y n H δ s i j)
      = 0 := sum_eq_zero fun j hj => by
    obtain ⟨a, b, c, c', u, v⟩ := adm j hj
    exact B.gridded_eq pulse lower reg grid i0 i1 a b c c' u v
  rw [sum_add_distrib, mean, add_zero, ← mul_sum] at h
  exact (mul_eq_zero.1 h).resolve_right moving

end Band

/-- The support of `V^u` in `eq:projected-band`: both indices on `d` up to the lag `t`, and above
it only the two positions of the permitted pair. -/
def BandAt (Y : ℕ → ℕ → K) (n d t u : ℕ) : Prop :=
  (u ≤ t → ∀ i : ℤ, tabC Y n u i ≠ 0 → (d : ℤ) ∣ i ∧ (d : ℤ) ∣ i + u) ∧
    (t < u → ∀ i : ℤ, tabC Y n u i ≠ 0 → i = (n : ℤ) - t ∨ i = (t : ℤ) - u)

/-- The post rows used in `subsec:projected-grid`: after the earlier costs, the regular positions
below `d - e` vanish at cost `s`. -/
def PostRows (Y : ℕ → ℕ → K) (n e d t : ℕ) : Prop :=
  ∀ s ≤ t + e, (∀ u < s, BandAt Y n d t u) → ∀ i : ℤ,
    ¬(d : ℤ) ∣ i → ¬(d : ℤ) ∣ i + s → i + e < d → tabC Y n s i = 0

/-- The gridded positions of `eq:projected-band`: at a cost off `d`, after the earlier costs, the
values at positions on `d` vanish, apart from the permitted site `n - t` above the lag. -/
def GriddedVanishing (Y : ℕ → ℕ → K) (n e d t : ℕ) : Prop :=
  ∀ s ≤ t + e, ¬d ∣ s → (∀ u < s, BandAt Y n d t u) → ∀ i : ℤ,
    (d : ℤ) ∣ i → (t < s → i ≠ (n : ℤ) - t) → tabC Y n s i = 0

namespace Band

variable {X Y : ℕ → ℕ → K} {n e H δ d t : ℕ} {f : ZMod d → K}

/-- The earlier costs vanish at nonnegative positions off `d`. -/
theorem lower_of_bandAt (B : Band X Y n e H δ d t f) {s : ℕ}
    (ih : ∀ u < s, BandAt Y n d t u) :
    ∀ u < s, ∀ y : ℤ, 0 ≤ y → y ≤ n → ¬(d : ℤ) ∣ y → tabC Y n u y = 0 := by
  intro u us y y0 _ off
  by_contra c
  rcases le_or_gt u t with h | h
  · exact off ((ih u us).1 h y c).1
  · rcases (ih u us).2 h y c with rfl | rfl
    · exact off ((Int.natCast_dvd_natCast.2 B.d_n).sub (Int.natCast_dvd_natCast.2 B.d_t))
    · omega

/-- **`eq:projected-band`** by induction on the cost, from the post rows and the gridded
positions. -/
theorem bandAt [CharZero K] (B : Band X Y n e H δ d t f) (post : PostRows Y n e d t)
    (gridded : GriddedVanishing Y n e d t) : ∀ s ≤ t + e, BandAt Y n d t s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s IH =>
    intro se
    have ih : ∀ u < s, BandAt Y n d t u := fun u hu => IH u hu (by omega)
    have width := B.width
    have reg : ∀ y : ℤ, ¬(d : ℤ) ∣ y → ¬(d : ℤ) ∣ y + s → tabC Y n s y = 0 :=
      B.regular (B.lower_of_bandAt ih) (post s se ih)
    have dn : (d : ℤ) ∣ n := Int.natCast_dvd_natCast.2 B.d_n
    have dt : (d : ℤ) ∣ t := Int.natCast_dvd_natCast.2 B.d_t
    have split : ∀ i : ℤ, tabC Y n s i ≠ 0 → (d : ℤ) ∣ i ∨ (d : ℤ) ∣ i + s := fun i h => by
      by_contra c
      rw [not_or] at c
      exact h (reg i c.1 c.2)
    have refl : ∀ i : ℤ, tabC Y n s i ≠ 0 → (d : ℤ) ∣ i + s →
        (d : ℤ) ∣ (n : ℤ) - s - i ∧ tabC Y n s ((n : ℤ) - s - i) ≠ 0 := by
      intro i h c
      refine ⟨?_, fun z => h (by rw [B.V_skew, z, neg_zero])⟩
      rw [sub_sub, add_comm (s : ℤ)]
      exact dn.sub c
    refine ⟨fun st i h => ?_, fun ts i h => ?_⟩
    · by_cases ds : d ∣ s
      · have ds' : (d : ℤ) ∣ s := Int.natCast_dvd_natCast.2 ds
        rcases split i h with c | c
        · exact ⟨c, c.add ds'⟩
        · refine ⟨?_, c⟩
          have := c.sub ds'
          rwa [add_sub_cancel_right] at this
      · exfalso
        have none : ∀ y : ℤ, (d : ℤ) ∣ y → tabC Y n s y = 0 := fun y hy =>
          gridded s se ds ih y hy fun c => absurd c (by omega)
        rcases split i h with c | c
        · exact h (none i c)
        · obtain ⟨c', h'⟩ := refl i h c
          exact h' (none _ c')
    · have ds : ¬d ∣ s := fun c => by
        have h1 := Nat.dvd_sub c B.d_t
        have := Nat.le_of_dvd (by omega) h1
        omega
      have only : ∀ y : ℤ, (d : ℤ) ∣ y → tabC Y n s y ≠ 0 → y = (n : ℤ) - t :=
        fun y hy h => by_contra fun c => h (gridded s se ds ih y hy fun _ => c)
      rcases split i h with c | c
      · exact Or.inl (only i c h)
      · obtain ⟨c', h'⟩ := refl i h c
        have := only _ c' h'
        exact Or.inr (by omega)

/-- **`eq:projected-band`.**  `V^s = Y'` on the total `n + s` is supported on both `d`-axes for
`0 ≤ s ≤ t`; and for `0 < j ≤ e` an entry of `Y'` on the total `n + t + j` vanishes unless one of
its indices is `t`. -/
theorem projected_band [CharZero K] (B : Band X Y n e H δ d t f) (post : PostRows Y n e d t)
    (gridded : GriddedVanishing Y n e d t) :
    (∀ s ≤ t, ∀ I J : ℕ, I + J = n + s → Y I J ≠ 0 → d ∣ I ∧ d ∣ J) ∧
      (∀ j, 0 < j → j ≤ e → ∀ I J : ℕ, I + J = n + t + j → Y I J ≠ 0 → I = t ∨ J = t) := by
  have entry : ∀ s I J : ℕ, I + J = n + s → tabC Y n s ((n : ℤ) - I) = Y I J := by
    intro s I J h
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    congr 2 <;> omega
  refine ⟨fun s st I J h hY => ?_, fun j j0 je I J h hY => ?_⟩
  · have b := (B.bandAt post gridded s (by omega)).1 st ((n : ℤ) - I) (by rwa [entry s I J h])
    have dn : (d : ℤ) ∣ n := Int.natCast_dvd_natCast.2 B.d_n
    constructor
    · have := dn.sub b.1
      rw [sub_sub_cancel] at this
      exact Int.natCast_dvd_natCast.1 this
    · have := b.2
      rw [show (n : ℤ) - I + s = J by omega] at this
      exact Int.natCast_dvd_natCast.1 this
  · have h' : I + J = n + (t + j) := by omega
    rcases (B.bandAt post gridded (t + j) (by omega)).2 (by omega) ((n : ℤ) - I)
      (by rwa [entry _ I J h']) with c | c
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end Band

end SkewExistenceAyb.TermWindows
