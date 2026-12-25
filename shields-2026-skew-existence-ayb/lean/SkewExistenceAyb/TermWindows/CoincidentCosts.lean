/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.LongPure
import SkewExistenceAyb.Layers.WholeLayerAnchor

/-!
# The gridded positions at `H = t`

The paragraph "At `H = t`" of `subsec:projected-grid`, at a cost `s ≤ t + e` with `d ∤ s`;
`R = t - δ`, `V = Y'` on the total `n + s`.

* `LagSetting`, `LagCarrier` : the carriers, and the earlier costs at one cost;
* `LagCarrier.subst` : a change of variable of order `s > R` keeps the setting;
* `LagCarrier.exists_anchor` : the postcomposition `V^s_L = V^s_{L+p}`;
* `LagCarrier.anchor_at_R` : the same anchor at `s = R`, with no change of variable;
* `LagCarrier.Z_step` : the two-probe subtraction;
* `LagCarrier.safe_zero` : `eq:safe-terminal-zeros`, from the mean over a class of probes;
* `LagCarrier.coincident` : `eq:projected-coincident`;
* `LagCarrier.griddedAt_of_anchor` : every gridded position, for `R ≤ s`;
* `LagCarrier.griddedAt_below` : the same below `R`;
* `LagCarrier.griddedAt_lag` : every cost, from the three ranges.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers
open PowerSeries (coeff)

variable {K : Type*} [Field K]

/-- Below the total `N + s` the change of variable of order `s` moves nothing on a table which
vanishes below the total `N`. -/
private theorem substXY_below (θ : K) {s : ℕ} (s1 : 1 ≤ s) {M : ℕ → ℕ → K} {N i j : ℕ}
    (below : ∀ a b, a + b < N → M a b = 0) (ij : i + j < N + s) :
    substXY (shift θ s) M i j = M i j := by
  have h0 := constantCoeff_shift θ s
  have h1 := coeff_one_shift θ s1
  rw [substXY, sum_eq_single i, sum_eq_single j, powC_self h0 h1, powC_self h0 h1, one_mul,
    one_mul]
  · intro b hb ne
    rw [mem_range] at hb
    rcases lt_or_ge j (b + s) with c | c
    · rw [powC_shift θ s c, ite_eq_right (Ne.symm ne), mul_zero, zero_mul]
    · rw [below i b (by omega), mul_zero]
  · exact fun c => absurd (mem_range.2 (by omega)) c
  · intro a ha ne
    rw [mem_range] at ha
    refine sum_eq_zero fun b hb => ?_
    rw [mem_range] at hb
    rcases lt_or_ge i (a + s) with c | c
    · rw [powC_shift θ s c, ite_eq_right (Ne.symm ne), zero_mul, zero_mul]
    · rw [below a b (by omega), mul_zero]
  · exact fun c => absurd (mem_range.2 (by omega)) c

/-- The fresh coefficient of the change of variable of order `s`, on a table which vanishes below
the total `n`. -/
private theorem subst_fresh (θ : K) {s : ℕ} (s1 : 1 ≤ s) {M : ℕ → ℕ → K} {n i : ℕ} (hi : i ≤ n)
    (below : ∀ a b, a + b < n → M a b = 0) (src : s ≤ n - i → M (n - i - s) (i + s) = 0) :
    substXY (shift θ s) M (n - i) (i + s) = M (n - i) (i + s) + θ * i * M (n - i) i := by
  have F := substXY_fresh (φ := shift θ s) (ψ := PowerSeries.X) (constantCoeff_shift θ s)
    PowerSeries.constantCoeff_X (coeff_one_shift θ s1) PowerSeries.coeff_one_X (r := s) s1 (δ := θ)
    (fun k hk => by
      rw [coeff_shift, PowerSeries.coeff_X, ite_eq_right (show k ≠ s + 1 by omega), add_zero])
    (by rw [coeff_shift, PowerSeries.coeff_X, ite_eq_right (show s + 1 ≠ 1 by omega),
      ite_eq_left rfl])
    (M := M) (m := n) (Q := i) hi below src
  rwa [substXY_X, sub_eq_iff_eq_add'] at F

/-- The setting of the paragraph "At `H = t`", independent of the cost.  `a_x = X (n - t - x) x`
is the
older leading carrier, of period `p`; `C_i = V^0_i = Y (n - i) i` the leading carrier of `Y`, of
period `L`, nonzero at the lag `t`. -/
structure LagSetting (X Y : ℕ → ℕ → K) (n e δ d t p L Q : ℕ) (f : ZMod d → K) : Prop where
  band : Band X Y n e t δ d t f
  d_L : d ∣ L
  L_p : L ∣ p
  p_m : p ∣ n - t
  p_Q : p ∣ Q
  Q_pos : 0 < Q
  big : 2 * Q + p ≤ n - t
  t_pos : 0 < t
  tL : t + e < L
  below : ∀ x < t, ∀ y, Y x y = 0
  X_zero : ∀ a, X a 0 = 0
  old : ∀ a b, X a b ≠ 0 → a + b < n - δ → L ∣ a ∧ L ∣ b
  col_supp : ∀ u, X (n - t - u) u ≠ 0 → p ∣ u
  col_gen : AddSubgroup.closure
    {z : ZMod ((n - t) / p) | ∃ i, i < (n - t) / p ∧ X (n - t - i * p) (i * p) ≠ 0 ∧
      (i : ZMod ((n - t) / p)) = z} = ⊤
  lead : X (n - t - Q) Q ≠ 0
  pivot : tabC Y n 0 t ≠ 0
  C_period : ∀ x : ℕ, 0 < x → x + L < n → tabC Y n 0 ((x + L : ℕ) : ℤ) = tabC Y n 0 x
  pulse : δ ≠ 0 → ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0

/-- The setting at one cost `s` off `d`, after the earlier costs. -/
structure LagCarrier (X Y : ℕ → ℕ → K) (n e δ d t s p L Q : ℕ) (f : ZMod d → K) : Prop
    extends LagSetting X Y n e δ d t p L Q f where
  upto : s ≤ t + e
  foreign : ¬d ∣ s
  ih : ∀ u < s, BandAt Y n d t u
  regular : ∀ y : ℤ, ¬(d : ℤ) ∣ y → ¬(d : ℤ) ∣ y + s → tabC Y n s y = 0

namespace LagCarrier

variable {X Y : ℕ → ℕ → K} {n e δ d t s p L Q : ℕ} {f : ZMod d → K}

/-- The elementary size relations of the setting. -/
theorem sizes (S : LagCarrier X Y n e δ d t s p L Q f) :
    0 < p ∧ L ≤ p ∧ d ≤ t ∧ 2 * e + δ + 3 ≤ d ∧ 3 * p ≤ n - t ∧ d ∣ p ∧ 0 < s := by
  have p0 := Nat.pos_of_dvd_of_pos S.p_Q S.Q_pos
  have pQ := Nat.le_of_dvd S.Q_pos S.p_Q
  have big := S.big
  refine ⟨p0, Nat.le_of_dvd p0 S.L_p, Nat.le_of_dvd S.t_pos S.band.d_t, S.band.width, by omega,
    S.d_L.trans S.L_p, Nat.pos_of_ne_zero fun h => S.foreign (h ▸ dvd_zero d)⟩

/-- Entries of `Y` with second exponent below the lag vanish. -/
private theorem row (S : LagCarrier X Y n e δ d t s p L Q f) (a b : ℕ) (h : b < t) :
    Y a b = 0 := by
  rw [S.band.Y_skew, S.below b h, neg_zero]

/-- An older cost strictly between the carrier and `R` is absent. -/
theorem older_zero (S : LagCarrier X Y n e δ d t s p L Q f) {y : ℕ} (y0 : 0 < y)
    (yR : y < t - δ) (W : ℤ) : tabX X n t y W = 0 := by
  unfold tabX zent
  split_ifs with c
  swap
  · rfl
  by_contra h
  have big := S.big
  have tL := S.tL
  have Q0 := S.Q_pos
  have sum : ((n : ℤ) - W).toNat + (W + y - t).toNat = n - t + y := by omega
  obtain ⟨a, b⟩ := S.old _ _ h (by omega)
  have h1 := dvd_add a b
  rw [sum] at h1
  have h2 := (Nat.dvd_add_right (S.L_p.trans S.p_m)).1 h1
  have := Nat.le_of_dvd y0 h2
  omega

/-- A nonzero leading older value at a position sits one active shift past `t`. -/
theorem col_ne (S : LagCarrier X Y n e δ d t s p L Q f) {k : ℕ} (h : tabX X n t 0 k ≠ 0) :
    t + p ≤ k ∧ k + p ≤ n ∧ p ∣ k - t ∧ X (n - t - (k - t)) (k - t) ≠ 0 := by
  unfold tabX zent at h
  split_ifs at h with c
  swap
  · exact absurd rfl h
  obtain ⟨c1, c2⟩ := c
  have big := S.big
  have Q0 := S.Q_pos
  have tk : t ≤ k := by omega
  have kn : k ≤ n := by omega
  have e1 : ((n : ℤ) - k).toNat = n - t - (k - t) := by omega
  have e2 : ((k : ℤ) + (0 : ℕ) - t).toNat = k - t := by omega
  rw [e1, e2] at h
  have dv := S.col_supp _ h
  have pos : 0 < k - t := by
    refine Nat.pos_of_ne_zero fun z => h ?_
    rw [z]
    exact S.X_zero _
  have lt : k - t < n - t := by
    refine lt_of_le_of_ne (by omega) fun z => h ?_
    rw [z, Nat.sub_self, S.band.X_skew, S.X_zero, neg_zero]
  have le1 := Nat.le_of_dvd pos dv
  have le2 := Nat.le_of_dvd (by omega : 0 < n - t - (k - t)) (Nat.dvd_sub S.p_m dv)
  exact ⟨by omega, by omega, dv, h⟩

/-- The leading older value at `t + x`. -/
theorem col_eq (_S : LagCarrier X Y n e δ d t s p L Q f) {x : ℕ} (h : t + x ≤ n) :
    tabX X n t 0 ((t + x : ℕ) : ℤ) = X (n - t - x) x := by
  unfold tabX zent
  rw [ite_eq_left (by omega)]
  congr 1 <;> omega

/-- The leading older value is zero at a position which is not `t` modulo `p`. -/
theorem col_zero (S : LagCarrier X Y n e δ d t s p L Q f) {W : ℤ} (h : ¬(p : ℤ) ∣ W - t) :
    tabX X n t 0 W = 0 := by
  unfold tabX zent
  split_ifs with c
  swap
  · rfl
  by_contra ne
  have big := S.big
  have e1 : ((n : ℤ) - W).toNat = n - t - (W - t).toNat := by omega
  have e2 : (W + (0 : ℕ) - t).toNat = (W - t).toNat := by omega
  rw [e1, e2] at ne
  have := Int.natCast_dvd_natCast.2 (S.col_supp _ ne)
  rw [Int.toNat_of_nonneg (by omega)] at this
  exact h this

/-- An earlier cost off `d` vanishes at every position on `d`, other than `n - t`. -/
theorem lower_grid (S : LagCarrier X Y n e δ d t s p L Q f) {u : ℕ} (us : u < s)
    (off : ¬d ∣ u) {i : ℤ} (grid : (d : ℤ) ∣ i) (ne : i ≠ (n : ℤ) - t) : tabC Y n u i = 0 := by
  by_contra c
  rcases le_or_gt u t with h | h
  · exact off (Int.natCast_dvd_natCast.1 (by simpa using ((S.ih u us).1 h i c).2.sub grid))
  · rcases (S.ih u us).2 h i c with e1 | e1
    · exact ne e1
    · have h1 : (d : ℤ) ∣ (t : ℤ) - u := e1 ▸ grid
      have h2 := (Int.natCast_dvd_natCast.2 S.band.d_t).sub h1
      rw [sub_sub_cancel] at h2
      exact off (Int.natCast_dvd_natCast.1 h2)

/-- The leading list of `Y` is supported on `d`. -/
theorem C_grid (S : LagCarrier X Y n e δ d t s p L Q f) {i : ℤ} (h : tabC Y n 0 i ≠ 0) :
    (d : ℤ) ∣ i :=
  ((S.ih 0 S.sizes.2.2.2.2.2.2).1 (Nat.zero_le _) i h).1

/-! ### The postcomposition -/

/-- **A change of variable of order `s` keeps the setting**: it moves neither table below the
total of the current cost. -/
theorem subst (S : LagCarrier X Y n e δ d t s p L Q f) (above : t < s + δ) (θ : K) :
    LagCarrier (substXY (shift θ s) X) (substXY (shift θ s) Y) n e δ d t s p L Q f ∧
      (∀ i j, i + j < n + s → substXY (shift θ s) Y i j = Y i j) ∧
      ∀ i j, i + j < n - t + s → substXY (shift θ s) X i j = X i j := by
  obtain ⟨p0, Lp, dt, width, m3, dp, s0⟩ := S.sizes
  have h0 := constantCoeff_shift θ s
  have h1 := coeff_one_shift θ (show 1 ≤ s from s0)
  have tL := S.tL
  have upto := S.upto
  set X' := substXY (shift θ s) X with hX'
  set Y' := substXY (shift θ s) Y with hY'
  have big := S.big
  have eqY : ∀ i j, i + j < n + s → Y' i j = Y i j := fun i j h =>
    substXY_below θ s0 S.band.Y_low h
  have eqX : ∀ i j, i + j < n - t + s → X' i j = X i j := fun i j h =>
    substXY_below θ s0 S.band.X_low h
  have eC : ∀ u < s, ∀ i : ℤ, tabC Y' n u i = tabC Y n u i := by
    intro u us i
    unfold tabC zent
    split_ifs with c
    swap
    · rfl
    exact eqY _ _ (by omega)
  have eZ : ∀ j : ℤ, tabX X' n δ 0 j = tabX X n δ 0 j := by
    intro j
    unfold tabX zent
    split_ifs with c
    swap
    · rfl
    have := S.band.δ_le
    exact eqX _ _ (by omega)
  have eA : ∀ u, X' (n - t - u) u = X (n - t - u) u := by
    intro u
    rcases le_or_gt u (n - t) with h | h
    · exact eqX _ _ (by omega)
    · rw [show n - t - u = 0 by omega, hX', Layers.substXY_row_zero _ _ fun j => by
        rw [S.band.X_skew, S.X_zero, neg_zero], S.band.X_skew, S.X_zero, neg_zero]
  have X0 : ∀ a, X' a 0 = 0 := by
    intro a
    rw [hX', Layers.substXY_skew _ _ S.band.X_skew, Layers.substXY_row_zero _ _ (fun j => by
      rw [S.band.X_skew, S.X_zero, neg_zero]), neg_zero]
  have Ylow : ∀ i j, i + j < n → Y' i j = 0 := fun i j h => substXY_eq_zero S.band.Y_low h
  have below : ∀ x < t, ∀ y, Y' x y = 0 := by
    intro x xt y
    refine sum_eq_zero fun a ha => sum_eq_zero fun b _ => ?_
    rw [mem_range] at ha
    rw [S.below a (by omega), mul_zero]
  have B : Band X' Y' n e t δ d t f :=
    { X_skew := Layers.substXY_skew _ _ S.band.X_skew
      Y_skew := Layers.substXY_skew _ _ S.band.Y_skew
      X_low := fun i j h => substXY_eq_zero S.band.X_low h
      Y_low := Ylow
      pol := fun a ha b hb c hc => polarized_subst h0 X Y S.band.pol ha hb hc
      δ_le := S.band.δ_le
      d_n := S.band.d_n
      d_t := S.band.d_t
      width := S.band.width
      odd := S.band.odd
      blank := S.band.blank
      least := S.band.least
      actual := fun j j0 j1 off => (eZ j).trans (S.band.actual j j0 j1 off)
      old := fun a b ne h => by
        have := S.band.δ_le
        rw [eqX a b (by omega)] at ne
        exact S.band.old a b ne h }
  -- the current cost at the regular positions
  have dn : (d : ℤ) ∣ n := Int.natCast_dvd_natCast.2 S.band.d_n
  have reg0 : ∀ y : ℕ, y ≤ n → ¬(d : ℤ) ∣ y → ¬(d : ℤ) ∣ (y : ℤ) + s → tabC Y' n s y = 0 := by
    intro y yn oy oys
    have src : s ≤ n - y → Y (n - y - s) (y + s) = 0 := by
      intro h
      by_contra ne
      apply oys
      have : tabC Y n 0 ((y + s : ℕ) : ℤ) ≠ 0 := by
        unfold tabC zent
        rw [ite_eq_left (by omega)]
        convert ne using 2 <;> omega
      exact_mod_cast S.C_grid this
    have C0 : Y (n - y) y = 0 := by
      by_contra ne
      apply oy
      refine S.C_grid (i := (y : ℤ)) ?_
      unfold tabC zent
      rw [ite_eq_left (by omega)]
      convert ne using 2 <;> omega
    have e1 : ∀ M : ℕ → ℕ → K, tabC M n s y = M (n - y) (y + s) := by
      intro M
      unfold tabC zent
      rw [ite_eq_left (by omega)]
      congr 1
      omega
    have F := subst_fresh θ s0 yn S.band.Y_low src
    rw [C0, mul_zero, add_zero] at F
    rw [e1]
    refine F.trans ?_
    rw [← e1 Y]
    exact S.regular y oy oys
  have reg : ∀ y : ℤ, ¬(d : ℤ) ∣ y → ¬(d : ℤ) ∣ y + s → tabC Y' n s y = 0 := by
    intro y oy oys
    rcases lt_or_ge y 0 with neg | y0
    · set y' : ℤ := (n : ℤ) - s - y with hy'
      rw [B.V_skew, ← hy', neg_eq_zero]
      rcases le_or_gt y' n with h | h
      · have c : y' = (y'.toNat : ℤ) := by omega
        rw [c]
        refine reg0 _ (by omega) ?_ ?_
        · rw [← c]
          intro hd
          apply oys
          have := dn.sub hd
          rwa [show (n : ℤ) - y' = y + s by omega] at this
        · rw [← c]
          intro hd
          apply oy
          have := dn.sub hd
          rwa [show (n : ℤ) - (y' + s) = y by omega] at this
      · unfold tabC
        exact zent_neg_left _ (by omega)
    rcases le_or_gt y n with h | h
    · have c : y = (y.toNat : ℤ) := by omega
      rw [c] at oy oys ⊢
      exact reg0 _ (by omega) oy oys
    · unfold tabC
      exact zent_neg_left _ (by omega)
  refine ⟨{ S with
    band := B
    below := below
    X_zero := X0
    old := fun a b ne h => by
      have := S.band.δ_le
      rw [eqX a b (by omega)] at ne
      exact S.old a b ne h
    col_supp := fun u ne => S.col_supp u (by rwa [eA] at ne)
    col_gen := by simpa only [eA] using S.col_gen
    lead := by rw [eA]; exact S.lead
    pivot := by rw [eC 0 s0]; exact S.pivot
    C_period := fun x x0 xn => by rw [eC 0 s0, eC 0 s0]; exact S.C_period x x0 xn
    pulse := fun h k k0 k1 kd => (eZ k).trans (S.pulse h k k0 k1 kd)
    ih := fun u us => by
      have := S.ih u us
      unfold BandAt at this ⊢
      simpa only [eC u us] using this
    regular := reg }, eqY, eqX⟩

/-! ### The leading carrier -/

/-- The leading list of `Y` at moves by multiples of `L`. -/
theorem C_mul (S : LagCarrier X Y n e δ d t s p L Q f) {x : ℕ} (x0 : 0 < x) (k : ℕ)
    (h : x + k * L < n) : tabC Y n 0 ((x + k * L : ℕ) : ℤ) = tabC Y n 0 x := by
  induction k with
  | zero => rw [zero_mul, add_zero]
  | succ k ih =>
    rw [add_mul, one_mul, ← add_assoc] at h ⊢
    rw [S.C_period _ (by omega) h, ih (by omega)]

/-- Every move of the lag by a multiple of `L` is active. -/
theorem C_lag (S : LagCarrier X Y n e δ d t s p L Q f) {x : ℕ} (dv : L ∣ x) (h : t + x < n) :
    tabC Y n 0 ((t + x : ℕ) : ℤ) ≠ 0 := by
  obtain ⟨k, rfl⟩ := dv
  rw [mul_comm] at h ⊢
  rw [S.C_mul S.t_pos k h]
  exact S.pivot

/-- The zero-phase lift `L` is active: the leading list is odd about the lag. -/
theorem C_L (S : LagCarrier X Y n e δ d t s p L Q f) : tabC Y n 0 (L : ℤ) ≠ 0 := by
  obtain ⟨p0, Lp, dt, width, m3, dp, s0⟩ := S.sizes
  have tL := S.tL
  have h := S.C_lag (x := n - t - L) (Nat.dvd_sub (S.L_p.trans S.p_m) dvd_rfl) (by omega)
  rw [S.band.V_skew, show (n : ℤ) - (0 : ℕ) - L = ((t + (n - t - L) : ℕ) : ℤ) by omega]
  exact neg_ne_zero.2 h

/-- The leading list vanishes at zero. -/
theorem C_zero (S : LagCarrier X Y n e δ d t s p L Q f) : tabC Y n 0 0 = 0 := by
  unfold tabC zent
  split_ifs
  · rw [S.band.Y_skew, S.below _ (by have := S.t_pos; omega), neg_zero]
  · rfl

/-- The older leading value vanishes at the positions on `pℤ`. -/
theorem col_grid_zero (S : LagCarrier X Y n e δ d t s p L Q f) {W : ℤ} (h : (p : ℤ) ∣ W) :
    tabX X n t 0 W = 0 := by
  refine S.col_zero fun c => ?_
  have h1 := h.sub c
  rw [sub_sub_cancel] at h1
  have h2 := Nat.le_of_dvd S.t_pos (Int.natCast_dvd_natCast.1 h1)
  have := S.sizes.2.1
  have := S.tL
  omega

/-- The older leading value vanishes at the lag. -/
theorem col_lag (S : LagCarrier X Y n e δ d t s p L Q f) : tabX X n t 0 (t : ℤ) = 0 := by
  unfold tabX zent
  split_ifs
  · rw [show ((t : ℤ) + (0 : ℕ) - t).toNat = 0 by omega]
    exact S.X_zero _
  · rfl

/-- The older leading value vanishes at the positions below `t + p`. -/
theorem col_small (S : LagCarrier X Y n e δ d t s p L Q f) {k : ℕ} (h : k < p) :
    tabX X n t 0 k = 0 := by
  by_contra c
  have := (S.col_ne c).1
  omega

/-- A nonzero older leading value sits at an active site. -/
theorem col_active (S : LagCarrier X Y n e δ d t s p L Q f) {k : ℕ}
    (h : tabX X n t 0 k ≠ 0) : tabC Y n 0 k ≠ 0 := by
  obtain ⟨a, b, c, -⟩ := S.col_ne h
  have := S.sizes.1
  have := S.C_lag (x := k - t) (S.L_p.trans c) (by omega)
  rwa [show t + (k - t) = k by omega] at this

/-- A list on the cycle of length `M = (n - t) / p` which is unchanged under every fitting active
step of the older carrier is constant: the complementary active steps close the cycle. -/
theorem cycle_const (S : LagCarrier X Y n e δ d t s p L Q f) (h : ℕ → K)
    (hstep : ∀ κ k, tabX X n t 0 ((t + κ * p : ℕ) : ℤ) ≠ 0 → k + κ < (n - t) / p →
      h (k + κ) = h k) : ∀ k < (n - t) / p, h k = h 0 := by
  obtain ⟨p0, Lp, dt, width, m3, dp, s0⟩ := S.sizes
  intro k hk
  set M : ℕ := (n - t) / p with hM
  have Mp : M * p = n - t := Nat.div_mul_cancel S.p_m
  have : NeZero M := ⟨by omega⟩
  have fits : ∀ κ < M, κ * p + p ≤ n - t := fun κ hκ => by
    have := Nat.mul_le_mul_right p (show κ + 1 ≤ M from hκ)
    rwa [add_mul, one_mul, Mp] at this
  have hconst := eq_of_closure_eq_top_of_add_invariant (f := fun z : ZMod M => h z.val)
    S.col_gen (by
      rintro w ⟨κ, κM, ne, rfl⟩ z
      have zM := z.val_lt
      have fκ := fits κ κM
      have A : tabX X n t 0 ((t + κ * p : ℕ) : ℤ) ≠ 0 := by
        rwa [S.col_eq (x := κ * p) (by omega)]
      have κ0 : 0 < κ := Nat.pos_of_ne_zero fun c => by
        rw [c, zero_mul, Nat.sub_zero, S.X_zero] at ne
        exact ne rfl
      have hv : (z + (κ : ZMod M)).val = (z.val + κ) % M := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
      change h (z + (κ : ZMod M)).val = h z.val
      rw [hv]
      rcases lt_or_ge (z.val + κ) M with c | c
      · rw [Nat.mod_eq_of_lt c]
        exact hstep κ _ A c
      · rw [Nat.mod_eq_sub_mod c, Nat.mod_eq_of_lt (by omega)]
        have h1 := fits (M - κ) (by omega)
        have e : (M - κ) * p = n - t - κ * p := by rw [Nat.sub_mul, Mp]
        have A' : tabX X n t 0 ((t + (M - κ) * p : ℕ) : ℤ) ≠ 0 := by
          rw [S.col_eq (x := (M - κ) * p) (by omega), e,
            show n - t - (n - t - κ * p) = κ * p by omega, S.band.X_skew]
          exact neg_ne_zero.2 ne
        have := hstep (M - κ) (z.val + κ - M) A' (by omega)
        rw [← this]
        congr 1
        omega)
  have h0 := hconst (k : ZMod M) 0
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hk, ZMod.val_zero] using h0

/-! ### The anchors -/

/-- Below `R = t - δ` the anchor `L` has the `p`-step, by the pure comparison. -/
theorem low_step [CharZero K] (S : LagCarrier X Y n e δ d t s p L Q f) {u : ℕ}
    (uR : u < t - δ) : tabC Y n u ((L : ℤ) + p) = tabC Y n u L := by
  obtain ⟨p0, Lp, dt, width, m3, dp, s0⟩ := S.sizes
  have tL := S.tL
  have t0 := S.t_pos
  refine S.band.long_pure_step (by omega) S.L_p S.p_m S.p_Q S.Q_pos S.big (by omega) S.X_zero
    S.old S.col_supp S.col_gen S.lead (by omega) uR (by omega) (by omega) (by omega) (by omega)
    fun h => ?_
  have h1 := h.1
  have pm : (p : ℤ) ∣ (n : ℤ) - t := by
    have := Int.natCast_dvd_natCast.2 S.p_m
    rwa [Nat.cast_sub (by omega)] at this
  have h2 := h1.sub pm
  rw [show (n : ℤ) - L - ((n : ℤ) - t) = (t : ℤ) - L by ring] at h2
  have h3 := ((Int.natCast_dvd_natCast.2 S.L_p).trans h2).add (dvd_refl (L : ℤ))
  rw [sub_add_cancel] at h3
  have := Nat.le_of_dvd t0 (Int.natCast_dvd_natCast.1 h3)
  omega

/-- **The postcomposition** `V^s_L = V^s_{L+p}`: its slope is `p C_L`. -/
theorem exists_anchor [CharZero K] (S : LagCarrier X Y n e δ d t s p L Q f) :
    ∃ θ : K, tabC (substXY (shift θ s) Y) n s ((L : ℤ) + p)
      = tabC (substXY (shift θ s) Y) n s L := by
  obtain ⟨p0, Lp, dt, width, m3, dp, s0⟩ := S.sizes
  have tL := S.tL
  have value : ∀ (θ : K) (i : ℕ), i + s ≤ n → d ∣ i →
      tabC (substXY (shift θ s) Y) n s i = tabC Y n s i + θ * i * tabC Y n 0 i := by
    intro θ i hi di
    have src : s ≤ n - i → Y (n - i - s) (i + s) = 0 := by
      intro h
      by_contra ne
      apply S.foreign
      have : tabC Y n 0 ((i + s : ℕ) : ℤ) ≠ 0 := by
        unfold tabC zent
        rw [ite_eq_left (by omega)]
        convert ne using 2 <;> omega
      have := Int.natCast_dvd_natCast.1 (S.C_grid this)
      exact (Nat.dvd_add_right di).1 this
    have e1 : ∀ M : ℕ → ℕ → K, tabC M n s i = M (n - i) (i + s) := by
      intro M
      unfold tabC zent
      rw [ite_eq_left (by omega)]
      congr 1
      omega
    have e0 : tabC Y n 0 i = Y (n - i) i := by
      unfold tabC zent
      rw [ite_eq_left (by omega)]
      congr 1
      omega
    rw [e1, e1, e0, subst_fresh θ s0 (by omega) S.band.Y_low src]
  have big := S.big
  have upto := S.upto
  have pQ := Nat.le_of_dvd S.Q_pos S.p_Q
  have CL : tabC Y n 0 ((L + p : ℕ) : ℤ) = tabC Y n 0 L := by
    obtain ⟨k, hk⟩ := S.L_p
    have h := S.C_mul (x := L) (by omega) k (by rw [mul_comm, ← hk]; omega)
    rwa [mul_comm k, ← hk] at h
  refine ⟨(tabC Y n s L - tabC Y n s ((L + p : ℕ) : ℤ)) / (p * tabC Y n 0 L), ?_⟩
  rw [show (L : ℤ) + p = ((L + p : ℕ) : ℤ) by push_cast; rfl,
    value _ (L + p) (by omega) (dvd_add S.d_L dp), value _ L (by omega) S.d_L, CL]
  have h1 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
  have h2 := S.C_L
  push_cast
  field_simp
  ring

/-! ### The equation at a gridded position -/

/-- The regular positions at the earlier costs. -/
theorem reg_lt (S : LagCarrier X Y n e δ d t s p L Q f) {r : ℕ} (rs : r < s) (y : ℤ)
    (oy : ¬(d : ℤ) ∣ y) (oyr : ¬(d : ℤ) ∣ y + r) : tabC Y n r y = 0 := by
  by_contra c
  rcases le_or_gt r t with h | h
  · exact oy ((S.ih r rs).1 h y c).1
  · rcases (S.ih r rs).2 h y c with rfl | rfl
    · exact oy ((Int.natCast_dvd_natCast.2 S.band.d_n).sub (Int.natCast_dvd_natCast.2 S.band.d_t))
    · exact oyr (by rw [sub_add_cancel]; exact Int.natCast_dvd_natCast.2 S.band.d_t)

/-- Only the leading older carrier precedes the pulse. -/
theorem old_sum (S : LagCarrier X Y n e δ d t s p L Q f) (i : ℤ) (g : ℕ → K) :
    ∑ y ∈ range (t - δ), tabX X n t y i * g y = tabX X n t 0 i * g 0 := by
  obtain ⟨p0, Lp, dt, width, m3, dp, s0⟩ := S.sizes
  refine sum_eq_single_of_mem 0 (mem_range.2 (by omega)) fun y hy y0 => ?_
  rw [S.older_zero (Nat.pos_of_ne_zero y0) (mem_range.1 hy), zero_mul]

/-- `eq:projected-private` at a gridded position with no older term, with the landings of the two
differences. -/
theorem private_eq [CharZero K] (S : LagCarrier X Y n e δ d t s p L Q f) {r : ℕ} (rs : r ≤ s)
    {i j : ℤ} (grid : (d : ℤ) ∣ i) (i0 : 0 ≤ i) (j0 : 0 ≤ j)
    (fit : i + j + r ≤ (n : ℤ) + δ) (i1 : i ≤ n) (j1 : j ≤ n)
    (l1 : (δ : ℤ) ≤ r + i + j)
    (ja : (j : ZMod d) ≠ 0) (jb : (j : ZMod d) ≠ δ - r) (col : tabX X n t 0 i = 0) :
    tabC Y n r i * (f j - f ((j : ZMod d) + r))
      + ∑ u ∈ range r, tabC Y n u i *
          (tabX X n δ (r - u) j - tabX X n δ (r - u) (j + i + u)) = 0 := by
  have lower := S.band.lower_of_bandAt (s := r) fun u hu => S.ih u (by omega)
  have reg : ∀ y : ℤ, ¬(d : ℤ) ∣ y → ¬(d : ℤ) ∣ y + r → tabC Y n r y = 0 := by
    rcases rs.lt_or_eq with h | h
    · exact S.reg_lt h
    · rw [h]
      exact S.regular
  have E := S.band.gridded_eq (s := r) (i := i) (j := j) S.pulse lower reg grid i0 i1 j0 j1
    (by omega) (by omega) ja jb
  unfold Band.residual at E
  rw [S.old_sum, col, zero_mul, add_zero] at E
  rw [← E]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  have := mem_range.1 hu
  rw [S.band.Z_skew (r - u) (n + δ - r - i - j),
    show (n : ℤ) + δ - (r - u : ℕ) - (n + δ - r - i - j) = j + i + u by omega, sub_eq_add_neg]

/-- The individual step by an active site `i` with no older term, at a cost below `d`. -/
theorem single_step [CharZero K] (S : LagCarrier X Y n e δ d t s p L Q f) {r i : ℕ}
    (r0 : 0 < r) (rd : r < d) (rs : r < s) (di : d ∣ i) (iC : tabC Y n 0 i ≠ 0)
    (col : tabX X n t 0 i = 0) (i1 : i + d ≤ n) (id : δ < i) {j : ℤ} (j0 : 0 ≤ j)
    (fit : j + i + r ≤ (n : ℤ) + δ) (j1 : j ≤ n) (ja : (j : ZMod d) ≠ 0)
    (jb : (j : ZMod d) ≠ δ - r) : tabX X n δ r (j + i) = tabX X n δ r j := by
  have E := S.private_eq rs.le (Int.natCast_dvd_natCast.2 di) (Int.natCast_nonneg i) j0
    (by omega) (by omega) j1 (by omega) ja jb col
  have zero : ∀ u, 0 < u → u ≤ r → tabC Y n u (i : ℤ) = 0 := by
    intro u u0 ur
    by_contra c
    have h := ((S.ih u (by omega)).1 (by
      have := Nat.le_of_dvd S.t_pos S.band.d_t
      omega) _ c).2
    have h' := Int.natCast_dvd_natCast.1 (by simpa using h.sub (Int.natCast_dvd_natCast.2 di))
    have := Nat.le_of_dvd u0 h'
    omega
  rw [zero r r0 le_rfl, zero_mul, zero_add,
    sum_eq_single_of_mem 0 (mem_range.2 r0) fun u hu u0 => by
      rw [zero u (Nat.pos_of_ne_zero u0) (mem_range.1 hu).le, zero_mul]] at E
  rw [Nat.sub_zero, Nat.cast_zero, add_zero] at E
  exact (sub_eq_zero.1 ((mul_eq_zero.1 E).resolve_left iC)).symm

/-- A probe cannot sit just below a multiple of `d`: there both levels are blank. -/
theorem blank_high (S : LagCarrier X Y n e δ d t s p L Q f) {x N : ℤ} (dN : (d : ℤ) ∣ N)
    (hx : x < N) (high : N + δ + t - s < x) : f x = f ((x : ZMod d) + s) := by
  have upto := S.upto
  have cN : (N : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd N d).2 dN
  have ct : (t : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff t d).2 S.band.d_t
  have h1 := S.band.blank (x - N) (by omega) (by omega)
  have h2 := S.band.blank (x - N + s - t) (by omega) (by omega)
  have e1 : ((x - N : ℤ) : ZMod d) = x := by rw [Int.cast_sub, cN, sub_zero]
  have e2 : ((x - N + s - t : ℤ) : ZMod d) = x + s := by
    rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast, e1, ct, sub_zero]
  rw [e1] at h1
  rw [e2] at h2
  rw [h1, h2]

/-! ### The two-probe subtraction -/

/-- **The `p`-step of `Z^r`**, at the costs `r ≤ s` congruent to `s`: compare
`eq:projected-private` at `(L + p, j)` and `(L, j + p)`.  The only anchor not given by the pure
comparison is the one at `s`; the term of cost `t` is paid by the individual steps.  Above `R`
the classes are probes. -/
theorem Z_step [CharZero K] (S : LagCarrier X Y n e δ d t s p L Q f)
    (anchor : tabC Y n s ((L : ℤ) + p) = tabC Y n s L) :
    ∀ r ≤ s, d ∣ s - r → ∀ j : ℤ, 0 ≤ j → j + p + r ≤ (n : ℤ) + δ →
      (j : ZMod d) ≠ 0 → (j : ZMod d) ≠ δ - r → (r < t - δ ∨ f j ≠ f ((j : ZMod d) + r)) →
      tabX X n δ r (j + p) = tabX X n δ r j := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r IH =>
    intro rs cong
    obtain ⟨p0, Lp, dt, width, m3, dp, s0⟩ := S.sizes
    have tL := S.tL
    have t0 := S.t_pos
    have upto := S.upto
    have big := S.big
    have off : ¬d ∣ r := fun c => S.foreign (by
      have := dvd_add cong c
      rwa [Nat.sub_add_cancel rs] at this)
    have r0 : 0 < r := Nat.pos_of_ne_zero fun c => off (c ▸ dvd_zero d)
    have cp : (p : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff p d).2 dp
    have cn : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff n d).2 S.band.d_n
    have dL : (d : ℤ) ∣ L := Int.natCast_dvd_natCast.2 S.d_L
    have dpZ : (d : ℤ) ∣ p := Int.natCast_dvd_natCast.2 dp
    -- a cost congruent to `s` is `s` or lies below `R`
    have near : ∀ r' ≤ s, d ∣ s - r' → t - δ ≤ r' → r' = s := by
      intro r' h c h'
      by_contra ne
      have := Nat.le_of_dvd (by omega) c
      omega
    have anchor_r : tabC Y n r ((L : ℤ) + p) = tabC Y n r L := by
      rcases lt_or_ge r (t - δ) with h | h
      · exact S.low_step h
      · rw [near r rs cong h]
        exact anchor
    have direct : ∀ j : ℤ, 0 ≤ j → j + p + L + r ≤ (n : ℤ) + δ →
        (j : ZMod d) ≠ 0 → (j : ZMod d) ≠ δ - r →
        tabX X n δ r (j + p) = tabX X n δ r j := by
      intro j j0 j1 ja jb
      have cjp : ((j + p : ℤ) : ZMod d) = j := by
        rw [Int.cast_add, Int.cast_natCast, cp, add_zero]
      have cjt : ∀ x : ℤ, (x : ZMod d) = j → ((x + t : ℤ) : ZMod d) = j := fun x h => by
        rw [Int.cast_add, Int.cast_natCast, h, (ZMod.natCast_eq_zero_iff t d).2 S.band.d_t,
          add_zero]
      have colL : tabX X n t 0 (L : ℤ) = 0 := by
        refine S.col_zero fun c => ?_
        have h1 := ((Int.natCast_dvd_natCast.2 S.L_p).trans c)
        have h2 := (dvd_refl (L : ℤ)).sub h1
        rw [sub_sub_cancel] at h2
        have := Nat.le_of_dvd t0 (Int.natCast_dvd_natCast.1 h2)
        omega
      have colLp : tabX X n t 0 ((L : ℤ) + p) = 0 := by
        refine S.col_zero fun c => ?_
        have h1 := ((Int.natCast_dvd_natCast.2 S.L_p).trans c)
        have h2 := ((dvd_refl (L : ℤ)).add (Int.natCast_dvd_natCast.2 S.L_p)).sub h1
        rw [sub_sub_cancel] at h2
        have := Nat.le_of_dvd t0 (Int.natCast_dvd_natCast.1 h2)
        omega
      have E1 := S.private_eq rs (i := (L : ℤ) + p) (j := j) (dvd_add dL dpZ) (by omega) j0
        (by omega) (by omega) (by omega) (by omega) ja jb colLp
      have E2 := S.private_eq rs (i := (L : ℤ)) (j := j + p) dL (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by rwa [cjp]) (by rwa [cjp]) colL
      rw [anchor_r] at E1
      rw [cjp] at E2
      have split : ∀ g : ℕ → K, ∑ u ∈ range r, g u = g 0 + ∑ u ∈ Ico 1 r, g u := fun g => by
        rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot r0]
      rw [split] at E1 E2
      have rest : ∑ u ∈ Ico 1 r, tabC Y n u ((L : ℤ) + p) *
            (tabX X n δ (r - u) j - tabX X n δ (r - u) (j + ((L : ℤ) + p) + u))
          = ∑ u ∈ Ico 1 r, tabC Y n u (L : ℤ) *
            (tabX X n δ (r - u) (j + p) - tabX X n δ (r - u) (j + p + L + u)) := by
        refine sum_congr rfl fun u hu => ?_
        rw [mem_Ico] at hu
        by_cases du : d ∣ u
        swap
        · have z : ∀ x : ℤ, (d : ℤ) ∣ x → x ≠ (n : ℤ) - t → tabC Y n u x = 0 := fun x a b =>
            S.lower_grid (by omega) du a b
          rw [z _ (dvd_add dL dpZ) (by omega), z _ dL (by omega), zero_mul, zero_mul]
        by_cases ut : u = t
        · -- the term of cost `t`: each difference vanishes
          subst u
          have rs' : r = s := near r rs cong (by omega)
          have rt : r - t < d := by omega
          have cr : ((r - t : ℕ) : ZMod d) = r := by
            rw [Nat.cast_sub (by omega), (ZMod.natCast_eq_zero_iff t d).2 S.band.d_t, sub_zero]
          have step : ∀ (i : ℕ), d ∣ i → tabC Y n 0 i ≠ 0 → tabX X n t 0 i = 0 → i + d ≤ n →
              δ < i → ∀ x : ℤ, 0 ≤ x → x + i + (r - t : ℕ) ≤ (n : ℤ) + δ → x ≤ n →
              (x : ZMod d) = j → tabX X n δ (r - t) (x + i) = tabX X n δ (r - t) x := by
            intro i di iC col i1 id x x0 xf x1 cx
            exact S.single_step (by omega) rt (by omega) di iC col i1 id x0 xf x1
              (by rwa [cx]) (by rwa [cx, cr])
          have pQ := Nat.le_of_dvd S.Q_pos S.p_Q
          have stepL : ∀ x : ℤ, 0 ≤ x → x + L + (r - t : ℕ) ≤ (n : ℤ) + δ → x ≤ n →
              (x : ZMod d) = j → tabX X n δ (r - t) (x + L) = tabX X n δ (r - t) x :=
            step L S.d_L S.C_L colL (by omega) (by omega)
          have stepLp : ∀ x : ℤ, 0 ≤ x → x + (L + p : ℕ) + (r - t : ℕ) ≤ (n : ℤ) + δ → x ≤ n →
              (x : ZMod d) = j →
              tabX X n δ (r - t) (x + (L + p : ℕ)) = tabX X n δ (r - t) x := by
            refine step (L + p) (dvd_add S.d_L dp) ?_ (by rwa [Nat.cast_add]) (by omega) (by omega)
            obtain ⟨k, hk⟩ := S.L_p
            have h := S.C_mul (x := L) (by omega) k (by rw [mul_comm, ← hk]; omega)
            rw [mul_comm k, ← hk] at h
            rw [h]
            exact S.C_L
          have stept : ∀ x : ℤ, 0 ≤ x → x + t + (r - t : ℕ) ≤ (n : ℤ) + δ → x ≤ n →
              (x : ZMod d) = j → tabX X n δ (r - t) (x + t) = tabX X n δ (r - t) x :=
            step t S.band.d_t S.pivot S.col_lag (by omega) (by omega)
          have A : tabX X n δ (r - t) (j + ((L : ℤ) + p) + t) = tabX X n δ (r - t) j := by
            rw [show j + ((L : ℤ) + p) + t = j + t + (L + p : ℕ) by push_cast; ring,
              stepLp (j + t) (by omega) (by omega) (by omega) (cjt j rfl),
              stept j j0 (by omega) (by omega) rfl]
          have B : tabX X n δ (r - t) (j + p + L + t) = tabX X n δ (r - t) (j + p) := by
            rw [show j + (p : ℤ) + L + t = j + p + t + L by ring,
              stepL (j + p + t) (by omega) (by omega) (by omega) (cjt _ cjp),
              stept (j + p) (by omega) (by omega) (by omega) cjp]
          rw [A, B, sub_self, sub_self, mul_zero, mul_zero]
        -- the other costs on `d` lie below `R`
        have uR : u < t - δ := by
          have h1 : u < t := by
            by_contra c
            have := Nat.le_of_dvd (by omega : 0 < u - t) (Nat.dvd_sub du S.band.d_t)
            omega
          have := Nat.le_of_dvd (by omega : 0 < t - u) (Nat.dvd_sub S.band.d_t du)
          omega
        have cu : (u : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff u d).2 du
        have rR : r - u < t - δ := by
          have := Nat.le_of_dvd (by omega : 0 < u) du
          omega
        have cong' : d ∣ s - (r - u) := by
          rw [show s - (r - u) = (s - r) + u by omega]
          exact dvd_add cong du
        have cru : ((r - u : ℕ) : ZMod d) = r := by rw [Nat.cast_sub (by omega), cu, sub_zero]
        have step : ∀ x : ℤ, 0 ≤ x → x + p + (r - u : ℕ) ≤ (n : ℤ) + δ → (x : ZMod d) = j →
            tabX X n δ (r - u) (x + p) = tabX X n δ (r - u) x := by
          intro x x0 xf cx
          exact IH (r - u) (by omega) (by omega) cong' x x0 xf (by rwa [cx]) (by rwa [cx, cru])
            (Or.inl rR)
        rw [S.low_step uR, ← step j j0 (by omega) rfl,
          show j + ((L : ℤ) + p) + u = j + L + u + p by ring,
          show j + (p : ℤ) + L + u = j + L + u + p by ring]
      have c0 : tabC Y n 0 ((L : ℤ) + p) = tabC Y n 0 L := S.low_step (by omega)
      simp only [Nat.sub_zero, c0, Nat.cast_zero, add_zero] at E1
      simp only [Nat.sub_zero, Nat.cast_zero, add_zero] at E2
      rw [rest] at E1
      have key : tabC Y n 0 L * (tabX X n δ r (j + p) - tabX X n δ r j) = 0 := by
        have e : j + (p : ℤ) + L = j + (L + p) := by ring
        rw [e] at E1 E2
        linear_combination E2 - E1
      exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left S.C_L)
    intro j j0 j1 ja jb probe
    by_cases c : j + p + L + r ≤ (n : ℤ) + δ
    · exact direct j j0 c ja jb
    -- the other range, by reflection
    have jL : (L : ℤ) ≤ j := by
      by_contra h
      rcases lt_or_ge r (t - δ) with h' | h'
      · omega
      have rs' := near r rs cong h'
      have ne := probe.resolve_left (by omega)
      exact ne (by
        rw [rs']
        exact S.blank_high (N := p) dpZ (by omega) (by omega))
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
    rw [S.band.Z_skew r (j + p), S.band.Z_skew r j,
      show (n : ℤ) + δ - r - (j + p) = j' by omega,
      show (n : ℤ) + δ - r - j = j' + p by omega, this]

/-! ### The mean: `eq:safe-terminal-zeros` -/

/-- **`eq:safe-terminal-zeros`.**  At every gridded position below the last period with no older
term, `V^s` vanishes: average `eq:projected-private` over a class of probes. -/
theorem safe_zero [CharZero K] (S : LagCarrier X Y n e δ d t s p L Q f)
    (anchor : tabC Y n s ((L : ℤ) + p) = tabC Y n s L) {i : ℤ} (grid : (d : ℤ) ∣ i)
    (i0 : 0 ≤ i) (i1 : i + p ≤ (n : ℤ) - t) (col : tabX X n t 0 i = 0) : tabC Y n s i = 0 := by
  obtain ⟨p0, Lp, dt, width, m3, dp, s0⟩ := S.sizes
  have tL := S.tL
  have t0 := S.t_pos
  have upto := S.upto
  have big := S.big
  have : NeZero d := ⟨by omega⟩
  have d0 : 0 < d := by omega
  have dpZ : (d : ℤ) ∣ p := Int.natCast_dvd_natCast.2 dp
  obtain ⟨c, ca, cb, move⟩ := S.band.probe S.foreign
  set c₀ : ℕ := c.val with hc₀
  have c₀d : c₀ < d := ZMod.val_lt c
  have cc : (c₀ : ZMod d) = c := ZMod.natCast_zmod_val c
  set M : ℕ := p / d with hM
  have Md : M * d = p := Nat.div_mul_cancel dp
  have M0 : 0 < M := Nat.div_pos (Nat.le_of_dvd p0 dp) d0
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
  -- the representatives of a probe class fit
  have low : ∀ x N : ℤ, (d : ℤ) ∣ N → x < N → (x : ZMod d) = c → x ≤ N + δ + t - s := by
    intro x N dN xN cx
    by_contra h
    have h' := S.blank_high dN xN (by omega)
    rw [cx] at h'
    exact move (sub_eq_zero.2 h')
  have c0low : (c₀ : ℤ) ≤ d + δ + t - s :=
    low c₀ d dvd_rfl (by exact_mod_cast c₀d) (by rw [Int.cast_natCast, cc])
  have glow : ∀ k < M, g k ≤ p + δ + t - s := fun k hk => low _ _ dpZ (gp k hk) (cg k)
  have E : ∀ k ∈ range M, tabC Y n s i * (f c - f (c + s))
      + ∑ u ∈ range s, tabC Y n u i *
          (tabX X n δ (s - u) (g k) - tabX X n δ (s - u) (g k + i + u)) = 0 := by
    intro k hk
    rw [mem_range] at hk
    have := glow k hk
    have := gp k hk
    have := g0 k
    have pn : (p : ℤ) ≤ n := by exact_mod_cast (show p ≤ n by omega)
    have dδ : (δ : ℤ) ≤ s + i + g k := by
      by_contra h
      -- both `j` and `j + s` would be blank, but the multiplier at a probe is not zero
      have h1 := S.band.blank (g k) (by omega) (by omega)
      have h2 := S.band.blank (g k + s) (by omega) (by omega)
      rw [cg] at h1
      rw [Int.cast_add, cg, Int.cast_natCast] at h2
      exact move (by rw [h1, h2, sub_zero])
    have h := S.private_eq le_rfl (j := g k) grid i0 (g0 k) (by omega) (by omega)
      ((gp k hk).le.trans pn) dδ (by rwa [cg]) (by rwa [cg]) col
    rwa [cg] at h
  have total := sum_eq_zero E
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm] at total
  have rest : ∑ u ∈ range s, ∑ k ∈ range M, tabC Y n u i *
      (tabX X n δ (s - u) (g k) - tabX X n δ (s - u) (g k + i + u)) = 0 := by
    refine sum_eq_zero fun u hu => ?_
    rw [mem_range] at hu
    rw [← mul_sum]
    by_cases uu : d ∣ u
    swap
    · rw [S.lower_grid hu uu grid (by omega), zero_mul]
    refine mul_eq_zero_of_right _ ?_
    set r : ℕ := s - u with hr
    obtain ⟨m, hm⟩ : ∃ m : ℕ, i + u = m * d := by
      obtain ⟨a, ha⟩ := grid.add (Int.natCast_dvd_natCast.2 uu)
      have a0 : 0 ≤ a := by
        by_contra c'
        have : (d : ℤ) * a < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
        omega
      exact ⟨a.toNat, by rw [Int.toNat_of_nonneg a0, mul_comm, ha]⟩
    set h : ℕ → K := fun k => tabX X n δ r (g k) with hh
    have shifted : ∀ k, tabX X n δ r (g k + i + u) = h (k + m) := fun k => by
      rw [hh]
      change _ = tabX X n δ r (g (k + m))
      congr 1
      rw [hg]
      push_cast
      rw [add_assoc, hm]
      ring
    have per : ∀ k < m, h (M + k) = h k := fun k hk => by
      have e1 : g (M + k) = g k + p := by
        have : (M : ℤ) * d = p := by exact_mod_cast Md
        rw [hg, ← this]
        push_cast
        ring
      have h1 : g k ≤ i + u - d + c₀ := by
        have h2 : (k + 1) * d ≤ m * d := Nat.mul_le_mul_right d hk
        have h3 : (((k + 1) * d : ℕ) : ℤ) ≤ ((m * d : ℕ) : ℤ) := by exact_mod_cast h2
        rw [hm]
        push_cast at h3
        change (c₀ : ℤ) + k * d ≤ m * d - d + c₀
        rw [add_mul, one_mul] at h3
        omega
      have cr : (r : ZMod d) = s := by
        rw [hr, Nat.cast_sub hu.le, (ZMod.natCast_eq_zero_iff u d).2 uu, sub_zero]
      change tabX X n δ r (g (M + k)) = tabX X n δ r (g k)
      rw [e1]
      refine S.Z_step anchor r (by omega) (by rwa [show s - r = u by omega]) (g k) (g0 k)
        (by omega) (by rwa [cg]) (by rwa [cg, cr]) (Or.inr ?_)
      rw [cg, cr]
      exact sub_ne_zero.1 move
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
    rw [sum_sub_distrib, sum_congr rfl fun k _ => shifted k, shift m le_rfl]
    exact sub_self _
  rw [rest, add_zero] at total
  exact (mul_eq_zero.1 ((mul_eq_zero.1 total).resolve_left
    (Nat.cast_ne_zero.2 M0.ne'))).resolve_right
    move

/-- Outside `[0, n - t]` a position on `d` is literal zero. -/
theorem grid_outside (S : LagCarrier X Y n e δ d t s p L Q f) {i : ℤ} (grid : (d : ℤ) ∣ i)
    (out : i < 0 ∨ (n : ℤ) - t < i) : tabC Y n s i = 0 := by
  obtain ⟨p0, Lp, dt, width, m3, dp, s0⟩ := S.sizes
  have upto := S.upto
  have tL := S.tL
  unfold tabC zent
  split_ifs with c
  swap
  · rfl
  rcases out with neg | big
  · have h1 : i ≤ -(d : ℤ) := by
      have := Int.le_of_dvd (by omega : 0 < -i) (dvd_neg.2 grid)
      omega
    rw [S.band.Y_skew, S.below, neg_zero]
    omega
  · exact S.below _ (by omega) _

/-! ### `eq:projected-coincident` -/

/-- **`eq:projected-coincident`.**  At `R ≤ s`, with `v = s - R` and `P = Z^v`, at two gridded
positions.  No change of variable is used. -/
theorem coincident (S : LagCarrier X Y n e δ d t s p L Q f) (above : t ≤ s + δ) {i j : ℤ}
    (di : (d : ℤ) ∣ i) (dj : (d : ℤ) ∣ j) (i0 : 0 ≤ i) (j0 : 0 ≤ j) (ij : i + j ≤ n)
    (fit : i + j + (s + δ - t : ℕ) ≤ (n : ℤ) + δ) (up : (δ : ℤ) ≤ (s + δ - t : ℕ) + i + j) :
    tabC Y n 0 i * (tabX X n δ (s + δ - t) j - tabX X n δ (s + δ - t) (i + j))
      + tabC Y n 0 j * (tabX X n δ (s + δ - t) i - tabX X n δ (s + δ - t) (i + j))
      + tabX X n t 0 i * (tabC Y n s j - tabC Y n s (i + j - t))
      + tabX X n t 0 j * (tabC Y n s i - tabC Y n s (i + j - t)) = 0 := by
  obtain ⟨p0, Lp, dt, width, m3, dp, s0⟩ := S.sizes
  have tL := S.tL
  have upto := S.upto
  set v : ℕ := s + δ - t with hv
  have vd : v < d := by omega
  have vs : v < s := by omega
  have vt : v ≤ t := by omega
  set l : ℤ := (n : ℤ) + δ - v - i - j with hl
  have offl : ¬(d : ℤ) ∣ l := fun c => by
    have h1 := c.sub ((((Int.natCast_dvd_natCast.2 S.band.d_n).sub di).sub dj))
    rw [show l - ((n : ℤ) - i - j) = (δ : ℤ) - v by omega] at h1
    have h2 : (δ : ℤ) - v = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd h1 ?_
      rw [abs_lt]
      omega
    exact S.foreign (by rw [show s = t by omega]; exact S.band.d_t)
  have P := projected_full (s := v) (δ := δ) (H := t) (e := e) (n := n) S.band.X_skew
    S.band.Y_skew S.band.δ_le S.band.X_low S.band.Y_low S.band.pol (i := i) (j := j) (l := l)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have col : tabX X n t 0 l = 0 := by
    refine S.col_zero fun c => offl ?_
    have h1 := ((Int.natCast_dvd_natCast.2 dp).trans c).add (Int.natCast_dvd_natCast.2 S.band.d_t)
    rwa [sub_add_cancel] at h1
  -- the earlier costs have their support on `d`
  have small : ∀ u ≤ v, ∀ x : ℤ, tabC Y n u x ≠ 0 → (d : ℤ) ∣ x ∧ (d : ℤ) ∣ x + u :=
    fun u uv x h => (S.ih u (by omega)).1 (by omega) x h
  have grid : ∀ W A C : ℤ, (d : ℤ) ∣ W →
      (∑ u ∈ range (v + 1), tabC Y n u W * (tabX X n δ (v - u) A + tabX X n δ (v - u) C))
        + ∑ y ∈ range (t - δ),
            tabX X n t y W * (tabC Y n (t - δ + v - y) A + tabC Y n (t - δ + v - y) C)
      = tabC Y n 0 W * (tabX X n δ v A + tabX X n δ v C)
        + tabX X n t 0 W * (tabC Y n s A + tabC Y n s C) := by
    intro W A C dW
    rw [S.old_sum, sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos v)), Nat.sub_zero,
      Nat.sub_zero, show t - δ + v = s by have := S.band.δ_le; omega]
    intro u hu u0
    rw [mem_range] at hu
    rw [show tabC Y n u W = 0 from by_contra fun c => by
      have h := (small u (by omega) W c).2
      have h' := Int.natCast_dvd_natCast.1 (by simpa using h.sub dW)
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero u0) h'
      omega, zero_mul]
  have site : ∀ A C : ℤ,
      (∑ u ∈ range (v + 1), tabC Y n u l * (tabX X n δ (v - u) A + tabX X n δ (v - u) C))
        + ∑ y ∈ range (t - δ),
            tabX X n t y l * (tabC Y n (t - δ + v - y) A + tabC Y n (t - δ + v - y) C) = 0 := by
    intro A C
    rw [S.old_sum, col, zero_mul, add_zero]
    refine sum_eq_zero fun u hu => ?_
    rw [mem_range] at hu
    rw [show tabC Y n u l = 0 from by_contra fun c => offl (small u (by omega) l c).1, zero_mul]
  simp only [cyc] at P
  rw [grid i j l di, grid j l i dj, site i j, add_zero] at P
  have Zl : tabX X n δ v l = -tabX X n δ v (i + j) := by
    rw [S.band.Z_skew v l, show (n : ℤ) + δ - v - l = i + j by omega]
  have Vl : tabC Y n s l = -tabC Y n s (i + j - t) := by
    rw [S.band.V_skew s l, show (n : ℤ) - s - l = i + j - t by omega]
  rw [Zl, Vl] at P
  linear_combination P

/-! ### The orbit argument and the full ages -/

/-- **The vanishing at the gridded positions** from the anchor at `s`, for `R ≤ s`. -/
theorem griddedAt_of_anchor [CharZero K] (S : LagCarrier X Y n e δ d t s p L Q f)
    (above : t ≤ s + δ) (anchor : tabC Y n s ((L : ℤ) + p) = tabC Y n s L) :
    GriddedAt Y n d t s := by
  obtain ⟨p0, Lp, dt, width, m3, dp, s0⟩ := S.sizes
  have tL := S.tL
  have t0 := S.t_pos
  have upto := S.upto
  have big := S.big
  have pQ := Nat.le_of_dvd S.Q_pos S.p_Q
  set v : ℕ := s + δ - t with hv
  set P : ℕ → K := fun x => tabX X n δ v x with hP
  set C : ℕ → K := fun x => tabC Y n 0 x with hC
  set V : ℕ → K := fun x => tabC Y n s x with hV
  set a : ℕ → K := fun x => tabX X n t 0 x with ha
  have dL : d ∣ L := S.d_L
  have C0 : C 0 = 0 := S.C_zero
  have CL : C L ≠ 0 := S.C_L
  have Ct : C t ≠ 0 := S.pivot
  have a0 : a 0 = 0 := S.col_small p0
  have safe : ∀ i : ℕ, d ∣ i → i + p ≤ n - t → a i = 0 → V i = 0 := fun i di h col =>
    S.safe_zero anchor (Int.natCast_dvd_natCast.2 di) (Int.natCast_nonneg i) (by omega) col
  have Cgrid : ∀ x, C x ≠ 0 → d ∣ x := fun x h => Int.natCast_dvd_natCast.1 (S.C_grid h)
  -- `eq:projected-coincident` on natural positions
  have eq : ∀ i j : ℕ, d ∣ i → d ∣ j → i + j ≤ n → i + j + v ≤ n + δ → δ ≤ v + i + j →
      C i * (P j - P (i + j)) + C j * (P i - P (i + j))
        + a i * (V j - tabC Y n s ((i : ℤ) + j - t))
        + a j * (V i - tabC Y n s ((i : ℤ) + j - t)) = 0 := by
    intro i j di dj h1 h2 h3
    have h := S.coincident above (i := i) (j := j) (Int.natCast_dvd_natCast.2 di)
      (Int.natCast_dvd_natCast.2 dj) (Int.natCast_nonneg i) (Int.natCast_nonneg j)
      (by omega) (by rw [← hv]; omega) (by rw [← hv]; omega)
    rw [← hv] at h
    simpa only [hP, hC, hV, ha, Nat.cast_add] using h
  have dδ : δ < d := by omega
  have short : ∀ i j : ℕ, d ∣ i → d ∣ j → 0 < i + j → i + j + d ≤ n →
      C i * (P j - P (i + j)) + C j * (P i - P (i + j))
        + a i * (V j - tabC Y n s ((i : ℤ) + j - t))
        + a j * (V i - tabC Y n s ((i : ℤ) + j - t)) = 0 := by
    intro i j di dj h0 h1
    have := Nat.le_of_dvd h0 (dvd_add di dj)
    exact eq i j di dj (by omega) (by omega) (by omega)
  -- the values at the active sites
  have active : ∀ x, C x ≠ 0 → x + d ≤ n → P x = P 0 := by
    intro x Cx xn
    have x0 : 0 < x := Nat.pos_of_ne_zero fun c => Cx (c ▸ C0)
    have dx := Cgrid x Cx
    have E := short x 0 dx (dvd_zero d) (by omega) (by omega)
    rw [C0, a0, zero_mul, zero_mul, add_zero, add_zero, add_zero] at E
    have old : a x * (V 0 - tabC Y n s ((x : ℤ) + (0 : ℕ) - t)) = 0 := by
      by_cases ax : a x = 0
      · rw [ax, zero_mul]
      obtain ⟨x1, x2, x3, -⟩ := S.col_ne ax
      have dz : d ∣ x - t := dp.trans x3
      have V0 : V 0 = 0 := safe 0 (dvd_zero d) (by omega) a0
      have Vz : V (x - t) = 0 := safe _ dz (by omega)
        (S.col_grid_zero (Int.natCast_dvd_natCast.2 x3))
      rw [V0, show (x : ℤ) + (0 : ℕ) - t = ((x - t : ℕ) : ℤ) by omega,
        show tabC Y n s ((x - t : ℕ) : ℤ) = 0 from Vz, sub_zero, mul_zero]
    rw [old, add_zero] at E
    exact (sub_eq_zero.1 ((mul_eq_zero.1 E).resolve_left Cx)).symm
  have inactive : ∀ x, C x = 0 → a x = 0 := fun x h => by_contra fun c => S.col_active c h
  -- the `L`-step through `n - d`
  have aL : a L = 0 := by
      refine S.col_zero fun c => ?_
      have h1 := (Int.natCast_dvd_natCast.2 S.L_p).trans c
      have h2 := (dvd_refl (L : ℤ)).sub h1
      rw [sub_sub_cancel] at h2
      have := Nat.le_of_dvd t0 (Int.natCast_dvd_natCast.1 h2)
      omega
  have stepL : ∀ x, d ∣ x → x + L + d ≤ n → P (x + L) = P x := by
    intro x dx xn
    by_cases Cx : C x = 0
    · have E := short x L dx dL (by omega) (by omega)
      rw [Cx, inactive x Cx, aL, zero_mul, zero_mul, zero_mul, zero_add, add_zero, add_zero] at E
      exact (sub_eq_zero.1 ((mul_eq_zero.1 E).resolve_left CL)).symm
    · have x0 : 0 < x := Nat.pos_of_ne_zero fun c => Cx (c ▸ C0)
      have h : C (x + L) = C x := S.C_period x x0 (by omega)
      rw [active x Cx (by omega), active (x + L) (by rwa [h]) xn]
  have perL : ∀ k x, d ∣ x → x + k * L + d ≤ n → P (x + k * L) = P x := by
    intro k
    induction k with
    | zero => intro x _ _; rw [zero_mul, add_zero]
    | succ k ih =>
      intro x dx h
      rw [add_mul, one_mul, ← add_assoc] at h ⊢
      rw [stepL _ (dvd_add dx (dL.mul_left k)) h, ih x dx (by omega)]
  -- the orbit of the lag on the cycle of length `L`
  have L0 : 0 < L := by omega
  have : NeZero L := ⟨by omega⟩
  have mod : ∀ x, d ∣ x → x + d ≤ n → P x = P (x % L) := by
    intro x dx xn
    have h := Nat.mod_add_div' x L
    conv_lhs => rw [← h]
    exact perL _ _ ((Nat.dvd_mod_iff dL).2 dx) (by omega)
  set F : ZMod L → K := fun z => if d ∣ z.val then P z.val - P 0 else 0 with hF
  have val_add : ∀ z : ZMod L, (z + (t : ZMod L)).val = (z.val + t) % L := fun z => by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have keep : ∀ z : ZMod L, F z ≠ 0 → F (z + t) = F z := by
    intro z hz
    have zL := z.val_lt
    simp only [hF] at hz ⊢
    split_ifs at hz with dz
    swap
    · exact absurd rfl hz
    have Cz : C z.val = 0 := by_contra fun c => hz (sub_eq_zero.2 (active _ c (by omega)))
    have E := short z.val t dz S.band.d_t (by omega) (by omega)
    have at0 : a t = 0 := S.col_lag
    rw [Cz, inactive _ Cz, at0, zero_mul, zero_mul, zero_mul, zero_add, add_zero,
      add_zero] at E
    have h := (sub_eq_zero.1 ((mul_eq_zero.1 E).resolve_left Ct)).symm
    have d2 : d ∣ z.val + t := dvd_add dz S.band.d_t
    rw [val_add, ite_eq_left ((Nat.dvd_mod_iff dL).2 d2), ite_eq_left dz,
      ← mod _ d2 (by omega), ← h]
  have invariant : ∀ z : ZMod L, F (z + t) = F z := by
    intro z
    by_cases h : F (z + t) = 0
    · rw [h]
      by_contra c
      exact (Ne.symm c) (((keep z (Ne.symm c)).symm.trans h))
    have orbit : ∀ k : ℕ, F (z + t + k • (t : ZMod L)) = F (z + t) := by
      intro k
      induction k with
      | zero => rw [zero_nsmul, add_zero]
      | succ k ih =>
        rw [succ_nsmul, ← add_assoc, keep _ (by rwa [ih]), ih]
    have back := orbit (L - 1)
    have e1 : z + t + (L - 1) • (t : ZMod L) = z := by
      rw [add_assoc, add_comm (t : ZMod L), ← succ_nsmul, Nat.sub_add_cancel L0, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul, add_zero]
    rw [e1] at back
    exact back.symm
  have stept : ∀ x, d ∣ x → x + t + d ≤ n → P (x + t) = P x := by
    intro x dx xn
    have xm : d ∣ x % L := (Nat.dvd_mod_iff dL).2 dx
    have h := invariant (x : ZMod L)
    simp only [hF] at h
    rw [val_add, ZMod.val_natCast, ite_eq_left xm,
      ite_eq_left ((Nat.dvd_mod_iff dL).2 (dvd_add xm S.band.d_t)),
      sub_left_inj, Nat.mod_add_mod] at h
    rw [mod (x + t) (dvd_add dx S.band.d_t) xn, mod x dx (by omega), h]
  -- moves by `t + κ p`
  have move : ∀ y κ, d ∣ y → y + t + κ * p + d ≤ n → P (y + t + κ * p) = P y := by
    intro y κ dy h
    obtain ⟨c, hc⟩ := S.L_p
    have e1 : κ * p = (κ * c) * L := by rw [hc]; ring
    rw [e1] at h ⊢
    rw [perL _ _ (dvd_add dy S.band.d_t) h, stept y dy (by omega)]
  set M : ℕ := (n - t) / p with hM
  have Mp : M * p = n - t := Nat.div_mul_cancel S.p_m
  have M3 : 3 ≤ M := (Nat.le_div_iff_mul_le p0).2 m3
  have fits : ∀ k < M, k * p + p ≤ n - t := fun k hk => by
    have := Nat.mul_le_mul_right p (show k + 1 ≤ M from hk)
    rwa [add_mul, one_mul, Mp] at this
  have below_p : ∀ x, d ∣ x → x < p → x + d ≤ p := fun x dx h => by
    have := Nat.le_of_dvd (by omega : 0 < p - x) (Nat.dvd_sub dp dx)
    omega
  have td : t + d ≤ p := below_p t S.band.d_t (by omega)
  -- the reduced equation
  have edge : ∀ j κ, d ∣ j → j + κ * p + d ≤ n - t →
      a (t + κ * p) * (V j - V (j + κ * p)) + a j * (V (t + κ * p) - V (j + κ * p)) = 0 := by
    intro j κ dj h
    have dx : d ∣ κ * p := dp.mul_left κ
    have E := short (t + κ * p) j (dvd_add S.band.d_t dx) dj (by omega) (by omega)
    have e1 : ((t + κ * p : ℕ) : ℤ) + j - t = ((j + κ * p : ℕ) : ℤ) := by push_cast; ring
    have e2 : t + κ * p + j = j + t + κ * p := by ring
    rw [e1, e2, move j κ dj (by omega)] at E
    have Pi : P (t + κ * p) = P 0 := by
      have := move 0 κ (dvd_zero d) (by omega)
      rwa [zero_add] at this
    have second : C j * (P (t + κ * p) - P j) = 0 := by
      by_cases Cj : C j = 0
      · rw [Cj, zero_mul]
      rw [Pi, active j Cj (by omega), sub_self, mul_zero]
    rw [sub_self, mul_zero, zero_add, second, zero_add] at E
    exact E
  -- the progression of the lag: the full ages
  have ages : ∀ k < M, V (t + k * p) = 0 := by
    refine age_eq_zero M3 (A := fun k => a (t + k * p)) (W := fun k => V (t + k * p)) ?_ ?_ ?_ ?_ ?_
    · rw [zero_mul, add_zero]
      exact S.col_lag
    · rw [zero_mul, add_zero]
      exact safe t S.band.d_t (by have := fits 1 (by omega); omega) S.col_lag
    · intro i i0 iM ne
      have h1 := fits i iM
      have h2 := fits (M - i) (by omega)
      have e : (M - i) * p = n - t - i * p := by rw [Nat.sub_mul, Mp]
      have val : ∀ k, k * p + p ≤ n - t → a (t + k * p) = X (n - t - k * p) (k * p) :=
        fun k hk => S.col_eq (by omega)
      rw [val i h1] at ne
      rw [val _ h2, e, show n - t - (n - t - i * p) = i * p by omega, S.band.X_skew]
      exact neg_ne_zero.2 ne
    · refine le_antisymm le_top (S.col_gen ▸ AddSubgroup.closure_mono ?_)
      rintro z ⟨i, iM, ne, rfl⟩
      refine ⟨i, iM, ?_, rfl⟩
      have := fits i iM
      rwa [show a (t + i * p) = X (n - t - i * p) (i * p) from S.col_eq (by omega)]
    · intro i j ij
      have h1 := fits (i + j) ij
      rw [add_mul] at h1
      have E := edge (t + j * p) i (dvd_add S.band.d_t (dp.mul_left j)) (by omega)
      rw [show t + j * p + i * p = t + (i + j) * p by ring] at E
      linear_combination -E
  -- every gridded position up to `n - t - d`
  have zero : ∀ x, d ∣ x → x + d ≤ n - t → V x = 0 := by
    intro x dx xn
    set x₀ := x % p with hx₀
    set k := x / p with hk
    have ex : x₀ + k * p = x := Nat.mod_add_div' x p
    have x0p : x₀ < p := Nat.mod_lt _ p0
    have dx0 : d ∣ x₀ := (Nat.dvd_mod_iff dp).2 dx
    have x0d := below_p x₀ dx0 x0p
    have kM : k < M := by
      by_contra c
      have := Nat.mul_le_mul_right p (not_lt.1 c)
      omega
    by_cases lag : x₀ = t
    · rw [← ex, lag]
      exact ages k kM
    have off : ∀ k', a (x₀ + k' * p) = 0 := by
      intro k'
      refine S.col_zero fun c => lag ?_
      have h1 : (p : ℤ) ∣ (x₀ : ℤ) - t := by
        have h2 := c.sub (Dvd.intro_left (k' : ℤ) rfl : (p : ℤ) ∣ (k' : ℤ) * p)
        rwa [show ((x₀ + k' * p : ℕ) : ℤ) - t - (k' : ℤ) * p = x₀ - t by push_cast; ring] at h2
      have := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
      omega
    set h : ℕ → K := fun k => V (x₀ + k * p) with hh
    have hstep : ∀ κ k', a (t + κ * p) ≠ 0 → k' + κ < M → h (k' + κ) = h k' := by
      intro κ k' ne hk'
      have h1 := fits _ hk'
      rw [add_mul] at h1
      have E := edge (x₀ + k' * p) κ (dvd_add dx0 (dp.mul_left k')) (by omega)
      rw [off, zero_mul, add_zero] at E
      have h2 := sub_eq_zero.1 ((mul_eq_zero.1 E).resolve_left ne)
      simp only [hh, add_mul, ← add_assoc]
      exact h2.symm
    have h0 : h k = h 0 := S.cycle_const h hstep k kM
    rw [← ex]
    change h k = 0
    rw [h0]
    change V (x₀ + 0 * p) = 0
    rw [zero_mul, add_zero]
    refine safe x₀ dx0 (by omega) ?_
    have := off 0
    rwa [zero_mul, add_zero] at this
  -- all integer positions
  intro i grid permit
  rcases lt_or_ge i 0 with neg | i0
  · exact S.grid_outside grid (Or.inl neg)
  obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le i0
  have dx : d ∣ x := Int.natCast_dvd_natCast.1 grid
  change V x = 0
  by_cases low : n - t < x
  · exact S.grid_outside grid (Or.inr (by omega))
  have dm : d ∣ n - t := dp.trans S.p_m
  by_cases inner : x + d ≤ n - t
  · exact zero x dx inner
  have xm : x = n - t := by
    by_contra c
    have := Nat.le_of_dvd (by omega : 0 < n - t - x) (Nat.dvd_sub dm dx)
    omega
  -- the last position, at `s < t`
  have st : s < t := by
    rcases lt_trichotomy s t with h | h | h
    · exact h
    · exact absurd S.band.d_t (h ▸ S.foreign)
    · exact absurd (show ((x : ℕ) : ℤ) = (n : ℤ) - t by omega) (permit h)
  have vδ : v < δ := by omega
  obtain ⟨κ, hκ⟩ := S.p_Q
  rw [mul_comm] at hκ
  have κM : κ < M := by
    by_contra c
    have := Nat.mul_le_mul_right p (not_lt.1 c)
    have := S.Q_pos
    omega
  have fκ := fits κ κM
  have κ0 : 0 < κ * p := hκ ▸ S.Q_pos
  have A : a (t + κ * p) ≠ 0 := by
    rw [show a (t + κ * p) = X (n - t - κ * p) (κ * p) from S.col_eq (by omega), ← hκ]
    exact S.lead
  have P0 : P 0 = 0 := by
    simp only [hP]
    unfold tabX
    exact zent_neg_right X (by omega)
  have Pn : P n = 0 := by
    simp only [hP]
    unfold tabX zent
    split_ifs
    · rw [show ((n : ℤ) - n).toNat = 0 by omega, S.band.X_skew, S.X_zero, neg_zero]
    · rfl
  have dκ : d ∣ κ * p := dp.mul_left κ
  have dj : d ∣ n - t - κ * p := Nat.dvd_sub dm dκ
  have E := eq (t + κ * p) (n - t - κ * p) (dvd_add S.band.d_t dκ) dj (by omega) (by omega)
    (by omega)
  have e1 : t + κ * p + (n - t - κ * p) = n := by omega
  have e2 : ((t + κ * p : ℕ) : ℤ) + ((n - t - κ * p : ℕ) : ℤ) - t = ((n - t : ℕ) : ℤ) := by omega
  have Pj : P (n - t - κ * p) = 0 := by
    have LM : L ∣ n - t - κ * p :=
      Nat.dvd_sub (S.L_p.trans S.p_m) (S.L_p.trans (dvd_mul_left p κ))
    have := mod (n - t - κ * p) dj (by omega)
    rwa [Nat.mod_eq_zero_of_dvd LM, P0] at this
  have Pi : P (t + κ * p) = 0 := by
    have := move 0 κ (dvd_zero d) (by omega)
    rwa [zero_add, P0] at this
  have aj : a (n - t - κ * p) = 0 := by
    refine S.col_zero fun c => ?_
    have h1 : (p : ℤ) ∣ ((n - t - κ * p : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (Nat.dvd_sub S.p_m (dvd_mul_left p κ))
    have h2 := h1.sub c
    rw [sub_sub_cancel] at h2
    have := Nat.le_of_dvd t0 (Int.natCast_dvd_natCast.1 h2)
    omega
  have Vj : V (n - t - κ * p) = 0 := zero _ dj (by omega)
  rw [e1, e2, Pn, Pj, Pi, aj, zero_mul, add_zero, sub_self, mul_zero, mul_zero, zero_add,
    zero_add, Vj, zero_sub, mul_neg, neg_eq_zero] at E
  rw [xm]
  exact (mul_eq_zero.1 E).resolve_left A

/-- **The anchor at `s = R`** needs no change of variable.  Here `δ > 0`, so `Z^0` vanishes on
the grid, `eq:projected-coincident` keeps only its two terms in the older carrier, and `V^R` has
the period `p` off the class of the lag. -/
theorem anchor_at_R [CharZero K] (S : LagCarrier X Y n e δ d t s p L Q f) (sR : s + δ = t) :
    tabC Y n s ((L : ℤ) + p) = tabC Y n s L := by
  obtain ⟨p0, Lp, dt, width, m3, dp, s0⟩ := S.sizes
  have tL := S.tL
  have t0 := S.t_pos
  have big := S.big
  have pQ := Nat.le_of_dvd S.Q_pos S.p_Q
  have δ0 : δ ≠ 0 := fun h => S.foreign (by
    rw [h, add_zero] at sR
    exact sR ▸ S.band.d_t)
  have v0 : s + δ - t = 0 := by omega
  set M : ℕ := (n - t) / p with hM
  have Mp : M * p = n - t := Nat.div_mul_cancel S.p_m
  have M3 : 3 ≤ M := (Nat.le_div_iff_mul_le p0).2 m3
  have : NeZero M := ⟨by omega⟩
  have fits : ∀ k < M, k * p + p ≤ n - t := fun k hk => by
    have := Nat.mul_le_mul_right p (show k + 1 ≤ M from hk)
    rwa [add_mul, one_mul, Mp] at this
  set x₀ := L % p with hx₀
  have x0p : x₀ < p := Nat.mod_lt _ p0
  have dx0 : d ∣ x₀ := (Nat.dvd_mod_iff dp).2 S.d_L
  have x0d : x₀ + d ≤ p := by
    have := Nat.le_of_dvd (by omega : 0 < p - x₀) (Nat.dvd_sub dp dx0)
    omega
  -- `L mod p` is zero or `L`, and neither is the class of the lag
  have x0t : x₀ ≠ t := by
    rcases Lp.lt_or_eq with h | h
    · rw [hx₀, Nat.mod_eq_of_lt h]
      omega
    · rw [hx₀, h, Nat.mod_self]
      omega
  have td : t + d ≤ p := by
    have := Nat.le_of_dvd (by omega : 0 < p - t) (Nat.dvd_sub dp S.band.d_t)
    omega
  have off : ∀ k, tabX X n t 0 ((x₀ + k * p : ℕ) : ℤ) = 0 := by
    intro k
    refine S.col_zero fun c => x0t ?_
    have h1 : (p : ℤ) ∣ (x₀ : ℤ) - t := by
      have h2 := c.sub (Dvd.intro_left (k : ℤ) rfl : (p : ℤ) ∣ (k : ℤ) * p)
      rwa [show ((x₀ + k * p : ℕ) : ℤ) - t - (k : ℤ) * p = x₀ - t by push_cast; ring] at h2
    have := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
    omega
  set h : ℕ → K := fun k => tabC Y n s ((x₀ + k * p : ℕ) : ℤ) with hh
  have hstep : ∀ κ k, tabX X n t 0 ((t + κ * p : ℕ) : ℤ) ≠ 0 → k + κ < M → h (k + κ) = h k := by
    intro κ k ne hk
    have h1 := fits _ hk
    rw [add_mul] at h1
    have dj : d ∣ x₀ + k * p := dvd_add dx0 (dp.mul_left k)
    have di : d ∣ t + κ * p := dvd_add S.band.d_t (dp.mul_left κ)
    have E := S.coincident (by omega) (i := ((t + κ * p : ℕ) : ℤ))
      (j := ((x₀ + k * p : ℕ) : ℤ)) (Int.natCast_dvd_natCast.2 di) (Int.natCast_dvd_natCast.2 dj)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega) (by omega) (by omega)
    have P : ∀ x : ℕ, d ∣ x → x ≤ n → tabX X n δ (s + δ - t) x = 0 := fun x dx xn => by
      rw [v0]
      exact S.pulse δ0 x (Int.natCast_nonneg x) (by exact_mod_cast xn)
        (Int.natCast_dvd_natCast.2 dx)
    have sum : ((t + κ * p : ℕ) : ℤ) + ((x₀ + k * p : ℕ) : ℤ)
        = ((t + κ * p + (x₀ + k * p) : ℕ) : ℤ) := by push_cast; ring
    have land : ((t + κ * p + (x₀ + k * p) : ℕ) : ℤ) - t = ((x₀ + (k + κ) * p : ℕ) : ℤ) := by
      push_cast; ring
    rw [sum, land, P _ dj (by omega), P _ di (by omega), P _ (dvd_add di dj) (by omega), off k,
      sub_self, mul_zero, mul_zero, zero_add, zero_add, zero_mul, add_zero] at E
    exact (sub_eq_zero.1 ((mul_eq_zero.1 E).resolve_left ne)).symm
  have val : ∀ k < M, h k = h 0 := S.cycle_const h hstep
  have k1 : L / p ≤ 1 := by
    have := Nat.div_le_div_right (c := p) Lp
    rwa [Nat.div_self p0] at this
  have eL : x₀ + L / p * p = L := Nat.mod_add_div' L p
  have eLp : x₀ + (L / p + 1) * p = L + p := by rw [add_mul, one_mul, ← add_assoc, eL]
  have h2 := (val (L / p + 1) (by omega)).trans (val (L / p) (by omega)).symm
  change tabC Y n s ((x₀ + (L / p + 1) * p : ℕ) : ℤ)
    = tabC Y n s ((x₀ + L / p * p : ℕ) : ℤ) at h2
  rwa [eLp, eL, Nat.cast_add] at h2

/-- **The vanishing at the gridded positions below `R`**: the current list has the `p`-step on
the whole grid by the pure comparison, so no change of variable is used. -/
theorem griddedAt_below [CharZero K] (S : LagCarrier X Y n e δ d t s p L Q f)
    (sR : s < t - δ) : GriddedAt Y n d t s := by
  obtain ⟨p0, Lp, dt, width, m3, dp, s0⟩ := S.sizes
  have tL := S.tL
  have t0 := S.t_pos
  have big := S.big
  have anchor := S.low_step sR
  intro i grid _
  have dpZ : (d : ℤ) ∣ p := Int.natCast_dvd_natCast.2 dp
  rcases lt_or_ge i 0 with neg | i0
  · exact S.grid_outside grid (Or.inl neg)
  by_cases low : (n : ℤ) - t < i
  · exact S.grid_outside grid (Or.inr low)
  have period : ∀ x : ℤ, (d : ℤ) ∣ x → 0 ≤ x → x + p ≤ (n : ℤ) - t →
      tabC Y n s (x + p) = tabC Y n s x := by
    intro x dx x0 xn
    refine S.band.long_pure_step (by omega) S.L_p S.p_m S.p_Q S.Q_pos S.big (by omega) S.X_zero
      S.old S.col_supp S.col_gen S.lead (by omega) sR (by omega) (by omega) (by omega) (by omega)
      fun h => S.foreign ?_
    have h1 := ((dpZ.trans h.2).sub dx)
    rw [add_sub_cancel_left] at h1
    exact Int.natCast_dvd_natCast.1 h1
  have red : ∀ (k : ℕ) (x : ℤ), (d : ℤ) ∣ x → 0 ≤ x → x + k * p ≤ (n : ℤ) - t →
      tabC Y n s (x + k * p) = tabC Y n s x := by
    intro k x dx x0
    induction k with
    | zero => intro _; rw [Nat.cast_zero, zero_mul, add_zero]
    | succ k ih =>
      intro h
      have e1 : x + ((k + 1 : ℕ) : ℤ) * p = x + k * p + p := by push_cast; ring
      have k0 : 0 ≤ (k : ℤ) * p := by positivity
      rw [e1] at h ⊢
      rw [period _ (dx.add (dpZ.mul_left _)) (by omega) h, ih (by omega)]
  have i'0 : 0 ≤ i % (p : ℤ) := Int.emod_nonneg _ (by omega)
  have i'p : i % (p : ℤ) < p := Int.emod_lt_of_pos _ (by omega)
  have ei : i = i % (p : ℤ) + ((i / p).toNat : ℕ) * (p : ℤ) := by
    have h : 0 ≤ i / (p : ℤ) := Int.ediv_nonneg i0 (by omega)
    rw [Int.toNat_of_nonneg h, Int.emod_add_ediv_mul]
  have grid' : (d : ℤ) ∣ i % (p : ℤ) := by
    rw [Int.emod_def]
    exact grid.sub (dpZ.mul_right _)
  rw [show tabC Y n s i = tabC Y n s (i % p) by
    conv_lhs => rw [ei]
    exact red _ _ grid' i'0 (by rw [← ei]; omega)]
  refine S.safe_zero anchor grid' i'0 (by omega) ?_
  rw [← Int.toNat_of_nonneg i'0]
  exact S.col_small (by omega)

/-- **The gridded positions at `H = t`, every cost off `d` through `t + e`.**  Above `R` they are
read after the postcomposition of order `s`, which keeps the setting and both tables below the
current totals; through `R` the tables are unchanged. -/
theorem griddedAt_lag [CharZero K] (S : LagCarrier X Y n e δ d t s p L Q f) :
    ∃ X' Y' : ℕ → ℕ → K, LagCarrier X' Y' n e δ d t s p L Q f ∧
      (∀ i j, i + j < n + s → Y' i j = Y i j) ∧
      (∀ i j, i + j < n - t + s → X' i j = X i j) ∧
      (s + δ ≤ t → X' = X ∧ Y' = Y) ∧ GriddedAt Y' n d t s := by
  rcases lt_trichotomy (s + δ) t with h | h | h
  · exact ⟨X, Y, S, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩,
      S.griddedAt_below (by omega)⟩
  · exact ⟨X, Y, S, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩,
      S.griddedAt_of_anchor h.ge (S.anchor_at_R h)⟩
  · obtain ⟨θ, anchor⟩ := S.exists_anchor
    obtain ⟨S', eqY, eqX⟩ := S.subst h θ
    exact ⟨_, _, S', eqY, eqX, fun c => absurd c (by omega), S'.griddedAt_of_anchor h.le anchor⟩

end LagCarrier

end SkewExistenceAyb.TermWindows
