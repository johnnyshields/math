/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalRegularSplit

/-!
# The mixed grade-zero split

The remaining width is split at two genuine positive private positions.  If the first
representative lands on the `p`-axis, shifting it by one `d`-period moves that landing off
`p` without changing either leading-cycle level.
-/

namespace SkewExistenceAyb.CyclicPass

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Shifted

/-- The regular-cycle split with its chosen first representative retained in `[1,d)`. -/
theorem final_mixed_short_cycle_split {d I : ℕ} (hd : 0 < d) (hI : d ≤ I) (off : ¬ d ∣ I)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0) :
    ∃ j k, 0 < j ∧ j < d ∧ 0 < k ∧ j + k = I ∧ ¬ d ∣ j ∧ ¬ d ∣ k ∧ B j + B k ≠ 0 := by
  have : NeZero d := ⟨hd.ne'⟩
  have rnz : (I : ZMod d) ≠ 0 := fun h => off ((ZMod.natCast_eq_zero_iff I d).mp h)
  let s := (-(I : ZMod d)).val
  have sd : s < d := ZMod.val_lt _
  have scast : (s : ZMod d) = -(I : ZMod d) := ZMod.natCast_zmod_val _
  have s0 : 0 < s := by
    have sn : s ≠ 0 := by
      intro h
      have e := scast
      rw [h, Nat.cast_zero, zero_eq_neg] at e
      exact rnz e
    omega
  obtain ⟨j, hj, hjd, hshift, hm⟩ := small_opening_private_move hd s0 sd B odd least
  let k := I - j
  have jk : j + k = I := by dsimp [k]; omega
  have kh : (k : ZMod d) = (I : ZMod d) - j := by
    dsimp [k]
    rw [Nat.cast_sub (by omega)]
  have eq : ((j + s : ℕ) : ZMod d) = -(k : ZMod d) := by
    rw [Nat.cast_add, scast, kh]
    abel
  have hjoff : ¬ d ∣ j := Nat.not_dvd_of_pos_of_lt hj hjd
  have hkoff : ¬ d ∣ k := by
    intro h
    apply hshift
    rw [← ZMod.natCast_eq_zero_iff] at h ⊢
    rw [eq, h, neg_zero]
  have hm' : B (-(k : ZMod d)) ≠ B j := by
    rw [← eq]
    simpa only [Nat.cast_add] using hm
  refine ⟨j, k, hj, hjd, by dsimp [k]; omega, jk, hjoff, hkoff, ?_⟩
  rw [odd] at hm'
  intro zero
  apply hm'
  linear_combination -zero

/-- A non-grid remaining width at least `d` has an actual positive split private for both
`d` and `p`, with nonzero leading-level sum. -/
theorem final_mixed_private_split {d p I : ℕ} (hd : 0 < d) (h2 : 2 * d ≤ p)
    (hdp : d ∣ p) (hI : d ≤ I) (offI : ¬ d ∣ I)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0) :
    ∃ j k, 0 < j ∧ 0 < k ∧ j + k = I ∧
      ¬ d ∣ j ∧ ¬ d ∣ k ∧ ¬ p ∣ j ∧ ¬ p ∣ k ∧ B j + B k ≠ 0 := by
  obtain ⟨j, k, hj, jd, hk, hjk, hjd, hkd, hmove⟩ :=
    final_mixed_short_cycle_split hd hI offI B odd least
  by_cases hjp : ¬ p ∣ j
  swap
  · exact (hjd (hdp.trans (not_not.mp hjp))).elim
  by_cases hkp : ¬ p ∣ k
  · exact ⟨j, k, hj, hk, hjk, hjd, hkd, hjp, hkp, hmove⟩
  have pk : p ∣ k := not_not.mp hkp
  have kp : p ≤ k := Nat.le_of_dvd hk pk
  have dp : d < p := by omega
  have dk : d < k := by omega
  have jdp : ¬ p ∣ j + d := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have kdp : ¬ p ∣ k - d := by
    intro h
    have pd : p ∣ d := by
      have e := Nat.dvd_sub pk h
      rwa [show k - (k - d) = d by omega] at e
    exact (Nat.not_dvd_of_pos_of_lt hd dp) pd
  have jdd : ¬ d ∣ j + d := by
    intro h
    exact hjd ((Nat.dvd_add_right (dvd_refl d)).mp (by simpa [Nat.add_comm] using h))
  have kdd : ¬ d ∣ k - d := by
    intro h
    apply hkd
    have e := dvd_add h (dvd_refl d)
    rwa [Nat.sub_add_cancel (by omega : d ≤ k)] at e
  have jval : ((j + d : ℕ) : ZMod d) = j := by simp
  have kval : ((k - d : ℕ) : ZMod d) = k := by
    rw [Nat.cast_sub (by omega : d ≤ k), ZMod.natCast_self, sub_zero]
  refine ⟨j + d, k - d, by omega, by omega, by omega, jdd, kdd, jdp, kdp, ?_⟩
  simpa only [jval, kval] using hmove

/-- On a regular position, absence of an actual moving carrier pays its entire moving
product.  This does not claim the carrier itself is zero. -/
theorem final_mixed_regular_paid {X W : ℕ → ℕ → HField} {N p n d a b : ℕ}
    (ha : ¬ d ∣ a) (haP : ¬ p ∣ a) (hbP : ¬ p ∣ b) (fit : a + b + n ≤ N)
    (noMoving : ∀ c v, ¬ d ∣ c → ¬ p ∣ c → ¬ p ∣ v → c + v + n ≤ N →
      carrierList X N n c ≠ 0 → W 0 v = W 0 (v + c + n)) :
    mv (carrierList X N) W n n a b = 0 := by
  by_cases h : carrierList X N n a = 0
  · simp [mv, h]
  · unfold mv
    simp only [Nat.sub_self, noMoving a b ha haP hbP fit h, sub_self, mul_zero]

/-- The regular branch pays nonmoving shifts by their genuine zero difference, and only
requires carrier zeros at shifts which are not multiples of the leading period. -/
theorem final_mixed_no_moving_of_regular_zero {X W : ℕ → ℕ → HField} {N p n d : ℕ}
    (period : ∀ b, W 0 (b + d) = W 0 b)
    (regularZero : ∀ c, ¬ d ∣ c → ¬ p ∣ c → ¬ d ∣ c + n →
      carrierList X N n c = 0) :
    ∀ c v, ¬ d ∣ c → ¬ p ∣ c → ¬ p ∣ v → c + v + n ≤ N →
      carrierList X N n c ≠ 0 → W 0 v = W 0 (v + c + n) := by
  intro c v hc hp _ _ hne
  by_cases shift : d ∣ c + n
  · have eq := periodic_of_dvd period shift v
    simpa [Nat.add_assoc] using eq.symm
  · exact (hne (regularZero c hc hp shift)).elim

/-- A mixed carrier cannot move after all regular moving products have been paid.  The
positive split is genuine and both regular products are paid individually; no pointwise
value is assigned to a joint omission. -/
theorem final_mixed_split_contradiction
    {X W : ℕ → ℕ → HField} {N p n d D r : ℕ}
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p)
    (rpos : 0 < r) (rd : d ∣ r) (rp : ¬ p ∣ r)
    (fit : r + n ≤ N) (width : D ≤ N - n - r) (dD : d ≤ D)
    (offShift : ¬ d ∣ r + n)
    (active : carrierList X N n r ≠ 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (leastB : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (profile : ∀ a, 0 < a → a < N → ¬ d ∣ a → W 0 a = B a)
    (refl : Reflect W N)
    (noMoving : ∀ a b, ¬ d ∣ a → ¬ p ∣ a → ¬ p ∣ b → a + b + n ≤ N →
      carrierList X N n a ≠ 0 → W 0 b = W 0 (b + a + n))
    (equation : ∀ a b c, a + b + c + n = N →
      Admissible X N a → Admissible X N b → Admissible X N c →
      (a = 0 ∨ ¬ p ∣ a) → (b = 0 ∨ ¬ p ∣ b) → (c = 0 ∨ ¬ p ∣ c) →
      triple (carrierList X N) W n n a b c = 0) : False := by
  let I := N - n - r
  have hdN : d ∣ N := hdp.trans pN
  have offn : ¬ d ∣ n := fun h => offShift (dvd_add rd h)
  have offWidth : ¬ d ∣ I := by
    intro h
    apply offn
    have hs : d ∣ I + r := dvd_add h rd
    have hn := Nat.dvd_sub hdN hs
    have eq : N - (I + r) = n := by dsimp [I]; omega
    rwa [eq] at hn
  have hI : d ≤ I := le_trans dD width
  obtain ⟨j, k, hj, hk, hjk, hjd, hkd, hjp, hkp, hmove⟩ :=
    final_mixed_private_split hd h2 hdp hI offWidth B odd leastB
  have hs : r + j + k + n = N := by dsimp [I] at hjk; omega
  have Ar : Admissible X N r := admissible_of_strict strict pN (by omega) (Or.inr rp)
  have Aj : Admissible X N j := admissible_of_strict strict pN (by omega) (Or.inr hjp)
  have Ak : Admissible X N k := admissible_of_strict strict pN (by omega) (Or.inr hkp)
  have eqn := equation r j k hs Ar Aj Ak (Or.inr rp) (Or.inr hjp) (Or.inr hkp)
  have paidJ := final_mixed_regular_paid hjd hjp hkp (by omega) noMoving
  have paidK := final_mixed_regular_paid hkd hkp rp (by omega) noMoving
  unfold triple at eqn
  rw [paidJ, paidK, add_zero, add_zero] at eqn
  have inc : W 0 j = W 0 (j + r + n) := by
    unfold mv at eqn
    simp only [Nat.sub_self] at eqn
    exact sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left active)
  have ref := refl 0 k (by omega)
  have hidx : j + r + n = N - k := by omega
  rw [hidx] at inc
  have sum : W 0 j + W 0 k = 0 := by
    simp only [Nat.sub_zero] at ref
    linear_combination inc + ref
  rw [profile j hj (by omega) hjd, profile k hk (by omega) hkd] at sum
  exact hmove sum

/-- When a mixed placement really has a zero third carrier, use that actual zero multiplier
before the paired grade-zero identity; the remaining regular product is paid separately. -/
theorem final_mixed_pair_with_zero {X W : ℕ → ℕ → HField} {N p n d r j k : ℕ}
    (hs : r + j + k + n = N) (refl : Reflect W N)
    (eqn : triple (carrierList X N) W n n r j k = 0)
    (thirdZero : carrierList X N n k = 0)
    (joffd : ¬ d ∣ j) (joffp : ¬ p ∣ j) (roffp : ¬ p ∣ r)
    (noMoving : ∀ c v, ¬ d ∣ c → ¬ p ∣ c → ¬ p ∣ v → c + v + n ≤ N →
      carrierList X N n c ≠ 0 → W 0 v = W 0 (v + c + n)) :
    mv (carrierList X N) W n n r j = 0 := by
  have pair := final_grade_zero_pair refl hs eqn thirdZero
  have paid := final_mixed_regular_paid joffd joffp roffp (by omega) noMoving
  rwa [paid, add_zero] at pair

/-- Choose the least actual moving regular carrier in the first private period.  Earlier
regular carriers may be nonzero; only their fitted moving differences are forced to vanish. -/
theorem final_regular_find_least_moving {X W : ℕ → ℕ → HField} {N p n d : ℕ}
    (periodD : ∀ b, W 0 (b + d) = W 0 b)
    (periodP : ∀ b, W 0 (b + p) = W 0 b)
    (existsMoving : ∃ c, 0 < c ∧ c < p ∧ ¬ d ∣ c ∧ ¬ p ∣ c ∧
      ∃ v, ¬ p ∣ v ∧ c + v + n ≤ N ∧ carrierList X N n c ≠ 0 ∧
        W 0 v ≠ W 0 (v + c + n)) :
    ∃ r, 0 < r ∧ r < p ∧ ¬ d ∣ r ∧ ¬ d ∣ r + n ∧ ¬ p ∣ r + n ∧
      carrierList X N n r ≠ 0 ∧
      (∀ c v, 0 < c → c < r → ¬ d ∣ c → ¬ p ∣ c → ¬ p ∣ v →
        c + v + n ≤ N → carrierList X N n c ≠ 0 → W 0 v = W 0 (v + c + n)) := by
  classical
  let r := Nat.find existsMoving
  obtain ⟨r0, rp, rd, rOffP, v, vOffP, fit, active, move⟩ := Nat.find_spec existsMoving
  change W 0 v ≠ W 0 (v + r + n) at move
  have offD : ¬ d ∣ r + n := by
    intro h
    have e := periodic_of_dvd periodD h v
    apply move
    simpa [Nat.add_assoc] using e.symm
  have offP : ¬ p ∣ r + n := by
    intro h
    have e := periodic_of_dvd periodP h v
    apply move
    simpa [Nat.add_assoc] using e.symm
  refine ⟨r, r0, rp, rd, offD, offP, active, ?_⟩
  intro c v hc hcr hcd hcp hv hfit hactive
  by_contra hmove
  have hc' : c < p := by omega
  have ex : 0 < c ∧ c < p ∧ ¬ d ∣ c ∧ ¬ p ∣ c ∧
      ∃ v, ¬ p ∣ v ∧ c + v + n ≤ N ∧ carrierList X N n c ≠ 0 ∧
        W 0 v ≠ W 0 (v + c + n) := ⟨hc, hc', hcd, hcp, v, hv, hfit, hactive, hmove⟩
  exact (Nat.find_min' existsMoving ex).not_gt hcr

/-- The regular least-split argument needs no smaller carrier to vanish.  It suffices that
no smaller regular carrier actually moves at a fitting private argument.  Each smaller leg
is paid as a product, so no false zero of its carrier or of an omitted endpoint is asserted. -/
theorem final_regular_least_moving_contradiction
    {X W : ℕ → ℕ → HField} {N p n d r : ℕ}
    (skX : ∀ a b, X a b = -X b a)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (h2 : 2 * d ≤ p) (hd : 0 < d)
    (hrp : r < p) (hrd : ¬ d ∣ r) (hrshift : ¬ p ∣ r + n)
    (active : carrierList X N n r ≠ 0)
    (small : ∀ a, 0 < a → a < d → ¬ d ∣ a + n → carrierList X N n a = 0)
    (shiftD : ¬ d ∣ r + n)
    (leastMoving : ∀ c v, 0 < c → c < r → ¬ d ∣ c → ¬ p ∣ c → ¬ p ∣ v →
      c + v + n ≤ N → carrierList X N n c ≠ 0 → W 0 v = W 0 (v + c + n))
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (leastB : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (profile : ∀ a, 0 < a → a < p → ¬ d ∣ a → W 0 a = B a)
    (refl : Reflect W N)
    (equation : ∀ a b c, a + b + c + n = N →
      Admissible X N a → Admissible X N b → Admissible X N c →
      (a = 0 ∨ ¬ p ∣ a) → (b = 0 ∨ ¬ p ∣ b) → (c = 0 ∨ ¬ p ∣ c) →
      triple (carrierList X N) W n n a b c = 0) : False := by
  have rpos : 0 < r := by
    by_contra h
    have z : r = 0 := by omega
    subst r
    exact hrd (dvd_zero _)
  have dr : d ≤ r := by
    by_contra h
    exact active (small r rpos (by omega) shiftD)
  obtain ⟨j, k, hj, hk, hjk, hjd, hkd, hmove⟩ :=
    final_regular_cycle_split hd dr hrd B odd leastB
  have hjp : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt hj (by omega)
  have hkp : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hk (by omega)
  let a := N - n - r
  have hs : a + j + k + n = N := by dsimp [a]; omega
  have haoff : ¬ p ∣ a := by
    have h := off_axis_box_reflect pN (b := r + n) (by omega) hrshift
    simpa [a, Nat.sub_sub, Nat.add_comm] using h
  have Aa : Admissible X N a := admissible_of_strict strict pN (by omega) (Or.inr haoff)
  have Aj : Admissible X N j := admissible_of_strict strict pN (by omega) (Or.inr hjp)
  have Ak : Admissible X N k := admissible_of_strict strict pN (by omega) (Or.inr hkp)
  have hskew := carrier_skew_retime skX (B := N) (n := n) (u := n) (c := r)
    le_rfl (by omega)
  have ha : carrierList X N n a ≠ 0 := by
    dsimp [a]
    rw [hskew]
    simpa using active
  have paidJ : mv (carrierList X N) W n n j k = 0 := by
    by_cases z : carrierList X N n j = 0
    · simp [mv, z]
    · have e := leastMoving j k hj (by omega) hjd hjp hkp (by omega) z
      simp [mv, e]
  have paidK : mv (carrierList X N) W n n k a = 0 := by
    by_cases z : carrierList X N n k = 0
    · simp [mv, z]
    · have e := leastMoving k a hk (by omega) hkd hkp haoff (by omega) z
      simp [mv, e]
  have eqn := equation a j k hs Aa Aj Ak (Or.inr haoff) (Or.inr hjp) (Or.inr hkp)
  unfold triple at eqn
  rw [paidJ, paidK, add_zero, add_zero] at eqn
  have inc : W 0 j = W 0 (j + a + n) := by
    unfold mv at eqn
    simp only [Nat.sub_self] at eqn
    exact sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left ha)
  have ref := refl 0 k (by omega)
  have hidx : j + a + n = N - k := by omega
  rw [hidx] at inc
  have sum : W 0 j + W 0 k = 0 := by
    simp only [Nat.sub_zero] at ref
    linear_combination inc + ref
  rw [profile j hj (by omega) hjd, profile k hk (by omega) hkd] at sum
  exact hmove sum

/-- There is no moving regular carrier in the first private period.  The minimization is
over actual moving products, not over all nonzero carriers. -/
theorem final_regular_no_short_moving
    {X W : ℕ → ℕ → HField} {N p n d : ℕ}
    (skX : ∀ a b, X a b = -X b a)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (h2 : 2 * d ≤ p) (hd : 0 < d)
    (periodD : ∀ b, W 0 (b + d) = W 0 b)
    (periodP : ∀ b, W 0 (b + p) = W 0 b)
    (small : ∀ a, 0 < a → a < d → ¬ d ∣ a + n → carrierList X N n a = 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (leastB : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (profile : ∀ a, 0 < a → a < p → ¬ d ∣ a → W 0 a = B a)
    (refl : Reflect W N)
    (equation : ∀ a b c, a + b + c + n = N →
      Admissible X N a → Admissible X N b → Admissible X N c →
      (a = 0 ∨ ¬ p ∣ a) → (b = 0 ∨ ¬ p ∣ b) → (c = 0 ∨ ¬ p ∣ c) →
      triple (carrierList X N) W n n a b c = 0) :
    ∀ c v, 0 < c → c < p → ¬ d ∣ c → ¬ p ∣ v → c + v + n ≤ N →
      carrierList X N n c ≠ 0 → W 0 v = W 0 (v + c + n) := by
  intro c v hc hcp hcd hv fit active
  by_contra move
  have offp : ¬ p ∣ c := Nat.not_dvd_of_pos_of_lt hc hcp
  have ex : ∃ c, 0 < c ∧ c < p ∧ ¬ d ∣ c ∧ ¬ p ∣ c ∧
      ∃ v, ¬ p ∣ v ∧ c + v + n ≤ N ∧ carrierList X N n c ≠ 0 ∧
        W 0 v ≠ W 0 (v + c + n) :=
    ⟨c, hc, hcp, hcd, offp, v, hv, fit, active, move⟩
  obtain ⟨r, _, hrp, hrd, shiftD, shiftP, hactive, earlier⟩ :=
    final_regular_find_least_moving periodD periodP ex
  exact final_regular_least_moving_contradiction skX strict pN wide hn h2 hd hrp hrd shiftP
    hactive small shiftD earlier B odd leastB profile refl equation

/-- The mixed split on the actual fitted physical box, with grade-zero omissions paid as a
whole triple and regular products paid individually. -/
theorem final_mixed_fitted_contradiction {X Y : ℕ → ℕ → HField} {N p n d D r : ℕ}
    (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList Y N z (b + p) = oppositeList Y N z b)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p)
    (rpos : 0 < r) (rd : d ∣ r) (rp : ¬ p ∣ r)
    (fit : r + n ≤ N) (width : D ≤ N - n - r) (dD : d ≤ D)
    (offShift : ¬ d ∣ r + n) (active : carrierList X N n r ≠ 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (leastB : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (profile : ∀ a, 0 < a → a < N → ¬ d ∣ a →
      fittedCompletion Y N p F₀ 0 a = B a)
    (refl : Reflect (fittedCompletion Y N p F₀) N)
    (noMoving : ∀ a b, ¬ d ∣ a → ¬ p ∣ a → ¬ p ∣ b → a + b + n ≤ N →
      carrierList X N n a ≠ 0 →
        fittedCompletion Y N p F₀ 0 b = fittedCompletion Y N p F₀ 0 (b + a + n))
    (x0 : carrierList X N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (positive : ∀ u < n, PositiveBox X (fittedCompletion Y N p F₀) N p n u) : False := by
  have hp : 0 < p := by omega
  apply final_mixed_split_contradiction strict pN hd h2 hdp rpos rd rp fit width dD offShift
    active B odd leastB profile refl noMoving
  intro a b c hs Aa Ab Ac ha hb hc
  exact final_grade_zero_triple F₀ skX skY pol vY fitPeriod pN hp hs Aa Ab Ac ha hb hc
    x0 hzero base step positive

end SkewExistenceAyb.CyclicPass
