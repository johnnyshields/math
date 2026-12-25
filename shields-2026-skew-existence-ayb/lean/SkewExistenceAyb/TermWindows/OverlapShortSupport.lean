/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapSupport

/-! # Physical tests actually read by the regular post condition -/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers

variable {K : Type*} [Field K]
variable {Y : ℕ → ℕ → K} {n e d t w R N s : ℕ}

/-- Exact physical form of `PostRows`: only fitted coefficients with both exponents off the
`d`-grid are tested. The conditional earlier-band hypotheses are the original ones. -/
def PhysicalPostRows (Y : ℕ → ℕ → K) (n e d t : ℕ) : Prop :=
  ∀ s ≤ t + e, (∀ u < s, BandAt Y n d t u) → ∀ i : ℤ,
    ¬(d : ℤ) ∣ i → ¬(d : ℤ) ∣ i + s → i + e < d →
    i ≤ n → 0 ≤ i + s → Y (i + s).toNat ((n : ℤ) - i).toNat = 0

/-- This is an equivalence, not an approximation to the post condition. -/
theorem postRows_iff_physical (skew : ∀ a b, Y a b = -Y b a) :
    PostRows Y n e d t ↔ PhysicalPostRows Y n e d t := by
  constructor
  · intro post s se ih i off off' low bound fit
    have h := post s se ih i off off' low
    unfold tabC zent at h
    rw [ite_eq_left (by omega)] at h
    rw [skew, h, neg_zero]
  · intro physical s se ih i off off' low
    unfold tabC zent
    split_ifs with fit
    swap
    · rfl
    rw [skew, physical s se ih i off off' low (by omega) (by omega), neg_zero]

/-- A convenient sufficient hypothesis, weaker than vanishing of all rows below `t+d`:
only physical rows off the grid are needed. -/
theorem postRows_of_offgrid_rows (skew : ∀ a b, Y a b = -Y b a)
    (rows : ∀ x q, x < t + d → ¬ d ∣ x → Y x q = 0) : PostRows Y n e d t := by
  apply (postRows_iff_physical skew).2
  intro s se ih i off off' low bound fit
  apply rows
  · omega
  · intro div
    apply off'
    have h := Int.natCast_dvd_natCast.2 div
    rwa [Int.toNat_of_nonneg fit] at h

/-- The leading-gauge entry has reflected post coordinate `i=t`, at its actual grade `w`.
The regular post test rejects it already on the first grid condition. -/
theorem fresh_entry_is_singular (dt : d ∣ t) : (d : ℤ) ∣ (t : ℤ) :=
  Int.natCast_dvd_natCast.2 dt

/-- At the actual grade, the other physical orientation has post coordinate `n-t-w`.
The exceptional overlap size bounds put this strictly outside the tested short window. -/
theorem fresh_other_orientation_outside (size : t + w + d ≤ n) :
    ¬ ((n : ℤ) - t - w + e < d) := by omega

/-- If a later regular post test reads any entry on row `t+w`, its actual grade and partner
satisfy a narrow window. Here `s+R≤N≤t+e` is exactly the support-induction range. -/
theorem short_row_read_window {i : ℤ}
    (r0 : e < R) (w0 : 0 < w)
    (sum : i + s = t + w) (low : i + e < d)
    (sN : s + R ≤ N) (Nt : N ≤ t + e) :
    0 < i ∧ (w : ℤ) + R - e ≤ i ∧ i < (d : ℤ) - e ∧ w + R < d := by
  omega

/-- In particular the entire short row is never read within this support-induction range
when its gauge order and `R` sum to at least `d`. -/
theorem short_row_not_read {i : ℤ} (r0 : e < R) (w0 : 0 < w)
    (large : d ≤ w + R) (sum : i + s = t + w) (low : i + e < d)
    (sN : s + R ≤ N) (Nt : N ≤ t + e) : False := by
  have h := short_row_read_window r0 w0 sum low sN Nt
  omega

/-- The complementary numerical window is nonempty, including both off-grid tests and the
main overlap size relations. This is only arithmetic, not a witness for the fitted equations. -/
theorem short_read_arithmetic_witness :
    ∃ (d δ R w e t s N n p L Q i : ℕ),
      d = 11 ∧ δ = 7 ∧ R = d - δ ∧ 2 ≤ δ ∧ 2 * e + δ + 3 ≤ d ∧
      e < R ∧ 2 * R < d ∧ R < w ∧ w < d ∧ w + R < d ∧
      d ∣ t ∧ d ∣ n ∧ L ∣ p ∧ p ∣ n - d ∧ t + e < L ∧
      3 * p + d ≤ n ∧ 0 < Q ∧ p ∣ Q ∧ 2 * Q + p ≤ n - d ∧
      i + s = t + w ∧ i + e < d ∧ ¬d ∣ i ∧ ¬d ∣ i + s ∧
      s + R ≤ N ∧ N ≤ t + e := by
  refine ⟨11, 7, 4, 5, 0, 22, 18, 22, 110, 33, 33, 33, 9, ?_⟩
  norm_num

/-- Only costs for which the support induction requests a band enter this contract. -/
def PostRowsThrough (Y : ℕ → ℕ → K) (n e d t R N : ℕ) : Prop :=
  ∀ s, s + R ≤ N → (∀ u < s, BandAt Y n d t u) → ∀ i : ℤ,
    ¬(d : ℤ) ∣ i → ¬(d : ℤ) ∣ i + s → i + e < d → tabC Y n s i = 0

/-- Every current support cost sees only a prefix of the through-contract. -/
theorem PostRowsThrough.upTo (post : PostRowsThrough Y n e d t R N)
    (zN : s + R ≤ N) : PostRowsUpTo Y n e d t s := by
  intro r rs ih
  exact post r (by omega) ih

/-- Exact physical form at the costs used by the support induction. -/
def PhysicalPostRowsThrough (Y : ℕ → ℕ → K) (n e d t R N : ℕ) : Prop :=
  ∀ s, s + R ≤ N → (∀ u < s, BandAt Y n d t u) → ∀ i : ℤ,
    ¬(d : ℤ) ∣ i → ¬(d : ℤ) ∣ i + s → i + e < d →
    i ≤ n → 0 ≤ i + s → Y (i + s).toNat ((n : ℤ) - i).toNat = 0

theorem postRowsThrough_iff_physical (skew : ∀ a b, Y a b = -Y b a) :
    PostRowsThrough Y n e d t R N ↔ PhysicalPostRowsThrough Y n e d t R N := by
  constructor
  · intro post s sN ih i off off' low bound fit
    have h := post s sN ih i off off' low
    unfold tabC zent at h
    rw [ite_eq_left (by omega)] at h
    rw [skew, h, neg_zero]
  · intro physical s sN ih i off off' low
    unfold tabC zent
    split_ifs with fit
    swap
    · rfl
    rw [skew, physical s sN ih i off off' low (by omega) (by omega), neg_zero]

/-- If `2R ≥ d`, no off-grid physical row at or above `t+R` can enter any of the
support-induction post tests. This does not assert that those rows vanish. -/
theorem postRowsThrough_of_lower_offgrid_rows
    (skew : ∀ a b, Y a b = -Y b a) (Nt : N ≤ t + e) (wide : d ≤ 2 * R)
    (rows : ∀ x q, x < t + R → ¬d ∣ x → Y x q = 0) :
    PostRowsThrough Y n e d t R N := by
  apply (postRowsThrough_iff_physical skew).2
  intro s sN ih i off off' low bound fit
  apply rows
  · omega
  · intro div
    apply off'
    have h := Int.natCast_dvd_natCast.2 div
    rwa [Int.toNat_of_nonneg fit] at h

/-- Every allowed shift has order strictly above `R`; therefore rows below `t+R`
other than the lag row persist. No conclusion is made about row `t+w`. -/
theorem Substituted.rows_below_R {X X' Y' : ℕ → ℕ → K}
    (G : Substituted R N X Y X' Y')
    (rows : ∀ x q, x < t + R → x ≠ t → Y x q = 0) :
    ∀ x q, x < t + R → x ≠ t → Y' x q = 0 := by
  induction G with
  | refl => exact rows
  | @step X₁ Y₁ θ w lo hi _ ih =>
    intro x q xd xt
    refine sum_eq_zero fun a ha => sum_eq_zero fun b _ => ?_
    rw [mem_range] at ha
    rcases lt_or_ge x (a + w) with h | h
    · rw [powC_shift θ w h]
      split_ifs with c
      · rw [← c, ih x b xd xt, mul_zero]
      · rw [zero_mul, zero_mul]
    · rw [ih a b (by omega) (by omega), mul_zero]

/-- In the `2R ≥ d` branch the reached tables have all support-range post tests,
even though a short shift may have made rows `t+w` nonzero. -/
theorem Substituted.postRowsThrough_of_rows {X X' Y' : ℕ → ℕ → K}
    (G : Substituted R N X Y X' Y') (skew : ∀ a b, Y a b = -Y b a)
    (dt : d ∣ t) (Nt : N ≤ t + e) (wide : d ≤ 2 * R)
    (rows : ∀ x q, x < t + R → x ≠ t → Y x q = 0) :
    PostRowsThrough Y' n e d t R N := by
  have skew' : ∀ a b, Y' a b = -Y' b a := by
    induction G with
    | refl => exact skew
    | step θ _ _ _ ih => exact Layers.substXY_skew _ _ ih
  apply postRowsThrough_of_lower_offgrid_rows skew' Nt wide
  intro x q hx off
  exact G.rows_below_R rows x q hx (fun eq => off (eq ▸ dt))

section

variable {X X' Y' : ℕ → ℕ → K} {H δ p L Q z : ℕ}
  {f : ZMod d → K} {F : ZMod L → K}

/-- The first consumer in `Stage.support`, `Band.regular`, needs only the current
support-range test; no singular post row is used. -/
theorem Stage.regular_of_postThrough [CharZero K]
    (G : Stage X Y X' Y' n e H δ d t p L Q N f F z)
    (zN : z + (H - δ) ≤ N) (post : PostRowsThrough Y' n e d t (H - δ) N) :
    ∀ i : ℤ, ¬(d : ℤ) ∣ i → ¬(d : ℤ) ∣ i + z → tabC Y' n z i = 0 := by
  have ih : ∀ u < z, BandAt Y' n d t u := fun u hu => G.band u hu (by omega)
  exact G.cycle.band.regular (G.cycle.band.lower_of_bandAt ih) (post z zN ih)

/-- The existing `Stage.support` interface can already be supplied by exactly the physical
regular tests, without any whole-row vanishing assertion. -/
theorem Stage.support_of_physical [CharZero K]
    (G : Stage X Y X' Y' n e H δ d t p L Q N f F z) (z0 : 0 < z)
    (zN : z + (H - δ) ≤ N) (NT : N ≤ t + e) (dp : d ∣ p)
    (low : ∀ a b, a + b < n → Y a b = 0)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC Y n s i = 0)
    (physical : PhysicalPostRows Y' n e d t)
    (per : e < z → CPeriod Y' n e H p z) : BandAt Y' n d t z :=
  G.support z0 zN NT dp low grid grades
    ((postRows_iff_physical G.cycle.band.Y_skew).2 physical) per

/-- The entire support step consumes the exact support-range regular tests. -/
theorem Stage.support_of_postThrough [CharZero K]
    (G : Stage X Y X' Y' n e H δ d t p L Q N f F z) (z0 : 0 < z)
    (zN : z + (H - δ) ≤ N) (NT : N ≤ t + e) (dp : d ∣ p)
    (low : ∀ a b, a + b < n → Y a b = 0)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC Y n s i = 0)
    (post : PostRowsThrough Y' n e d t (H - δ) N)
    (per : e < z → CPeriod Y' n e H p z) : BandAt Y' n d t z :=
  G.support_through z0 zN NT dp low grid grades (post.upTo zN) per

/-- At `2R ≥ d`, the actual cost induction closes from the unchanged lower physical rows.
No post row at `t+w` is assumed to survive. -/
theorem Cycle.stages_of_rows_wide [CharZero K] (S : Cycle X Y n e H δ d t p L f F)
    (T : Sites X n H p Q) (dp : d ∣ p)
    (gen : AddSubgroup.closure {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧
      X (n - H - i * p) (i * p) ≠ 0 ∧ (i : ZMod ((n - H) / p)) = z} = ⊤)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (band0 : BandAt Y n d t 0) (RN : H - δ ≤ N) (NT : N ≤ t + e)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC Y n s i = 0)
    (wide : d ≤ 2 * (H - δ))
    (rows : ∀ x q, x < t + (H - δ) → x ≠ t → Y x q = 0) :
    ∃ X' Y' : ℕ → ℕ → K, Stage X Y X' Y' n e H δ d t p L Q N f F (N + 1) :=
  S.stages T dp gen grid band0 RN NT fun _ _ _ z0 zN G per _ =>
    G.support_of_postThrough z0 zN NT dp S.band.Y_low grid grades
      (G.reached.postRowsThrough_of_rows S.band.Y_skew S.band.d_t NT wide rows) per

/-- The actual regular part of the support step is discharged in reached tables in the wide
branch, with no assumptions on the created short gauge rows. -/
theorem Stage.regular_of_input_rows [CharZero K]
    (G : Stage X Y X' Y' n e H δ d t p L Q N f F z)
    (zN : z + (H - δ) ≤ N) (NT : N ≤ t + e) (wide : d ≤ 2 * (H - δ))
    (skew : ∀ a b, Y a b = -Y b a)
    (rows : ∀ x q, x < t + (H - δ) → x ≠ t → Y x q = 0) :
    ∀ i : ℤ, ¬(d : ℤ) ∣ i → ¬(d : ℤ) ∣ i + z → tabC Y' n z i = 0 :=
  G.regular_of_postThrough zN
    (G.reached.postRowsThrough_of_rows skew G.cycle.band.d_t NT wide rows)

end

end SkewExistenceAyb.TermWindows
