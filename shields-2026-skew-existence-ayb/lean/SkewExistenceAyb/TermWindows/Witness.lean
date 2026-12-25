/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.Band
import SkewExistenceAyb.TermWindows.Window
import SkewExistenceAyb.Terminal.Witness
import SkewExistenceAyb.TermWindows.Words
import SkewExistenceAyb.FirstGrid.Witness

/-!
# Instances of the hypotheses of the terminal windows

`band_witness`: the hypotheses of `Band.projected_band` with a nonzero carrier and pulse.
`cycle_witness`: those of `short_leading_window`; the tables of these two are not taken from words.
`post_words_witness`: those of the derivation of the post rows, on two words.
-/

namespace SkewExistenceAyb.TermWindows.Witness

open SkewExistenceAyb.Terminal SkewExistenceAyb.Terminal.Witness

theorem f_nat (s : ℕ) : y s ≠ 0 → 5 ∣ s := by
  unfold y
  split_ifs <;> first | omega | exact fun h => absurd rfl h

theorem band : Band (K := ℚ) (tab x) (tab y) 40 1 0 0 5 5 f where
  X_skew := tab_skew x x_odd
  Y_skew := tab_skew y y_odd
  X_low _ _ _ := ite_eq_right (by omega)
  Y_low _ _ _ := ite_eq_right (by omega)
  pol := Terminal.Witness.pol
  δ_le := le_rfl
  d_n := by norm_num
  d_t := dvd_rfl
  width := by norm_num
  odd x := by rw [Nat.cast_zero, zero_sub, f_odd]
  blank z h1 h2 := by
    obtain rfl | rfl | rfl : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    all_goals decide
  least i h := by
    rw [show ((5 : ℕ) : ℤ) = 5 from rfl]
    have h2 := h 2
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd i 5).1 ?_
    revert h2
    generalize (i : ZMod 5) = z
    revert z
    decide
  actual j j0 j1 off := by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le j0
    have k0 : k ≠ 0 := fun c => off (by rw [c]; exact dvd_zero _)
    have k40 : k ≠ 40 := fun c => off (by rw [c]; norm_num)
    have h1 : tabX (tab x) 40 0 0 (k : ℤ) = x k := by
      unfold tabX zent tab
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      congr 1
    rw [h1, Int.cast_natCast]
    exact ite_eq_left (by omega)
  old a b h lt := absurd (ite_eq_right (by omega) : tab x a b = 0) h

/-- Off the total `40` the second table vanishes. -/
theorem V_pos {s : ℕ} (s0 : s ≠ 0) (i : ℤ) : tabC (tab y) 40 s i = 0 := by
  unfold tabC zent tab
  split_ifs <;> first | rfl | omega

theorem V_zero (i : ℤ) (h : tabC (tab y) 40 0 i ≠ 0) : (5 : ℤ) ∣ i := by
  unfold tabC zent tab at h
  split_ifs at h with c c' <;> try exact absurd rfl h
  have := Int.natCast_dvd_natCast.2 (f_nat _ h)
  rw [Int.toNat_of_nonneg c.2] at this
  simpa using this

theorem post : PostRows (tab y) 40 1 5 5 := by
  intro s _ _ i off _ _
  by_cases s0 : s = 0
  · subst s0
    by_contra c
    exact off (V_zero i c)
  · exact V_pos s0 i

theorem gridded : GriddedVanishing (tab y) 40 1 5 5 := by
  intro s _ off _ i _ _
  exact V_pos (fun c => off (by rw [c]; exact dvd_zero _)) i

/-- All the hypotheses of `Band.projected_band` hold, with a nonzero carrier and pulse. -/
theorem band_witness : tab y 25 15 ≠ 0 ∧ f 2 ≠ 0 ∧
    (∀ s ≤ 5, ∀ I J : ℕ, I + J = 40 + s → tab y I J ≠ 0 → 5 ∣ I ∧ 5 ∣ J) :=
  ⟨by norm_num [tab, y], by decide, (band.projected_band post gridded).1⟩

/-- The carrier of the cycle `ℤ/15`, on the multiples of `5`. -/
def c : ZMod 15 → ℚ := fun z => if z = 5 then 1 else if z = 10 then -1 else 0

/-- The list of period `5` paired with it. -/
def b : ZMod 15 → ℚ := fun z => f (ZMod.castHom (by norm_num : 5 ∣ 15) (ZMod 5) z)

theorem cycle : EqualCenterCycle 15 5 5 b c where
  qh := by norm_num
  t_pos := by norm_num
  t_lt := by norm_num
  B_odd z := by unfold b; rw [map_neg, f_odd]
  C_odd := by unfold c; decide
  identity := by
    have grid : ∀ z, c z ≠ 0 → ZMod.castHom (by norm_num : 5 ∣ 15) (ZMod 5) z = 0 := by
      unfold c; decide
    have pair : ∀ u v w : ZMod 15, u + v + w = 0 → c w * (b u + b v) = 0 := by
      intro u v w h
      by_cases hw : c w = 0
      · rw [hw, zero_mul]
      have h1 := congrArg (ZMod.castHom (by norm_num : 5 ∣ 15) (ZMod 5)) h
      rw [map_add, map_add, map_zero, grid w hw, add_zero] at h1
      unfold b
      rw [eq_neg_of_add_eq_zero_left h1, f_odd, neg_add_cancel, mul_zero]
    intro u v w h
    have h1 := pair u v w h
    have h2 := pair v w u (by rw [← h]; ring)
    have h3 := pair w u v (by rw [← h]; ring)
    linear_combination h1 + h2 + h3
  C_grid := by unfold c; decide
  C_prim g _ h := by
    have := h 5 (by unfold c; decide)
    exact this
  C_min u hu := by interval_cases u <;> (unfold c; decide)
  C_t := by unfold c; decide

/-- All the hypotheses of `short_leading_window` hold, with a nonzero carrier and profile. -/
theorem cycle_witness : c 5 ≠ 0 ∧ f 2 ≠ 0 ∧ ∀ i : ℕ, 0 < i → i < 5 + 5 → b i = f i := by
  have bf : ∀ i : ℕ, b i = f i := fun i => by unfold b; rw [map_natCast]
  exact ⟨by unfold c; decide, by decide, fun i i0 it =>
    cycle.short_leading_window (U := fun i => b i) (fun _ _ _ => rfl) (fun i _ _ _ => bf i)
      (by decide) i0 it⟩

/-- The hypotheses of `postRows_of_rows` hold on the differences of two words, with a nonzero
pivot: span `7`, `n = 6`, `e = 1`, `d = t = 2`. -/
theorem post_words_witness :
    ∃ (F : SkewGluing.Diagram) (h : Coequal F (SkewGluing.rotate F) 7),
      substXY PowerSeries.X (ent h.xM) 2 4 ≠ 0 ∧
        PostRows (substXY PowerSeries.X (ent h.xM)) 6 1 2 2 := by
  obtain ⟨F, h, H⟩ := FirstGrid.shortStep_instance
  refine ⟨F, h, H.pivot, postRows_of_rows (substXY_skew _ h.ent_skew) dvd_rfl
    two_pos one_lt_two (fun x xt q => H.below xt q)
    (fun g I J g0 ge s => H.grades g I J g0 ge (by omega)) fun l el ld _ j j0 jl q qN => ?_⟩
  obtain rfl : l = 1 := by omega
  exact (H.rows.2 j j0 jl).2 q qN

end SkewExistenceAyb.TermWindows.Witness
