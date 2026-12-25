/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/FirstMotion.lean (cited tensor)
import SkewRestorationClock.Operators.Truncated
import SkewRestorationTensor.LastPartner
import SkewRestorationTensor.ShiftContraction
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# First motion of a private row list

The finite first-cost induction from `eq:placed` and `eq:bracket` in
`shields-2026-skew-restoration-tensor.tex`, `lem:first-motion`.
-/

open scoped BigOperators
open Finset

namespace SkewRestorationTensor
namespace FirstMotion

variable {K : Type*} [Field K] {g m c p V B : ℕ}

/-- A bilateral matrix read at signed integer row and column. -/
abbrev Entries (K : Type*) := ℤ → ℤ → K

/-- The `(k,j)` entry of the placed projection discrepancy. -/
def discrepancy (P Q : Entries K) (k j : ℕ) : K := P k j - Q k j

/-- The bracket for the inner row index `k`, prior to deleting tails. -/
def bracket (P : Entries K) (i : ℤ) (l k : ℕ) : K :=
  P (i - k) l - P i ((l : ℤ) + k)

/-- Extend the measured private bracket by zero on grid outputs. -/
noncomputable def fittedBracket (P : Entries K) (g : ℕ) (i : ℤ) (l k : ℕ) : K :=
  if (g : ℤ) ∣ i then 0 else bracket P i l k

/-- Private row lists, masked on the output grid. -/
noncomputable def maskedRow (P : Entries K) (g : ℕ) (v y : ℤ) : K :=
  if (g : ℤ) ∣ y then 0 else P y (y - v)

/-- A shift through a signed depth preserves the grid and all of those private lists. -/
def GridPeriodThrough (P : Entries K) (g : ℕ) (V s : ℤ) : Prop :=
  (g : ℤ) ∣ s ∧ ∀ v ≤ V, Function.Periodic (maskedRow P g v) s

/-- The least positive grid-preserving period, tested through a fixed depth. -/
structure LeastGridPeriod (P : Entries K) (g : ℕ) (V : ℤ) (m : ℕ) : Prop where
  pos : 0 < m
  period : GridPeriodThrough P g V m
  least : ∀ n : ℕ, 0 < n → GridPeriodThrough P g V n → m ≤ n

/-- The least period divides every natural-number period of the same grid lists. -/
theorem LeastGridPeriod.dvd {P : Entries K} {T : ℤ} (hm : LeastGridPeriod P g T m)
    {k : ℕ} (hk : GridPeriodThrough P g T k) : m ∣ k := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra h
  have he : ((k % m : ℕ) : ℤ) = (k : ℤ) - (k / m : ℕ) * (m : ℤ) := by
    have hh := Nat.mod_add_div k m
    rw [← Nat.cast_mul, Nat.mul_comm (k / m) m]
    omega
  have hrem : GridPeriodThrough P g T (k % m : ℕ) := by
    rw [he]
    refine ⟨Int.dvd_sub hk.1 (dvd_mul_of_dvd_right hm.period.1 _), ?_⟩
    intro v hv
    exact (hk.2 v hv).sub_period ((hm.period.2 v hv).int_mul (k / m : ℕ))
  exact (Nat.not_le_of_lt (Nat.mod_lt k hm.pos)) (hm.least _ (Nat.pos_of_ne_zero h) hrem)

/-- Only the partner's column is reduced modulo `m`, not a row of the placed discrepancy. -/
noncomputable def partner (P : Entries K) (g m : ℕ) (v : ℤ) (l : ZMod m) : K :=
  maskedRow P g v ((l.val : ℤ) + v)

/-- The phase representative gives the same masked coefficient as any integer column when
its signed depth is within the measured period. -/
theorem partner_read [NeZero m] {P : Entries K} {T : ℤ}
    (hm : GridPeriodThrough P g T m) {v : ℤ} (hv : v ≤ T) (l : ℤ) :
    partner P g m v (l : ZMod m) = maskedRow P g v (l + v) := by
  let t := l / (m : ℤ)
  have hdiv := Int.emod_add_mul_ediv l (m : ℤ)
  unfold partner
  rw [ZMod.val_intCast]
  have hshift := (hm.2 v hv).int_mul t (l % (m : ℤ) + v)
  change maskedRow P g v (l % (m : ℤ) + v + t * m) =
    maskedRow P g v (l % (m : ℤ) + v) at hshift
  rw [show l % (m : ℤ) + v + t * (m : ℤ) = l + v by dsimp [t]; rw [mul_comm]; omega] at hshift
  exact hshift.symm

/-- A private coefficient at reach at least `m-1` vanishes. Translate its row to a
negative representative in `[1-m,-1]`, then apply the cut at zero. -/
theorem maskedRow_zero_above {P : Entries K} {T : ℤ}
    (hm : LeastGridPeriod P g T m)
    (cut : ∀ r l : ℤ, r < 0 → 0 ≤ l → P r l = 0) {v : ℤ}
    (hv : v ≤ T) (hupper : v ≤ 1 - (m : ℤ)) (y : ℤ) : maskedRow P g v y = 0 := by
  by_cases hy : (g : ℤ) ∣ y
  · simp [maskedRow, hy]
  have hmpos : 0 < (m : ℤ) := by exact_mod_cast hm.pos
  let a := y % (m : ℤ)
  let t := y / (m : ℤ)
  have hd : a + m * t = y := Int.emod_add_mul_ediv _ _
  have ha0 : 0 ≤ a := Int.emod_nonneg _ hmpos.ne'
  have ham : a < m := Int.emod_lt_of_pos _ hmpos
  have ha : a ≠ 0 := by
    intro h
    apply hy
    have he : y = (m : ℤ) * t := by omega
    rw [he]
    exact dvd_mul_of_dvd_left hm.period.1 _
  have he := (hm.period.2 v hv).int_mul (t + 1) (a - m)
  change maskedRow P g v (a - m + (t + 1) * m) = maskedRow P g v (a - m) at he
  rw [show a - m + (t + 1) * (m : ℤ) = y by rw [add_mul, one_mul, mul_comm t]; omega] at he
  rw [he]
  unfold maskedRow
  split_ifs
  · rfl
  · exact cut _ _ (by omega) (by omega)

private theorem partner_zero_below {P : Entries K} (hm : LeastGridPeriod P g V m)
    (cut : ∀ r l : ℤ, r < 0 → 0 ≤ l → P r l = 0) {v : ℤ} (hv : v ≤ V)
    (hupper : v < 2 - (m : ℤ)) (l : ZMod m) : partner P g m v l = 0 :=
  maskedRow_zero_above hm cut hv (by omega) _

/-- A shift moves a partner if its two reads differ at some column. -/
def Moves (P : Entries K) (g m : ℕ) (v : ℤ) (k : ℕ) : Prop :=
  ∃ l : ZMod m, partner P g m v l ≠ partner P g m v (l + k)

/-- The integer depth `v` is the first list moved by `k`. -/
def FirstAt (P : Entries K) (g m : ℕ) (k : ℕ) (v : ℤ) : Prop :=
  Moves P g m v k ∧ ∀ u < v, ¬ Moves P g m u k

private theorem notMoves_eq {P : Entries K} {v : ℤ} {k : ℕ} (h : ¬ Moves P g m v k)
    (l : ZMod m) : partner P g m v l = partner P g m v (l + k) :=
  not_not.mp (fun he ↦ h ⟨l, he⟩)

private theorem gridPeriod_of_stationary [NeZero m] {P : Entries K} {T T' : ℤ}
    (hm : GridPeriodThrough P g T m) (hT : T' ≤ T) {k : ℕ} (hk : g ∣ k)
    (stationary : ∀ v ≤ T', ¬ Moves P g m v k) : GridPeriodThrough P g T' k := by
  refine ⟨Int.natCast_dvd_natCast.mpr hk, fun v hv y ↦ ?_⟩
  have hs := notMoves_eq (stationary v hv) ((y - v : ℤ) : ZMod m)
  rw [← Int.cast_natCast (R := ZMod m), ← Int.cast_add, partner_read hm (hv.trans hT),
    partner_read hm (hv.trans hT), show y - v + v = y by abel,
    show y - v + (k : ℤ) + v = y + k by abel] at hs
  exact hs.symm

/-- Every grid shift that is not a multiple of the least period has a moving list. -/
theorem moving_depth_exists [NeZero m] {P : Entries K} (hm : LeastGridPeriod P g V m)
    {k : ℕ} (hk : g ∣ k) (hn : ¬ m ∣ k) : ∃ v ≤ (V : ℤ), Moves P g m v k := by
  classical
  by_contra! h
  apply hn
  apply hm.dvd
  exact gridPeriod_of_stationary hm.period le_rfl hk h

/-- If a shift moves a partner through `V`, it has an actual first signed depth in the
finite interval from `2-m` to that depth. -/
theorem first_motion_exists {P : Entries K} (hm : LeastGridPeriod P g V m)
    (cut : ∀ r l : ℤ, r < 0 → 0 ≤ l → P r l = 0) {v : ℤ} (hv : v ≤ V)
    {k : ℕ} (moving : Moves P g m v k) : ∃ t, 2 - (m : ℤ) ≤ t ∧ t ≤ v ∧ FirstAt P g m k t := by
  classical
  let b : ℤ := 2 - (m : ℤ)
  have hvb : b ≤ v := by
    by_contra! h
    obtain ⟨l, hl⟩ := moving
    exact hl ((partner_zero_below hm cut hv h l).trans (partner_zero_below hm cut hv h _).symm)
  have hex : ∃ n : ℕ, Moves P g m (b + n) k := by
    refine ⟨(v - b).toNat, ?_⟩
    rwa [show b + (↑(v - b).toNat : ℤ) = v by omega]
  let t := b + (Nat.find hex : ℤ)
  have htv : t ≤ v := by
    have hn := Nat.find_min' hex (show Moves P g m (b + (v - b).toNat) k from by
      rwa [show b + (↑(v - b).toNat : ℤ) = v by omega])
    dsimp [t]
    omega
  refine ⟨t, by dsimp [t]; omega, htv, Nat.find_spec hex, ?_⟩
  intro u hut hu
  by_cases hb : b ≤ u
  · have hn := Nat.find_min' hex (show Moves P g m (b + (u - b).toNat) k from by
      rwa [show b + (↑(u - b).toNat : ℤ) = u by omega])
    dsimp [t] at hut
    omega
  · obtain ⟨l, hl⟩ := hu
    have huV : u ≤ V := hut.le.trans (htv.trans hv)
    exact hl ((partner_zero_below hm cut huV (by omega) l).trans
      (partner_zero_below hm cut huV (by omega) _).symm)

/-- A finite first depth is unique. -/
theorem FirstAt.unique {P : Entries K} {k : ℕ} {v u : ℤ}
    (hv : FirstAt P g m k v) (hu : FirstAt P g m k u) : v = u := by
  rcases lt_trichotomy v u with h | h | h
  · exact (hu.2 _ h hv.1).elim
  · exact h
  · exact (hv.2 _ h hu.1).elim

/-- A grid shift has a finite first depth through `V` exactly when it is not a multiple of
the least period. If it has one, the depth is uniquely determined. -/
theorem first_motion_iff_not_dvd [NeZero m] {P : Entries K} (hm : LeastGridPeriod P g V m)
    (cut : ∀ r l : ℤ, r < 0 → 0 ≤ l → P r l = 0) {k : ℕ} (hk : g ∣ k) :
    (∃ v : ℤ, v ≤ V ∧ FirstAt P g m k v) ↔ ¬ m ∣ k := by
  constructor
  · rintro ⟨v, _, ⟨⟨l, hl⟩, _⟩⟩ hd
    have hzero : (k : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff k m).mpr hd
    rw [hzero, add_zero] at hl
    exact hl rfl
  · intro hd
    obtain ⟨v, hv, hmove⟩ := moving_depth_exists hm hk hd
    obtain ⟨t, _, htv, hfirst⟩ := first_motion_exists hm cut hv hmove
    exact ⟨t, htv.trans hv, hfirst⟩

/-- The two ranges with a fully fitted low square: the long interval and the doubled
interval at depth zero. -/
def FullLowRange (m c V : ℕ) : Prop := 3 * m ≤ c ∨ (c = 2 * m ∧ V = 0)

/-- The two regimes of the first-motion lemma. In the positive doubled case `f` is the
least previous period, and the first positive depth satisfies `V<f`. -/
inductive Regime (P : Entries K) (g m c V : ℕ) : Prop
  | full (fit : FullLowRange m c V)
  | doubled (f : ℕ) (hc : c = 2 * m) (hV : 0 < V) (hf : f < m) (hVf : V < f)
      (previous : LeastGridPeriod P g ((V : ℤ) - 1) f)

private theorem two_mul_le_of_proper_dvd {f m : ℕ} (hf : f < m) (hdvd : f ∣ m) :
    2 * f ≤ m := by
  obtain ⟨a, ha⟩ := hdvd
  have h₂ : 2 ≤ a := by
    by_contra! h
    have ha' : a = 0 ∨ a = 1 := by omega
    rcases ha' with he | he <;> simp [he] at ha <;> omega
  rw [ha, mul_comm f]
  exact Nat.mul_le_mul_right f h₂

private theorem previous_dvd {P : Entries K} (hm : LeastGridPeriod P g V m)
    {f : ℕ} (hprev : LeastGridPeriod P g ((V : ℤ) - 1) f) : f ∣ m :=
  hprev.dvd ⟨hm.period.1, fun v hv ↦ hm.period.2 v (by omega)⟩

/-- The actual pairs tested at a grade: two low columns, or a supplementary column and a
low partner. -/
inductive TestedPair (p m V : ℕ) (ξ : ℤ) (j l : ℕ) : Prop
  | low (hj : j < m) (hl : l < m) (grade : ξ ≤ V)
  | supplementary (hmj : m ≤ j) (hjp : j < p) (hl : l < m) (grade : ξ + (j : ℤ) ≤ V + 1)

/-- The output read by a pair of columns at grade `ξ`. -/
def output (ξ : ℤ) (j l : ℕ) : ℤ := (j : ℤ) + l + ξ

/-- The raw coefficient in `eq:bracket` on the finite physical horizon. -/
noncomputable def rawRow (P Q : Entries K) (B : ℕ) (i : ℤ) (j l : ℕ) : K :=
  ∑ k ∈ range B, discrepancy P Q k j * bracket P i l k

/-- The placed data. The measured equality is the literal bracket of the two commutators,
not a statement about the first-cost tensor. No tail vanishing of the discrepancy is assumed. -/
structure Data (P Q : Entries K) (g m c p V B : ℕ) : Prop where
  period : LeastGridPeriod P g V m
  depth_fit : V < m
  regime : Regime P g m c V
  head_fit : c ≤ p
  horizon : c ≤ B
  cut_zero : ∀ r l : ℤ, r < 0 → 0 ≤ l → P r l = 0
  cut_P : ∀ k j : ℕ, k < p → p ≤ j → P k j = 0
  cut_Q : ∀ k j : ℕ, k < c → c ≤ j → Q k j = 0
  private_zero : ∀ k < c, ¬ g ∣ k → ∀ j, discrepancy P Q k j = 0
  unit_zero : ∀ k, 0 < k → k < c → discrepancy P Q k 0 = 0
  placed : ∀ ξ j l, TestedPair p m V ξ j l →
    0 ≤ output ξ j l → output ξ j l < c → ¬ (g : ℤ) ∣ output ξ j l →
    rawRow P Q B (output ξ j l) j l + rawRow P Q B (output ξ j l) l j = 0

private theorem FullLowRange.two_mul_le (h : FullLowRange m c V) : 2 * m ≤ c := by
  rcases h with h | ⟨h, _⟩ <;> omega

private theorem Regime.two_mul_le {P : Entries K} (h : Regime P g m c V) : 2 * m ≤ c := by
  cases h with
  | full fit => exact fit.two_mul_le
  | doubled f hc => omega

private theorem TestedPair.output_lt_full {ξ : ℤ} {j l : ℕ} (h : TestedPair p m V ξ j l)
    (hreg : FullLowRange m c V) (hV : V < m) : output ξ j l < c := by
  have htwo := hreg.two_mul_le
  unfold output
  cases h with
  | low hj hl hξ => rcases hreg with h | ⟨h, h'⟩ <;> omega
  | supplementary hmj hjp hl hξ => omega

private theorem TestedPair.tail_depths {ξ : ℤ} {j l k : ℕ} (h : TestedPair p m V ξ j l)
    (hreg : FullLowRange m c V) (hV : V < m) (hk : c ≤ k) :
    ξ + (j : ℤ) - k ≤ 1 - (m : ℤ) ∧ ξ + (l : ℤ) - k ≤ 1 - (m : ℤ) := by
  have htwo := hreg.two_mul_le
  cases h with
  | low hj hl hξ => rcases hreg with h | ⟨h, h'⟩ <;> omega
  | supplementary hmj hjp hl hξ => omega

private theorem fittedBracket_read [NeZero m] {P : Entries K} {T : ℤ}
    (hm : GridPeriodThrough P g T m) {i : ℤ} {l k : ℕ} (hk : g ∣ k)
    (hv : i - (l : ℤ) - k ≤ T) :
    fittedBracket P g i l k =
      partner P g m (i - l - k) l - partner P g m (i - l - k) ((l : ZMod m) + k) := by
  let v := i - (l : ℤ) - k
  have h₁ := partner_read hm hv (l : ℤ)
  have h₂ := partner_read hm hv (↑(l + k) : ℤ)
  change partner P g m v ((l : ℤ) : ZMod m) = _ at h₁
  change partner P g m v ((↑(l + k) : ℤ) : ZMod m) = _ at h₂
  simp only [Int.cast_natCast, Nat.cast_add, Int.cast_add] at h₁ h₂
  change _ = partner P g m v (l : ZMod m) - partner P g m v ((l : ZMod m) + k)
  rw [h₁, h₂]
  have hgrid : (g : ℤ) ∣ i - k ↔ (g : ℤ) ∣ i := by
    constructor
    · intro h
      simpa only [sub_add_cancel] using dvd_add h (Int.natCast_dvd_natCast.mpr hk)
    · intro h
      exact Int.dvd_sub h (Int.natCast_dvd_natCast.mpr hk)
  change fittedBracket P g i l k =
    maskedRow P g v ((l : ℤ) + v) - maskedRow P g v ((l : ℤ) + k + v)
  rw [show (l : ℤ) + v = i - k by dsimp [v]; abel,
    show (l : ℤ) + k + v = i by dsimp [v]; abel]
  unfold fittedBracket bracket maskedRow
  rw [show i - k - v = (l : ℤ) by dsimp [v]; abel,
    show i - v = (l : ℤ) + k by dsimp [v]; abel]
  by_cases hi : (g : ℤ) ∣ i
  · simp only [ite_eq_left hi, ite_eq_left (hgrid.mpr hi), sub_self]
  · have hn : ¬ (g : ℤ) ∣ i - k := fun hh ↦ hi (hgrid.mp hh)
    simp only [ite_eq_right hi, ite_eq_right hn]

private theorem tail_bracket_zero {P : Entries K} {T : ℤ} {s : ℕ}
    (period : LeastGridPeriod P g T s) (cut : ∀ r l : ℤ, r < 0 → 0 ≤ l → P r l = 0)
    {i : ℤ} {l k : ℕ} (hi : i < c) (hpriv : ¬ (g : ℤ) ∣ i) (hk : c ≤ k)
    (hdepth : i - (l : ℤ) - k ≤ 1 - (s : ℤ)) (hfit : i - (l : ℤ) - k ≤ T) :
    bracket P i l k = 0 := by
  have h := maskedRow_zero_above period cut hfit hdepth i
  rw [maskedRow, ite_eq_right hpriv, show i - (i - (l : ℤ) - k) = l + k by abel] at h
  rw [bracket, cut _ _ (by omega) (by omega), h, sub_zero]

private theorem tested_tails_zero {P : Entries K}
    (period : LeastGridPeriod P g V m) (hV : V < m) (regime : Regime P g m c V)
    (cut : ∀ r l : ℤ, r < 0 → 0 ≤ l → P r l = 0)
    {ξ : ℤ} {j l k : ℕ} (tested : TestedPair p m V ξ j l)
    (hi : output ξ j l < c) (hpriv : ¬ (g : ℤ) ∣ output ξ j l) (hk : c ≤ k) :
    bracket P (output ξ j l) l k = 0 ∧ bracket P (output ξ j l) j k = 0 := by
  have hm := period.pos
  cases regime with
  | full fit =>
    obtain ⟨h₁, h₂⟩ := tested.tail_depths fit hV hk
    exact ⟨tail_bracket_zero period cut hi hpriv hk (by unfold output; omega)
        (by unfold output; omega),
      tail_bracket_zero period cut hi hpriv hk (by unfold output; omega)
        (by unfold output; omega)⟩
  | doubled f hc hVpos hf hVf hprev =>
    have htwo := two_mul_le_of_proper_dvd hf (previous_dvd period hprev)
    cases tested with
    | low hj hl hξ =>
      exact ⟨tail_bracket_zero hprev cut hi hpriv hk (by unfold output; omega)
          (by unfold output; omega),
        tail_bracket_zero hprev cut hi hpriv hk (by unfold output; omega)
          (by unfold output; omega)⟩
    | supplementary hmj hjp hl hξ =>
      exact ⟨tail_bracket_zero period cut hi hpriv hk (by unfold output; omega)
          (by unfold output; omega),
        tail_bracket_zero period cut hi hpriv hk (by unfold output; omega)
          (by unfold output; omega)⟩

/-- The truncated, masked coefficient sum. The row is still the actual column `j`. -/
noncomputable def fittedRow (P Q : Entries K) (g c : ℕ) (i : ℤ) (j l : ℕ) : K :=
  ∑ k ∈ range c, discrepancy P Q k j * fittedBracket P g i l k

/-- On tested pairs, tails are killed by the cut and the private upper bound. At a negative
output or a grid output, the padded test is zero without a measurement. -/
theorem fitted_placed_zero {P Q : Entries K} (D : Data P Q g m c p V B)
    {ξ : ℤ} {j l : ℕ} (tested : TestedPair p m V ξ j l) (hic : output ξ j l < c) :
    fittedRow P Q g c (output ξ j l) j l + fittedRow P Q g c (output ξ j l) l j = 0 := by
  let i := output ξ j l
  by_cases hgrid : (g : ℤ) ∣ i
  · simp [i, fittedRow, fittedBracket, hgrid]
  · by_cases hi₀ : 0 ≤ i
    · have he := D.placed ξ j l tested hi₀ hic hgrid
      have read (j' l' : ℕ) (htail : ∀ k : ℕ, c ≤ k → bracket P i l' k = 0) :
          fittedRow P Q g c i j' l' = rawRow P Q B i j' l' := by
        unfold fittedRow
        simp only [fittedBracket, ite_eq_right hgrid, rawRow]
        apply Finset.sum_subset
        · intro k hk
          exact mem_range.mpr ((mem_range.mp hk).trans_le D.horizon)
        · intro k _ hk
          have hk' : c ≤ k := Nat.le_of_not_gt (fun h ↦ hk (mem_range.mpr h))
          rw [htail k hk', mul_zero]
      have ht := fun k hk ↦ tested_tails_zero D.period D.depth_fit D.regime D.cut_zero
        (k := k) tested hic hgrid hk
      rw [read j l (fun k hk ↦ (ht k hk).1), read l j (fun k hk ↦ (ht k hk).2)]
      exact he
    · have zero (j' l' : ℕ) : fittedRow P Q g c i j' l' = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp only [fittedBracket, ite_eq_right hgrid, bracket,
          D.cut_zero _ _ (by omega : i - (k : ℤ) < 0) (by omega : 0 ≤ (l' : ℤ)),
          D.cut_zero _ _ (by omega : i < 0) (by omega : 0 ≤ (l' : ℤ) + k), sub_self, mul_zero]
      rw [zero j l, zero l j, zero_add]

/-- A retained positive row is a grid row inside the repeated union's period. -/
def ActiveRow (g c k : ℕ) : Prop := 0 < k ∧ k < c ∧ g ∣ k

/-- The exact first-cost budget of a column. The supplementary condition is written
as `ξ+j ≤ V+1`, so it depends on the actual column, not its residue. -/
def WithinBudget (p m V : ℕ) (ξ : ℤ) (j : ℕ) : Prop :=
  j < p ∧ ξ ≤ V ∧ (m ≤ j → ξ + (j : ℤ) ≤ V + 1)

private theorem WithinBudget.mono {ξ ξ' : ℤ} {j : ℕ} (h : WithinBudget p m V ξ j)
    (he : ξ' ≤ ξ) : WithinBudget p m V ξ' j :=
  ⟨h.1, he.trans h.2.1, fun hj ↦ by have := h.2.2 hj; omega⟩

/-- The grade at which a row/column entry first meets a moving partner. -/
def firstCost (k j : ℕ) (v : ℤ) : ℤ := (k : ℤ) - j + v

/-- Number of measured first-depth indices from `2-m` to `V`, inclusive. -/
def depthCount (m V : ℕ) : ℕ := V + m - 1

/-- Read a signed partner depth from its nonnegative index. -/
def signedDepth (m n : ℕ) : ℤ := 2 - (m : ℤ) + n

private theorem signedDepth_le {n : ℕ} (hn : n < depthCount m V) :
    signedDepth m n ≤ V := by
  unfold depthCount at hn
  unfold signedDepth
  omega

private theorem FirstAt.lower_bound {P Q : Entries K} (D : Data P Q g m c p V B)
    {k : ℕ} {v : ℤ} (h : FirstAt P g m k v) (hv : v ≤ V) : 2 - (m : ℤ) ≤ v := by
  by_contra! hlow
  obtain ⟨l, hl⟩ := h.1
  exact hl ((partner_zero_below D.period D.cut_zero hv hlow l).trans
    (partner_zero_below D.period D.cut_zero hv hlow _).symm)

private def slot (ξ : ℤ) (j : ℕ) (v : ℤ) : ℤ := (j : ℤ) + ξ - v

/-- The ordered coefficient at a partner depth. It is the discrepancy at the unique
candidate row `j+ξ-v` if that row first moves at this depth, and zero otherwise. -/
noncomputable def orderedCoefficient (P Q : Entries K) (g m c : ℕ) (ξ : ℤ) (j n : ℕ) : K := by
  classical
  let k := (slot ξ j (signedDepth m n)).toNat
  exact if ActiveRow g c k ∧ FirstAt P g m k (signedDepth m n) then discrepancy P Q k j else 0

private theorem orderedCoefficient_eq {P Q : Entries K} {ξ : ℤ} {j n k : ℕ}
    (hk : (slot ξ j (signedDepth m n)).toNat = k)
    (h : ActiveRow g c k ∧ FirstAt P g m k (signedDepth m n)) :
    orderedCoefficient P Q g m c ξ j n = discrepancy P Q k j := by
  unfold orderedCoefficient
  dsimp only
  rw [hk, ite_eq_left h]

private theorem orderedCoefficient_zero {P Q : Entries K} {ξ : ℤ} {j n k : ℕ}
    (hk : (slot ξ j (signedDepth m n)).toNat = k)
    (h : ¬ (ActiveRow g c k ∧ FirstAt P g m k (signedDepth m n))) :
    orderedCoefficient P Q g m c ξ j n = 0 := by
  unfold orderedCoefficient
  dsimp only
  rw [hk, ite_eq_right h]

/-- The ordered sum on one actual column. The argument `y` alone is a partner phase. -/
noncomputable def orderedRow (P Q : Entries K) (g m c V : ℕ) (ξ : ℤ) (j : ℕ)
    (y : ZMod m) : K :=
  partnerRow (depthCount m V) (orderedCoefficient P Q g m c ξ j)
    (fun n ↦ ((slot ξ j (signedDepth m n)) : ZMod m))
    (fun n ↦ partner P g m (signedDepth m n)) y

private noncomputable def gradeTerm (P Q : Entries K) (g m c V : ℕ) (ξ : ℤ) (j k : ℕ)
    (y : ZMod m) : K := by
  classical
  let v : ℤ := ξ + j - k
  exact if ActiveRow g c k ∧ 2 - (m : ℤ) ≤ v ∧ v ≤ V ∧ FirstAt P g m k v then
    discrepancy P Q k j * (partner P g m v y - partner P g m v (y + k))
  else 0

private theorem gradeTerm_eq {P Q : Entries K} {ξ v : ℤ} {j k : ℕ} {y : ZMod m}
    (hv : ξ + (j : ℤ) - k = v)
    (h : ActiveRow g c k ∧ 2 - (m : ℤ) ≤ v ∧ v ≤ V ∧ FirstAt P g m k v) :
    gradeTerm P Q g m c V ξ j k y =
      discrepancy P Q k j * (partner P g m v y - partner P g m v (y + k)) := by
  unfold gradeTerm
  dsimp only
  rw [hv, ite_eq_left h]

private theorem gradeTerm_zero {P Q : Entries K} {ξ v : ℤ} {j k : ℕ} {y : ZMod m}
    (hv : ξ + (j : ℤ) - k = v)
    (h : ¬ (ActiveRow g c k ∧ 2 - (m : ℤ) ≤ v ∧ v ≤ V ∧ FirstAt P g m k v)) :
    gradeTerm P Q g m c V ξ j k y = 0 := by
  unfold gradeTerm
  dsimp only
  rw [hv, ite_eq_right h]

/-- All smaller finite first costs have already been eliminated. The condition does not
require anything of coordinates outside their own low or supplementary budget. -/
def EarlierZero (P Q : Entries K) (g m c p V : ℕ) (ξ : ℤ) : Prop :=
  ∀ (k j : ℕ) (v : ℤ), ActiveRow g c k → 0 < j → v ≤ V → FirstAt P g m k v →
    WithinBudget p m V (firstCost k j v) j → firstCost k j v < ξ → discrepancy P Q k j = 0

private theorem fitted_term_at_grade [NeZero m] {P Q : Entries K} (D : Data P Q g m c p V B)
    {ξ : ℤ} {j : ℕ} (budget : WithinBudget p m V ξ j)
    (earlier : EarlierZero P Q g m c p V ξ) (l k : ℕ) (hk : k < c) :
    discrepancy P Q k j * fittedBracket P g (output ξ j l) l k =
      gradeTerm P Q g m c V ξ j k l := by
  classical
  let v : ℤ := ξ + (j : ℤ) - k
  by_cases hk₀ : k = 0
  · subst k
    simp [gradeTerm, ActiveRow, fittedBracket, bracket]
  · by_cases hgk : g ∣ k
    · have hact : ActiveRow g c k := ⟨Nat.pos_of_ne_zero hk₀, hk, hgk⟩
      by_cases hj₀ : j = 0
      · subst j
        simp [gradeTerm, D.unit_zero k hact.1 hk]
      · have hzeroEarlier (t : ℤ) (ht : t ≤ V) (htfirst : FirstAt P g m k t) (htv : t < v) :
            discrepancy P Q k j = 0 := by
          have hcost : firstCost k j t < ξ := by unfold firstCost; dsimp [v] at htv; omega
          exact earlier k j t hact (Nat.pos_of_ne_zero hj₀) ht htfirst
            (budget.mono hcost.le) hcost
        by_cases hv : v ≤ V
        · have hread := fittedBracket_read D.period.period (i := output ξ j l) (l := l) hgk
            (by dsimp [output, v] at *; omega)
          rw [show output ξ j l - (l : ℤ) - k = v by dsimp [output, v]; abel] at hread
          rw [hread]
          by_cases hMove : Moves P g m v k
          · obtain ⟨t, htlo, htv, hfirst⟩ := first_motion_exists D.period D.cut_zero hv hMove
            by_cases htv' : t = v
            · subst t
              exact (gradeTerm_eq rfl ⟨hact, htlo, hv, hfirst⟩).symm
            · have hz := hzeroEarlier t (htv.trans hv) hfirst (lt_of_le_of_ne htv htv')
              simp [gradeTerm, hz]
          · have hno : ¬ FirstAt P g m k v := fun h ↦ hMove h.1
            rw [gradeTerm_zero (v := v) rfl (fun a ↦ hno a.2.2.2),
              notMoves_eq hMove (l : ZMod m), sub_self, mul_zero]
        · have hjm : j < m := by
            by_contra! hmj
            have hh := budget.2.2 hmj
            dsimp [v] at hv
            omega
          have hkj : k < j := by dsimp [v] at hv; have := budget.2.1; omega
          have hnot : ¬ m ∣ k := fun h ↦
            (Nat.not_le_of_lt (hkj.trans hjm)) (Nat.le_of_dvd hact.1 h)
          obtain ⟨u, hu, hmoves⟩ := moving_depth_exists D.period hgk hnot
          obtain ⟨t, _, htu, hfirst⟩ := first_motion_exists D.period D.cut_zero hu hmoves
          have hz := hzeroEarlier t (htu.trans hu) (hfirst) (by omega)
          simp [gradeTerm, hz]
    · have hz := D.private_zero k hk hgk j
      simp [gradeTerm, hz]

private theorem slot_roundtrip {ξ : ℤ} {j k : ℕ} {v : ℤ} (he : v = ξ + j - k) :
    (slot ξ j v).toNat = k := by dsimp [slot]; omega

/-- Reindex the new grade by partner depth, with an affine inverse for each retained row.
This step uses a bijection only between nonzero summands. -/
theorem grade_sum_ordered {P Q : Entries K}
    (ξ : ℤ) (j : ℕ) (y : ZMod m) :
    (∑ k ∈ range c, gradeTerm P Q g m c V ξ j k y) = orderedRow P Q g m c V ξ j y := by
  classical
  unfold orderedRow partnerRow
  let v (k : ℕ) : ℤ := ξ + (j : ℤ) - k
  let idx (k : ℕ) := (v k - (2 - (m : ℤ))).toNat
  have active (k) (hk : gradeTerm P Q g m c V ξ j k y ≠ 0) :
      ActiveRow g c k ∧ 2 - (m : ℤ) ≤ v k ∧ v k ≤ V ∧ FirstAt P g m k (v k) := by
    unfold gradeTerm at hk
    dsimp only at hk
    split_ifs at hk with h
    · exact h
    · exact (hk rfl).elim
  have hidx (k) (hk : gradeTerm P Q g m c V ξ j k y ≠ 0) :
      signedDepth m (idx k) = v k := by
    have ha := (active k hk).2.1
    dsimp only [idx, signedDepth]
    omega
  refine Finset.sum_bij_ne_zero (fun k _ _ ↦ idx k) ?_ ?_ ?_ ?_
  · intro k _ hk
    have h := active k hk
    apply mem_range.mpr
    dsimp [idx, depthCount]
    omega
  · intro k _ hk k' _ hk' e
    have he := (hidx k hk).symm.trans ((congrArg (signedDepth m) e).trans (hidx k' hk'))
    dsimp [v] at he
    omega
  · intro n hn hnz
    let s := slot ξ j (signedDepth m n)
    let k := s.toNat
    have hs : ActiveRow g c k ∧ FirstAt P g m k (signedDepth m n) := by
      by_contra h
      apply hnz
      rw [orderedCoefficient_zero rfl h, zero_mul]
    have he : (k : ℤ) = s := by have hp := hs.1.1; dsimp [k] at *; omega
    have hv : v k = signedDepth m n := by dsimp [v, s, slot] at *; omega
    have hnV := signedDepth_le (mem_range.mp hn)
    have hbound : (2 : ℤ) - m ≤ v k := by rw [hv]; dsimp [signedDepth]; omega
    have hnz' : gradeTerm P Q g m c V ξ j k y ≠ 0 := by
      rw [gradeTerm_eq hv ⟨hs.1, hv ▸ hbound, hnV, hs.2⟩]
      have hcast : (k : ZMod m) = (s : ZMod m) := by
        rw [← Int.cast_natCast (R := ZMod m), he]
      rw [hcast]
      rw [orderedCoefficient_eq rfl hs] at hnz
      exact hnz
    exact ⟨k, mem_range.mpr hs.1.2.1, hnz', by dsimp [idx]; rw [hv]; dsimp [signedDepth]; omega⟩
  · intro k _ hk
    have h := active k hk
    have hv := hidx k hk
    have hk' : (slot ξ j (v k)).toNat = k := slot_roundtrip rfl
    have hcast : ((slot ξ j (v k)) : ZMod m) = (k : ZMod m) := by
      have he : slot ξ j (v k) = k := by dsimp [slot, v]; abel
      rw [he, Int.cast_natCast]
    dsimp only
    rw [gradeTerm_eq rfl h, orderedCoefficient_eq (hv.symm ▸ hk') ⟨h.1, hv.symm ▸ h.2.2.2⟩,
      hv, hcast]

/-- The complete coefficient separation before applying the ordered elimination theorem. -/
theorem fitted_row_ordered [NeZero m] {P Q : Entries K} (D : Data P Q g m c p V B)
    {ξ : ℤ} {j : ℕ} (budget : WithinBudget p m V ξ j)
    (earlier : EarlierZero P Q g m c p V ξ) (l : ℕ) :
    fittedRow P Q g c (output ξ j l) j l = orderedRow P Q g m c V ξ j l := by
  unfold fittedRow
  rw [← grade_sum_ordered]
  apply Finset.sum_congr rfl
  intro k hk
  exact fitted_term_at_grade D budget earlier l k (mem_range.mp hk)

private theorem orderedCoefficient_active {P Q : Entries K} {ξ : ℤ} {j n : ℕ}
    (h : orderedCoefficient P Q g m c ξ j n ≠ 0) :
    ActiveRow g c (slot ξ j (signedDepth m n)).toNat ∧
      FirstAt P g m (slot ξ j (signedDepth m n)).toNat (signedDepth m n) := by
  unfold orderedCoefficient at h
  dsimp only at h
  split_ifs at h with he
  · exact he
  · exact (h rfl).elim

private theorem ordered_preserves {P Q : Entries K} {ξ : ℤ} {j n b : ℕ} (hbn : b < n)
    (h : orderedCoefficient P Q g m c ξ j n ≠ 0) (y : ZMod m) :
    partner P g m (signedDepth m b) (y + ((slot ξ j (signedDepth m n)) : ZMod m)) =
      partner P g m (signedDepth m b) y := by
  let s := slot ξ j (signedDepth m n)
  have ha := orderedCoefficient_active h
  have hs : 0 ≤ s := by have hp := ha.1.1; change 0 < s.toNat at hp; omega
  have he : (s : ZMod m) = (s.toNat : ZMod m) := by
    rw [← Int.cast_natCast (R := ZMod m), Int.toNat_of_nonneg hs]
  change partner P g m (signedDepth m b) (y + (s : ZMod m)) = _
  rw [he]
  exact (notMoves_eq (ha.2.2 _ (by unfold signedDepth; omega)) y).symm

private theorem first_coefficient_zero {P Q : Entries K} {k j : ℕ} {v ξ : ℤ}
    (hact : ActiveRow g c k) (hfirst : FirstAt P g m k v)
    (hlo : 2 - (m : ℤ) ≤ v) (hv : v ≤ V) (hcost : firstCost k j v = ξ)
    (products : ∀ n < depthCount m V, ∀ y : ZMod m,
      orderedCoefficient P Q g m c ξ j n *
        (partner P g m (signedDepth m n) y -
          partner P g m (signedDepth m n) (y + ((slot ξ j (signedDepth m n)) : ZMod m))) = 0) :
    discrepancy P Q k j = 0 := by
  let n := (v - (2 - (m : ℤ))).toNat
  have hn : n < depthCount m V := by unfold depthCount; dsimp [n]; omega
  have hd : signedDepth m n = v := by dsimp [signedDepth, n]; omega
  have hk : slot ξ j v = k := by unfold firstCost at hcost; unfold slot; omega
  have hcoef : orderedCoefficient P Q g m c ξ j n = discrepancy P Q k j := by
    simp only [orderedCoefficient, hd, hk, Int.toNat_natCast, hact, hfirst, and_self, ite_true]
  obtain ⟨y, hy⟩ := hfirst.1
  have he := products n hn y
  rw [hcoef, hd, hk, Int.cast_natCast] at he
  exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hy)

/-- On the fully measured square, first-motion preservation itself supplies the subgroup
in the ordered last-partner test. -/
private theorem symmetric_full_elimination {A : Type*} [AddCommGroup A] [Finite A] [CharZero K]
    (n : ℕ) (r : ℕ → A → K) (a : ℕ → A) (U : ℕ → A → K)
    (pres : ∀ i j, j < i → i < n → ∀ x, r i x ≠ 0 →
      ∀ y, U j (y + (x - a i)) = U j y)
    (test : ∀ x y, anchoredTensor n r a U x y + anchoredTensor n r a U y x = 0) :
    ∀ i, i < n → ∀ x y, r i x * (U i y - U i (y + (x - a i))) = 0 := by
  let H : AddSubgroup A := AddSubgroup.closure {s | ∃ x, r (n - 1) x ≠ 0 ∧ s = x - a (n - 1)}
  apply symmetric_ordered_elimination n r a U H Set.univ pres
  · simp
  · intro _ x hx
    exact AddSubgroup.subset_closure ⟨x, hx, rfl⟩
  · intro hn j hj y h hh
    have hsub : H ≤ insideStabilizer (⊤ : AddSubgroup A) (U j) := by
      rw [AddSubgroup.closure_le]
      rintro s ⟨x, hx, rfl⟩
      exact ⟨by simp, fun w _ ↦ pres (n - 1) j (by omega) (by omega) x hx w⟩
    exact (hsub hh).2 y (by simp)
  · exact fun x _ ↦ ⟨0, test x⟩
  · intro y
    exact ⟨y, by simp, 0, H.zero_mem, by simp⟩
  · intro _
    exact Or.inl (by simp)

private theorem slot_cast_phase [NeZero m] (x : ZMod m) (ξ v : ℤ) :
    ((slot ξ x.val v) : ZMod m) = x - ((v - ξ : ℤ) : ZMod m) := by
  simp only [slot, Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  abel

private theorem orderedRow_eq_tensor [NeZero m] {P Q : Entries K} (ξ : ℤ) (x y : ZMod m) :
    orderedRow P Q g m c V ξ x.val y =
      anchoredTensor (depthCount m V) (fun n z ↦ orderedCoefficient P Q g m c ξ z.val n)
        (fun n ↦ ((signedDepth m n - ξ : ℤ) : ZMod m))
        (fun n ↦ partner P g m (signedDepth m n)) x y := by
  unfold orderedRow anchoredTensor partnerRow
  apply Finset.sum_congr rfl
  intro n _
  dsimp only
  rw [slot_cast_phase]

private theorem Data.low_fits {P Q : Entries K} (D : Data P Q g m c p V B) : m ≤ p :=
  (show m ≤ c by have := D.regime.two_mul_le; omega).trans D.head_fit

private theorem ordered_pair_zero [NeZero m] {P Q : Entries K} (D : Data P Q g m c p V B)
    {ξ : ℤ} {j l : ℕ} (hpair : TestedPair p m V ξ j l) (hio : output ξ j l < c)
    (hj : WithinBudget p m V ξ j) (hl : WithinBudget p m V ξ l)
    (earlier : EarlierZero P Q g m c p V ξ) :
    orderedRow P Q g m c V ξ j l + orderedRow P Q g m c V ξ l j = 0 := by
  have h := fitted_placed_zero D hpair hio
  have h' := fitted_row_ordered D hl earlier j
  rw [show output ξ l j = output ξ j l by unfold output; abel] at h'
  rwa [fitted_row_ordered D hj earlier l, h'] at h

private theorem partner_period_of_gridPeriod [NeZero m] {P : Entries K} {T T' s v : ℤ}
    (hm : GridPeriodThrough P g T m) (hs : GridPeriodThrough P g T' s)
    (hv : v ≤ T) (hv' : v ≤ T') : Function.Periodic (partner P g m v) (s : ZMod m) := by
  intro x
  obtain ⟨l, rfl⟩ := ZMod.intCast_surjective x
  rw [← Int.cast_add, partner_read hm hv, partner_read hm hv,
    show l + s + v = l + v + s by abel, hs.2 v hv']

/-- The measured cross for a positive grade in the doubled regime. -/
def doubledCross (m f V : ℕ) (ξ : ℤ) : Set (ZMod m) :=
  {x | x.val < f ∨ x.val % f = ((V : ℤ) - ξ).toNat}

private theorem doubledCross_output_fit [NeZero m] {f : ℕ} {ξ : ℤ}
    (hξ₀ : 0 < ξ) (hξ : ξ ≤ V) (hVf : V < f) (hfm : f < m) (hdiv : f ∣ m)
    {x : ZMod m} (hx : x ∈ doubledCross m f V ξ) (y : ZMod m) :
    output ξ x.val y.val < 2 * m := by
  have htwo := two_mul_le_of_proper_dvd hfm hdiv
  have hy := y.val_lt
  rcases hx with h | h
  · unfold output
    omega
  · obtain ⟨a, ha⟩ := hdiv
    have hfpos : 0 < f := by omega
    have hdiv' : x.val < a * f := by rw [mul_comm a f, ← ha]; exact x.val_lt
    have hd : x.val / f < a := (Nat.div_lt_iff_lt_mul hfpos).mpr hdiv'
    have he := Nat.mul_le_mul_left f (Nat.succ_le_of_lt hd)
    rw [Nat.mul_succ, ← ha] at he
    have hmod := Nat.mod_add_div x.val f
    rw [h] at hmod
    unfold output
    omega

private theorem low_products_doubled [NeZero m] [CharZero K] {P Q : Entries K}
    (D : Data P Q g m c p V B) {ξ : ℤ} {f : ℕ}
    (hc : c = 2 * m) (hξ₀ : 0 < ξ) (hξ : ξ ≤ V) (hfm : f < m) (hVf : V < f)
    (hprev : LeastGridPeriod P g ((V : ℤ) - 1) f)
    (test : ∀ x y, output ξ x.val y.val < c →
      anchoredTensor (depthCount m V) (fun n z ↦ orderedCoefficient P Q g m c ξ z.val n)
        (fun n ↦ ((signedDepth m n - ξ : ℤ) : ZMod m))
        (fun n ↦ partner P g m (signedDepth m n)) x y +
      anchoredTensor (depthCount m V) (fun n z ↦ orderedCoefficient P Q g m c ξ z.val n)
        (fun n ↦ ((signedDepth m n - ξ : ℤ) : ZMod m))
        (fun n ↦ partner P g m (signedDepth m n)) y x = 0) :
    ∀ n, n < depthCount m V → ∀ x y : ZMod m,
      orderedCoefficient P Q g m c ξ x.val n *
        (partner P g m (signedDepth m n) y -
          partner P g m (signedDepth m n) (y + (x - ((signedDepth m n - ξ : ℤ) : ZMod m)))) =
          0 := by
  let n := depthCount m V
  let r (j : ℕ) (x : ZMod m) := orderedCoefficient P Q g m c ξ x.val j
  let a (j : ℕ) : ZMod m := ((signedDepth m j - ξ : ℤ) : ZMod m)
  let U (j : ℕ) := partner P g m (signedDepth m j)
  let I := doubledCross m f V ξ
  let H := AddSubgroup.zmultiples (f : ZMod m)
  let u := ((V : ℤ) - ξ).toNat
  have hu : (u : ℤ) = (V : ℤ) - ξ := by dsimp [u]; omega
  have huf : u < f := by omega
  have hdiv := previous_dvd D.period hprev
  have htop : signedDepth m (n - 1) = (V : ℤ) := by dsimp [n, signedDepth, depthCount]; omega
  have hanchor : a (n - 1) = (u : ZMod m) := by
    dsimp only [a]
    rw [htop, ← hu, Int.cast_natCast]
  have last_active (x : ZMod m) (hx : r (n - 1) x ≠ 0) : x ∈ I ∧ x - a (n - 1) ∈ H := by
    let k := (slot ξ x.val (signedDepth m (n - 1))).toNat
    have hd := orderedCoefficient_active (show orderedCoefficient P Q g m c ξ x.val (n - 1) ≠ 0
      from hx)
    have hk : ActiveRow g c k := hd.1
    have hfirst : FirstAt P g m k (V : ℤ) := by
      have ht : FirstAt P g m k (signedDepth m (n - 1)) := hd.2
      rwa [htop] at ht
    have hf : f ∣ k := hprev.dvd (gridPeriod_of_stationary D.period.period (by omega) hk.2.2
      (fun v hv ↦ hfirst.2 v (by omega)))
    have hslot : (k : ℤ) = slot ξ x.val (signedDepth m (n - 1)) := by
      rw [show k = (slot ξ x.val (signedDepth m (n - 1))).toNat from rfl]
      apply Int.toNat_of_nonneg
      have hkpos := hk.1
      dsimp only [k] at hkpos
      omega
    have hrow : x.val = u + k := by rw [htop, slot] at hslot; omega
    constructor
    · right
      rw [hrow, Nat.add_mod, Nat.mod_eq_zero_of_dvd hf, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt huf]
    · obtain ⟨b, hb⟩ := hf
      have hxk : x - a (n - 1) = (k : ZMod m) := by
        rw [hanchor, ← ZMod.natCast_zmod_val x, hrow, Nat.cast_add, add_comm, add_sub_cancel_right]
      rw [hxk]
      refine ⟨(b : ℤ), ?_⟩
      change (b : ℤ) • (f : ZMod m) = (k : ZMod m)
      rw [zsmul_eq_mul, Int.cast_natCast, hb, Nat.cast_mul, mul_comm]
  apply symmetric_ordered_elimination n r a U H I
  · intro j b hbj _ x hx y
    rw [← slot_cast_phase]
    exact ordered_preserves hbj hx y
  · intro _
    left
    rw [hanchor, ZMod.val_natCast_of_lt (huf.trans hfm)]
    exact huf
  · intro _ x hx
    exact (last_active x hx).2
  · intro _ j hj y s hs
    rcases hs with ⟨b, rfl⟩
    have hdepth : signedDepth m j ≤ (V : ℤ) - 1 := by
      dsimp [n, depthCount] at hj
      unfold signedDepth
      omega
    change partner P g m (signedDepth m j) (y + b • (f : ZMod m)) =
      partner P g m (signedDepth m j) y
    simpa only [Int.cast_natCast] using
      ((partner_period_of_gridPeriod D.period.period hprev.period (by omega) hdepth).zsmul b) y
  · intro x hx
    refine ⟨0, fun y ↦ test x y ?_⟩
    rw [hc]
    exact doubledCross_output_fit hξ₀ hξ hVf hfm hdiv hx y
  · intro y
    let z : ZMod m := (y.val % f : ℕ)
    have hzf : y.val % f < f := Nat.mod_lt _ hprev.pos
    have hz : z ∈ I := by
      left
      rw [show z.val = y.val % f from ZMod.val_natCast_of_lt (hzf.trans hfm)]
      exact hzf
    let b : ℤ := (y.val / f : ℕ)
    refine ⟨z, hz, b • (f : ZMod m), ⟨b, rfl⟩, ?_⟩
    have he := congrArg (fun j : ℕ ↦ (j : ZMod m)) (Nat.mod_add_div y.val f)
    symm
    simpa only [z, b, zsmul_eq_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_zmod_val, mul_comm] using he
  · intro _
    exact Or.inl (fun x hx ↦ (last_active x hx).1)

/-- With all smaller grades removed, symmetric elimination kills every low coordinate
at the current first cost. -/
theorem low_at_first_cost [NeZero m] [CharZero K] {P Q : Entries K} (D : Data P Q g m c p V B)
    {ξ : ℤ} (hξ : ξ ≤ V) (earlier : EarlierZero P Q g m c p V ξ) :
    ∀ (k j : ℕ) (v : ℤ), j < m → ActiveRow g c k → v ≤ V → FirstAt P g m k v →
      firstCost k j v = ξ → discrepancy P Q k j = 0 := by
  let r (n : ℕ) (x : ZMod m) := orderedCoefficient P Q g m c ξ x.val n
  let a (n : ℕ) : ZMod m := ((signedDepth m n - ξ : ℤ) : ZMod m)
  let U (n : ℕ) := partner P g m (signedDepth m n)
  have hp : ∀ n b, b < n → n < depthCount m V → ∀ x, r n x ≠ 0 →
      ∀ y, U b (y + (x - a n)) = U b y := by
    intro n b hb _ x hx y
    rw [← slot_cast_phase]
    exact ordered_preserves hb hx y
  have htest : ∀ x y : ZMod m, output ξ x.val y.val < c →
      anchoredTensor (depthCount m V) r a U x y +
        anchoredTensor (depthCount m V) r a U y x = 0 := by
    intro x y hio
    rw [← orderedRow_eq_tensor, ← orderedRow_eq_tensor]
    have hx : WithinBudget p m V ξ x.val :=
      ⟨x.val_lt.trans_le D.low_fits, hξ, fun h ↦ (Nat.not_le_of_lt x.val_lt h).elim⟩
    have hy : WithinBudget p m V ξ y.val :=
      ⟨y.val_lt.trans_le D.low_fits, hξ, fun h ↦ (Nat.not_le_of_lt y.val_lt h).elim⟩
    simpa only [ZMod.natCast_zmod_val] using
      ordered_pair_zero D (.low x.val_lt y.val_lt hξ) hio hx hy earlier
  have products : ∀ n, n < depthCount m V → ∀ x y, r n x * (U n y - U n (y + (x - a n))) = 0 := by
    cases D.regime with
    | full fit =>
      apply symmetric_full_elimination (depthCount m V) r a U hp
      intro x y
      have tested := TestedPair.low (p := p) x.val_lt y.val_lt hξ
      exact htest x y (tested.output_lt_full fit D.depth_fit)
    | doubled f hc hVpos hf hVf hprev =>
      by_cases hpos : 0 < ξ
      · exact low_products_doubled D hc hpos hξ hf hVf hprev htest
      · apply symmetric_full_elimination (depthCount m V) r a U hp
        intro x y
        have hx := x.val_lt
        have hy := y.val_lt
        apply htest
        unfold output
        omega
  intro k j v hj hk hv hfirst he
  apply first_coefficient_zero hk hfirst (FirstAt.lower_bound D hfirst hv) hv he
  intro n hn y
  have hh := products n hn (j : ZMod m) y
  dsimp only [r, a, U] at hh
  rwa [← slot_cast_phase, ZMod.val_natCast_of_lt hj] at hh

private theorem orderedRow_low_zero {P Q : Entries K}
    {ξ : ℤ} {j : ℕ} (hj : j < m)
    (low : ∀ (k j : ℕ) (v : ℤ), j < m → ActiveRow g c k → v ≤ V → FirstAt P g m k v →
      firstCost k j v = ξ → discrepancy P Q k j = 0) (y : ZMod m) :
    orderedRow P Q g m c V ξ j y = 0 := by
  classical
  unfold orderedRow partnerRow
  apply Finset.sum_eq_zero
  intro n hn
  by_cases hz : orderedCoefficient P Q g m c ξ j n = 0
  · rw [hz, zero_mul]
  · let v := signedDepth m n
    let s := slot ξ j v
    let k := s.toNat
    have ha := orderedCoefficient_active hz
    have hs : (k : ℤ) = s := by have hp := ha.1.1; change 0 < s.toNat at hp; dsimp [k]; omega
    have hcost : firstCost k j v = ξ := by rw [firstCost, hs]; dsimp [s, slot]; abel
    have he := low k j v hj ha.1 (signedDepth_le (mem_range.mp hn)) ha.2 hcost
    rw [orderedCoefficient_eq rfl ha, he, zero_mul]

/-- After the low square has been cleared at a grade, fixed-row elimination on the
supplementary tests kills the actual high column, not a reduced representative of it. -/
theorem supplementary_at_first_cost [NeZero m] [CharZero K] {P Q : Entries K}
    (D : Data P Q g m c p V B) {ξ : ℤ} {j : ℕ} (hj : m ≤ j) (hjp : j < p)
    (hξj : ξ + (j : ℤ) ≤ V + 1) (earlier : EarlierZero P Q g m c p V ξ)
    (low : ∀ (k j : ℕ) (v : ℤ), j < m → ActiveRow g c k → v ≤ V → FirstAt P g m k v →
      firstCost k j v = ξ → discrepancy P Q k j = 0) :
    ∀ (k : ℕ) (v : ℤ), ActiveRow g c k → v ≤ V → FirstAt P g m k v →
      firstCost k j v = ξ → discrepancy P Q k j = 0 := by
  have hm := D.period.pos
  have hξ : ξ ≤ V := by omega
  have budget : WithinBudget p m V ξ j := ⟨hjp, hξ, fun _ ↦ hξj⟩
  have hrow (y : ZMod m) : orderedRow P Q g m c V ξ j y = 0 := by
    have hy : WithinBudget p m V ξ y.val :=
      ⟨y.val_lt.trans_le D.low_fits, hξ, fun h ↦ (Nat.not_le_of_lt y.val_lt h).elim⟩
    have hio : output ξ j y.val < c := by
      have hc := D.regime.two_mul_le
      have hy' := y.val_lt
      have hV := D.depth_fit
      unfold output
      omega
    have he := ordered_pair_zero D (.supplementary hj hjp y.val_lt hξj) hio budget hy earlier
    rw [orderedRow_low_zero y.val_lt low, add_zero, ZMod.natCast_zmod_val] at he
    exact he
  have products := fixed_row_elimination (depthCount m V) (orderedCoefficient P Q g m c ξ j)
    (fun n ↦ ((slot ξ j (signedDepth m n)) : ZMod m))
    (fun n ↦ partner P g m (signedDepth m n))
    (fun _ _ h _ ↦ ordered_preserves h) 0 hrow
  intro k v hk hv hfirst he
  exact first_coefficient_zero hk hfirst (FirstAt.lower_bound D hfirst hv) hv he products

/-- Finite upward induction on first cost in both fitting regimes.
The large-column branches never reduce the coefficient column modulo `m`. -/
theorem first_cost_induction [NeZero m] [CharZero K] {P Q : Entries K}
    (D : Data P Q g m c p V B) :
    ∀ (k j : ℕ) (v : ℤ), ActiveRow g c k → 0 < j → v ≤ V → FirstAt P g m k v →
      WithinBudget p m V (firstCost k j v) j → discrepancy P Q k j = 0 := by
  classical
  let b : ℤ := -(p : ℤ) - m
  let Bad (n : ℕ) : Prop := ∃ (k j : ℕ) (v : ℤ),
    ActiveRow g c k ∧ 0 < j ∧ v ≤ V ∧ FirstAt P g m k v ∧
    WithinBudget p m V (firstCost k j v) j ∧ firstCost k j v = b + n ∧ discrepancy P Q k j ≠ 0
  have start (k j v) (hj : j < p) (hv : 2 - (m : ℤ) ≤ v) : b ≤ firstCost k j v := by
    dsimp [b, firstCost]
    omega
  have noBad : ¬ ∃ n, Bad n := by
    intro he
    let n := Nat.find he
    let ξ : ℤ := b + n
    obtain ⟨k, j, v, hk, hj, hv, hfirst, budget, cost, hn⟩ := Nat.find_spec he
    change firstCost k j v = ξ at cost
    have hξ : ξ ≤ V := by rw [← cost]; exact budget.2.1
    have earlier : EarlierZero P Q g m c p V ξ := by
      intro k' j' v' hk' hj' hv' hf' hb' hlt
      by_contra hz
      have hstart := start k' j' v' hb'.1 (FirstAt.lower_bound D hf' hv')
      let n' := (firstCost k' j' v' - b).toNat
      have hcost : firstCost k' j' v' = b + (n' : ℤ) := by dsimp [n']; omega
      have hmin := Nat.find_min' he (show Bad n' from ⟨k', j', v', hk', hj', hv', hf', hb',
        hcost, hz⟩)
      change n ≤ n' at hmin
      change firstCost k' j' v' < b + (n : ℤ) at hlt
      omega
    have low := low_at_first_cost D hξ earlier
    by_cases hjm : j < m
    · exact hn (low k j v hjm hk hv hfirst cost)
    · have hjm' := Nat.le_of_not_gt hjm
      have hξj : ξ + (j : ℤ) ≤ V + 1 := by rw [← cost]; exact budget.2.2 hjm'
      exact hn (supplementary_at_first_cost D hjm' budget.1 hξj earlier low k v hk hv hfirst cost)
  intro k j v hk hj hv hfirst budget
  by_contra hz
  have hstart := start k j v budget.1 (FirstAt.lower_bound D hfirst hv)
  let n := (firstCost k j v - b).toNat
  have hcost : firstCost k j v = b + (n : ℤ) := by dsimp [n]; omega
  exact noBad ⟨n, k, j, v, hk, hj, hv, hfirst, budget, hcost, hz⟩

/-- `eq:placed-upper` and `eq:all-columns` in the long and doubled regimes.
The second conclusion reads every positive actual column. -/
theorem first_motion_vanishing [NeZero m] [CharZero K] {P Q : Entries K}
    (D : Data P Q g m c p V B) :
    (∀ k j, 0 < k → k ≤ j → j < m → discrepancy P Q k j = 0) ∧
    (∀ (k j : ℕ) (v : ℤ), 0 < j → ActiveRow g c k → v ≤ V → FirstAt P g m k v →
      (k : ℤ) + v ≤ V + 1 → discrepancy P Q k j = 0) := by
  have hc := D.regime.two_mul_le
  refine ⟨?_, ?_⟩
  · intro k j hk hkj hj
    have hkc : k < c := by omega
    by_cases hgk : g ∣ k
    · have hnd : ¬ m ∣ k := fun h ↦ (Nat.not_le_of_lt (hkj.trans_lt hj)) (Nat.le_of_dvd hk h)
      obtain ⟨v, hv, hmove⟩ := moving_depth_exists D.period hgk hnd
      obtain ⟨t, _, htv, hfirst⟩ := first_motion_exists D.period D.cut_zero hv hmove
      refine first_cost_induction D k j t ⟨hk, hkc, hgk⟩ (by omega) (htv.trans hv) hfirst
        ⟨hj.trans_le D.low_fits, ?_, fun h ↦ (Nat.not_le_of_lt hj h).elim⟩
      unfold firstCost
      omega
    · exact D.private_zero k hkc hgk j
  · intro k j v hj hk hv hfirst ht
    by_cases hjp : j < p
    · exact first_cost_induction D k j v hk hj hv hfirst
        ⟨hjp, by unfold firstCost; omega, fun _ ↦ by unfold firstCost; omega⟩
    · unfold discrepancy
      rw [D.cut_P k j (hk.2.1.trans_le D.head_fit) (Nat.le_of_not_gt hjp),
        D.cut_Q k j hk.2.1 (D.head_fit.trans (Nat.le_of_not_gt hjp)), sub_self]

/-- In the positive doubled regime the minimal admissible period excludes `V≥f`:
the previous period then passes the test through its own depth `f-1`. -/
theorem doubled_regime_of_least_admissible {P : Entries K} {f : ℕ}
    (hc : c = 2 * m) (hV : 0 < V) (hf : f < m)
    (hm : LeastGridPeriod P g V m) (hprev : LeastGridPeriod P g ((V : ℤ) - 1) f)
    (least : ∀ a : ℕ, g ∣ a → a ∣ c → GridPeriodThrough P g ((a : ℤ) - 1) a → c ≤ a) :
    Regime P g m c V := by
  refine Regime.doubled f hc hV hf ?_ hprev
  by_contra! h
  have hgc : g ∣ f := Int.natCast_dvd_natCast.mp hprev.period.1
  have hfc : f ∣ c := hc ▸ dvd_mul_of_dvd_right (previous_dvd hm hprev) 2
  have hp : GridPeriodThrough P g ((f : ℤ) - 1) f :=
    ⟨hprev.period.1, fun v hv ↦ hprev.period.2 v (by omega)⟩
  have he := least f hgc hfc hp
  omega

section FiniteCommutator

open PowerSeries Matrix SkewRestorationClock.Operators
open ShiftContraction (entry)

variable {N : ℕ}

private theorem entry_on_board (A : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (r c : Fin (N + 1)) : entry A (r.val : ℤ) (c.val : ℤ) = A r c := by
  simp [entry, show r.val ≤ N by omega, show c.val ≤ N by omega]

private theorem entry_above_board_col (A : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    {r c : ℤ} (hc : (N : ℤ) < c) : entry A r c = 0 := by
  simp [entry, show ¬ (0 ≤ c ∧ c ≤ N) by omega]

private theorem entry_below_board_row (A : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    {r c : ℤ} (hr : r < 0) : entry A r c = 0 := by
  simp [entry, show ¬ (0 ≤ r ∧ r ≤ N) by omega]

/-- The coefficient of the actual finite matrix commutator is `eq:bracket`.
Entries off the physical board use the same zero padding as `ShiftContraction.entry`. -/
theorem finite_commutator_entry (P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (i j l : Fin (N + 1)) :
    (mulMat N (ofVec N ((P - Q).col j)) * P -
      P * mulMat N (ofVec N ((P - Q).col j))) i l =
      rawRow (entry P) (entry Q) (N + 1) (i.val : ℤ) j.val l.val := by
  let f := ofVec N ((P - Q).col j)
  let G := ofVec N (P.col l)
  let F (k : ℕ) := discrepancy (entry P) (entry Q) k j.val
  have hf (k : ℕ) (hk : k < N + 1) : coeff k f = F k := by
    let a : Fin (N + 1) := ⟨k, hk⟩
    change coeff (a : ℕ) (ofVec N ((P - Q).col j)) =
      entry P (a.val : ℤ) (j.val : ℤ) - entry Q (a.val : ℤ) (j.val : ℤ)
    rw [coeff_ofVec_fin, entry_on_board, entry_on_board]
    rfl
  have hleft : (mulMat N f * P) i l =
      ∑ k ∈ range (N + 1), F k * entry P ((i.val : ℤ) - k) l.val := by
    have hact : (mulMat N f * P).col l = coeffVec N (f * G) := by
      rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
        ← coeffVec_ofVec (P.col l), mulMat_mulVec]
    have hcoeff := congrFun hact i
    change (mulMat N f * P) i l = coeff i.val (f * G) at hcoeff
    rw [hcoeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsmall : (∑ k ∈ range (i.val + 1), coeff k f * coeff (i.val - k) G) =
        ∑ k ∈ range (i.val + 1), F k * entry P ((i.val : ℤ) - k) l.val := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      have hkc : ((i.val - k : ℕ) : ℤ) = (i.val : ℤ) - k := by omega
      let a : Fin (N + 1) := ⟨i.val - k, by omega⟩
      have hG : coeff (i.val - k) G = entry P ((i.val : ℤ) - k) l.val := by
        change coeff (a : ℕ) (ofVec N (P.col l)) = _
        rw [coeff_ofVec_fin, ← hkc]
        change P a l = entry P (a.val : ℤ) (l.val : ℤ)
        rw [entry_on_board]
      rw [hf k (by omega), hG]
    rw [hsmall]
    apply Finset.sum_subset (range_mono (by omega))
    intro k _ hk
    have hk' : i.val < k := by
      have he : ¬ k < i.val + 1 := fun h ↦ hk (mem_range.mpr h)
      omega
    rw [entry_below_board_row P (by omega : (i.val : ℤ) - k < 0), mul_zero]
  have hright : (P * mulMat N f) i l =
      ∑ k ∈ range (N + 1), F k * entry P i.val ((l.val : ℤ) + k) := by
    let T (r : ℕ) := if l.val ≤ r then entry P i.val r * F (r - l.val) else 0
    rw [Matrix.mul_apply]
    have hr : (∑ k : Fin (N + 1), P i k * mulMat N f k l) = ∑ k : Fin (N + 1), T k.val := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : l.val ≤ k.val
      · rw [mulMat_apply, ite_eq_left hk, hf _ (by omega)]
        dsimp only [T]
        rw [ite_eq_left hk, entry_on_board]
      · rw [mulMat_apply, ite_eq_right hk, mul_zero]
        exact (ite_eq_right hk).symm
    rw [hr, Fin.sum_univ_eq_sum_range T (N + 1)]
    have ht (r : ℕ) (h : T r ≠ 0) : l.val ≤ r := by
      by_contra hn
      exact h (ite_eq_right hn)
    refine Finset.sum_bij_ne_zero (fun r _ _ ↦ r - l.val) ?_ ?_ ?_ ?_
    · intro r hr _
      exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le ..) (mem_range.mp hr))
    · intro r _ hr r' _ hr' he
      have h₁ := ht r hr
      have h₂ := ht r' hr'
      omega
    · intro k _ hk
      have hfit : l.val + k < N + 1 := by
        by_contra! h
        apply hk
        rw [entry_above_board_col P (by omega : (N : ℤ) < (l.val : ℤ) + k), mul_zero]
      have hT : T (l.val + k) = F k * entry P i.val ((l.val : ℤ) + k) := by
        dsimp only [T]
        rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Nat.cast_add, mul_comm]
      exact ⟨l.val + k, mem_range.mpr hfit, fun h ↦ hk (hT.symm.trans h),
        Nat.add_sub_cancel_left _ _⟩
    · intro r _ hr
      have hle := ht r hr
      dsimp only [T]
      rw [ite_eq_left hle, show (l.val : ℤ) + (↑(r - l.val) : ℤ) = r by omega, mul_comm]
  change (mulMat N f * P) i l - (P * mulMat N f) i l = _
  rw [hleft, hright, ← Finset.sum_sub_distrib]
  unfold rawRow bracket
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [F]
  ring

/-- The physical matrix commutator driven by the `j`th discrepancy column. -/
noncomputable def finiteCommutator (A A' : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (j : Fin (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
  mulMat N (ofVec N ((A - A').col j)) * A - A * mulMat N (ofVec N ((A - A').col j))

private theorem rawRow_of_physical_entries {P Q : Entries K}
    {A A' : Matrix (Fin (N + 1)) (Fin (N + 1)) K}
    (fitP : ∀ r l : Fin (N + 1), A r l = P (r.val : ℤ) l.val)
    (fitQ : ∀ r l : Fin (N + 1), A' r l = Q (r.val : ℤ) l.val)
    (fit : 2 * p ≤ N + 2) (hc : c ≤ p) {i : ℤ} {j l : ℕ}
    (hi₀ : 0 ≤ i) (hi : i < c) (hj : j < p) (hl : l < p)
    (cut : ∀ r l : ℤ, r < 0 → 0 ≤ l → P r l = 0)
    (tails : ∀ k ≥ c, bracket P i l k = 0) :
    rawRow (entry A) (entry A') (N + 1) i j l = rawRow P Q (N + 1) i j l := by
  have fitRead (X : Matrix (Fin (N + 1)) (Fin (N + 1)) K) (M : Entries K)
      (hM : ∀ r l : Fin (N + 1), X r l = M (r.val : ℤ) l.val)
      (r l : ℤ) (hr₀ : 0 ≤ r) (hr : r ≤ N) (hl₀ : 0 ≤ l) (hlN : l ≤ N) :
      entry X r l = M r l := by
    let rr : Fin (N + 1) := ⟨r.toNat, by omega⟩
    let ll : Fin (N + 1) := ⟨l.toNat, by omega⟩
    have he := (entry_on_board X rr ll).trans (hM rr ll)
    change entry X ((r.toNat : ℕ) : ℤ) ((l.toNat : ℕ) : ℤ) =
      M ((r.toNat : ℕ) : ℤ) ((l.toNat : ℕ) : ℤ) at he
    rwa [Int.toNat_of_nonneg hr₀, Int.toNat_of_nonneg hl₀] at he
  unfold rawRow
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  have hdisc : discrepancy (entry A) (entry A') k j = discrepancy P Q k j := by
    rw [discrepancy, discrepancy, fitRead A P fitP _ _ (by omega) (by omega) (by omega) (by omega),
      fitRead A' Q fitQ _ _ (by omega) (by omega) (by omega) (by omega)]
  have hfirst : entry A (i - k) l = P (i - k) l := by
    by_cases hr : 0 ≤ i - (k : ℤ)
    · exact fitRead A P fitP _ _ hr (by omega) (by omega) (by omega)
    · rw [entry_below_board_row A (by omega), cut _ _ (by omega) (by omega)]
  have hsecond : entry A i ((l : ℤ) + k) = P i ((l : ℤ) + k) := by
    by_cases hs : (l : ℤ) + k ≤ N
    · exact fitRead A P fitP _ _ hi₀ (by omega) (by omega) hs
    · have htail : c ≤ k := by omega
      have he := tails k htail
      rw [bracket, cut _ _ (by omega) (by omega), zero_sub] at he
      rw [entry_above_board_col A (by omega), neg_eq_zero.mp he]
  rw [hdisc, bracket, bracket, hfirst, hsecond]

/-- Construct the placed readout directly from physical matrix commutators. No equality
of physical and bilateral entries outside the horizon is needed. -/
theorem Data.of_physical_placed {P Q : Entries K}
    (A A' : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (fitP : ∀ r l : Fin (N + 1), A r l = P (r.val : ℤ) l.val)
    (fitQ : ∀ r l : Fin (N + 1), A' r l = Q (r.val : ℤ) l.val)
    (fit : 2 * p ≤ N + 2) (period : LeastGridPeriod P g V m)
    (hV : V < m) (regime : Regime P g m c V) (hc : c ≤ p)
    (cut_zero : ∀ r l : ℤ, r < 0 → 0 ≤ l → P r l = 0)
    (cut_P : ∀ k j : ℕ, k < p → p ≤ j → P k j = 0)
    (cut_Q : ∀ k j : ℕ, k < c → c ≤ j → Q k j = 0)
    (private_zero : ∀ k < c, ¬ g ∣ k → ∀ j, discrepancy P Q k j = 0)
    (unit_zero : ∀ k, 0 < k → k < c → discrepancy P Q k 0 = 0)
    (placed : ∀ (ξ : ℤ) (i j l : Fin (N + 1)), TestedPair p m V ξ j.val l.val →
      (i.val : ℤ) = output ξ j.val l.val → (i.val : ℤ) < c → ¬ (g : ℤ) ∣ (i.val : ℤ) →
      finiteCommutator A A' j i l + finiteCommutator A A' l i j = 0) :
    Data P Q g m c p V (N + 1) := by
  have htwo := regime.two_mul_le
  have hm := period.pos
  have hp : 2 ≤ p := by omega
  refine ⟨period, hV, regime, hc, by omega, cut_zero, cut_P, cut_Q, private_zero, unit_zero, ?_⟩
  intro ξ j l tested hi₀ hi hpriv
  have hm_le : m ≤ p := by omega
  have hcols : j < p ∧ l < p := by
    cases tested with
    | low hj hl => exact ⟨hj.trans_le hm_le, hl.trans_le hm_le⟩
    | supplementary hmj hjp hl => exact ⟨hjp, hl.trans_le hm_le⟩
  let i := output ξ j l
  let r : Fin (N + 1) := ⟨i.toNat, by omega⟩
  let j' : Fin (N + 1) := ⟨j, by have := hcols.1; omega⟩
  let l' : Fin (N + 1) := ⟨l, by have := hcols.2; omega⟩
  have hr : (r.val : ℤ) = i := Int.toNat_of_nonneg hi₀
  have he := placed ξ r j' l' tested hr (hr.symm ▸ hi) (hr.symm ▸ hpriv)
  unfold finiteCommutator at he
  rw [finite_commutator_entry, finite_commutator_entry, hr] at he
  change rawRow (entry A) (entry A') (N + 1) i j l +
    rawRow (entry A) (entry A') (N + 1) i l j = 0 at he
  have ht := fun k hk ↦ tested_tails_zero period hV regime cut_zero (k := k) tested hi hpriv hk
  rw [rawRow_of_physical_entries fitP fitQ fit hc hi₀ hi hcols.1 hcols.2 cut_zero
      (fun k hk ↦ (ht k hk).1),
    rawRow_of_physical_entries fitP fitQ fit hc hi₀ hi hcols.2 hcols.1 cut_zero
      (fun k hk ↦ (ht k hk).2)] at he
  exact he

end FiniteCommutator

end FirstMotion
end SkewRestorationTensor
