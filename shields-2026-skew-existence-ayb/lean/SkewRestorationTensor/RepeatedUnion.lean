/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RepeatedUnion.lean (cited tensor)
import SkewRestorationClock.Words.Basic
import SkewRestorationTensor.PermanentRises

/-!
# The walk of a repeated union of labels

A period containing the physical first prefix has positive excess. The bilateral walk of the
period uses the actual binary labels and has exactly that excess many permanent rises per period,
including one at zero. These are the counting inputs to `lem:rise`.
-/

open scoped BigOperators

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words

/-- Sum of the first `r` steps in a period, excluding the endpoint. -/
def periodPrefix (f : ℕ → ℤ) (r : ℕ) : ℤ := ∑ j ∈ Finset.range r, f j

/-- The bilateral walk with first-period steps `f` and positive period length `c`. -/
def periodicHeight (f : ℕ → ℤ) (c : ℕ) (t : ℤ) : ℤ :=
  (t / (c : ℤ)) * periodPrefix f c + periodPrefix f (t % (c : ℤ)).toNat

private theorem periodicHeight_at (f : ℕ → ℤ) {c r : ℕ} (hc : 0 < c) (hr : r < c) (q : ℤ) :
    periodicHeight f c ((r : ℤ) + q * c) = q * periodPrefix f c + periodPrefix f r := by
  have hcZ : (c : ℤ) ≠ 0 := by omega
  have hr0 : (0 : ℤ) ≤ r := by omega
  have hrZ : (r : ℤ) < c := by omega
  rw [periodicHeight, Int.add_mul_ediv_right _ _ hcZ, Int.add_mul_emod_self_right,
    Int.ediv_eq_zero_of_lt hr0 hrZ, zero_add, Int.emod_eq_of_lt hr0 hrZ, Int.toNat_natCast]

private theorem periodicHeight_period (f : ℕ → ℤ) {c : ℕ} (hc : 0 < c) (t : ℤ) :
    periodicHeight f c (t + c) = periodicHeight f c t + periodPrefix f c := by
  have hcZ : (c : ℤ) ≠ 0 := by omega
  rw [periodicHeight, show t + (c : ℤ) = t + 1 * c by rw [one_mul],
    Int.add_mul_ediv_right _ _ hcZ, Int.add_mul_emod_self_right, periodicHeight]
  ring

/-- The signed walk makes exactly the prescribed step at the residue of its starting site. -/
theorem periodicHeight_step (f : ℕ → ℤ) {c : ℕ} (hc : 0 < c) (t : ℤ) :
    periodicHeight f c (t + 1) - periodicHeight f c t = f (t % (c : ℤ)).toNat := by
  let r := (t % (c : ℤ)).toNat
  let q := t / (c : ℤ)
  have hc0 : (0 : ℤ) < c := by omega
  have hrZ : (r : ℤ) = t % (c : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hc0))
  have hr : r < c := by have := Int.emod_lt_of_pos t hc0; omega
  have hpos : t = (r : ℤ) + q * c := by
    rw [hrZ, mul_comm q]
    exact (Int.emod_add_mul_ediv t (c : ℤ)).symm
  have hleft := periodicHeight_at f hc hr q
  rw [← hpos] at hleft
  rw [hleft]
  by_cases hw : r + 1 < c
  · have he : t + 1 = ((r + 1 : ℕ) : ℤ) + q * c := by rw [hpos, Nat.cast_add, Nat.cast_one]; ring
    have hs : periodPrefix f (r + 1) = periodPrefix f r + f r := by
      unfold periodPrefix
      rw [Finset.sum_range_succ]
    rw [he, periodicHeight_at f hc hw q, hs]
    change q * periodPrefix f c + (periodPrefix f r + f r) -
      (q * periodPrefix f c + periodPrefix f r) = f r
    ring
  · have he : r + 1 = c := by omega
    have ht : t + 1 = ((0 : ℕ) : ℤ) + (q + 1) * c := by
      rw [hpos, ← he, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      ring
    rw [ht, periodicHeight_at f hc hc (q + 1)]
    have hs : periodPrefix f c = periodPrefix f r + f r := by
      rw [← he, periodPrefix, Finset.sum_range_succ]
      rfl
    rw [show periodPrefix f 0 = 0 by simp [periodPrefix]]
    linear_combination hs

/-- The step is the number of present labels at this phase minus one. -/
def unionStep {c : ℕ} (X Y : Fin c → Bool) (j : ℕ) : ℤ :=
  if h : j < c then (if X ⟨j, h⟩ then 1 else 0) + (if Y ⟨j, h⟩ then 1 else 0) - 1 else 0

private theorem unionStep_bounds {c : ℕ} (X Y : Fin c → Bool) {j : ℕ} (hj : j < c) :
    -1 ≤ unionStep X Y j ∧ unionStep X Y j ≤ 1 := by
  unfold unionStep
  rw [dite_eq_left hj]
  cases X ⟨j, hj⟩ <;> cases Y ⟨j, hj⟩ <;> decide

private theorem unionPrefix_positive {B : Diagram} (hB : IsConnectedSkew B) {c r : ℕ}
    (hc : c ≤ span B) (hr : 0 < r) (hrc : r ≤ c) (X Y : Fin c → Bool)
    (hX : ∀ j, wordX B j.val = 0 → X j = true)
    (hY : ∀ j, wordY B j.val = 1 → Y j = true) :
    0 < periodPrefix (unionStep X Y) r := by
  have hW := closedWord_wordX_wordY hB
  have hstep (j : ℕ) (hj : j < r) : wordY B j - wordX B j ≤ unionStep X Y j := by
    have hjc : j < c := by omega
    obtain ⟨hx0, hy0⟩ := hW.binary_le (show j ≤ span B by omega)
    have hx : 1 - wordX B j ≤ if X ⟨j, hjc⟩ then (1 : ℤ) else 0 := by
      rcases hx0 with hx | hx
      · have hx' : X ⟨j, hjc⟩ = true := hX _ hx
        simp [hx, hx']
      · rw [hx, sub_self]
        split <;> decide
    have hy : wordY B j ≤ if Y ⟨j, hjc⟩ then (1 : ℤ) else 0 := by
      rcases hy0 with hy | hy
      · rw [hy]
        split <;> decide
      · have hy' : Y ⟨j, hjc⟩ = true := hY _ hy
        simp [hy, hy']
    rw [unionStep, dite_eq_left hjc]
    omega
  have hsum : wordHeight (wordX B) (wordY B) (r - 1) ≤ periodPrefix (unionStep X Y) r := by
    unfold wordHeight periodPrefix
    rw [Nat.sub_add_cancel hr]
    exact Finset.sum_le_sum fun j hj => hstep j (Finset.mem_range.mp hj)
  exact (hW.height_pos _ (by omega)).trans_le hsum

/-- If the two phase masks contain both labels of the actual first prefix, their repeated union
has a positive drift, and its permanent rises have the stated count and include the origin. -/
theorem permanent_rises_of_covered_word {B : Diagram} (hB : IsConnectedSkew B) {c : ℕ}
    (hc : 0 < c) (hcB : c ≤ span B) (X Y : Fin c → Bool)
    (hX : ∀ j, wordX B j.val = 0 → X j = true)
    (hY : ∀ j, wordY B j.val = 1 → Y j = true) :
    let f := unionStep X Y
    let h := periodicHeight f c
    let R := periodPrefix f c
    DriftWalk h c R ∧ (∀ a, (permanentRisesIn h a c).card = R.toNat) ∧
      LastRise h (h 0) 0 := by
  let f := unionStep X Y
  let h := periodicHeight f c
  let R := periodPrefix f c
  have hcZ : (0 : ℤ) < c := by omega
  have hR : 0 < R := unionPrefix_positive hB hcB hc le_rfl X Y hX hY
  have hw : DriftWalk h c R := by
    refine ⟨hcZ, hR, ?_, periodicHeight_period f hc⟩
    intro t
    change -1 ≤ periodicHeight f c (t + 1) - periodicHeight f c t ∧ _
    rw [periodicHeight_step f hc t]
    have hr := Int.emod_lt_of_pos t hcZ
    exact unionStep_bounds X Y (by omega)
  refine ⟨hw, hw.card_permanentRisesIn, hw.lastRise_zero ?_⟩
  intro t ht htc
  have hr : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht.le
  have ht0 : 0 < t.toNat := by omega
  have ht' : t.toNat < c := by omega
  have hz : h 0 = 0 := by simp [h, periodicHeight, periodPrefix]
  have hval : h t = periodPrefix f t.toNat := by
    change periodicHeight f c t = _
    have he := periodicHeight_at f hc ht' 0
    simpa only [hr, zero_mul, add_zero, zero_add] using he
  rw [hz, hval]
  exact unionPrefix_positive hB hcB ht0 ht'.le X Y hX hY

/-- Between successive permanent rises the walk stays above the lower level and returns to the
new level at the next rise. Thus the intervening interval is weak. -/
theorem DriftWalk.rise_interval_weak {f : ℤ → ℤ} {c R : ℤ} (h : DriftWalk f c R) (y : ℤ) :
    h.riseAt y < h.riseAt (y + 1) ∧ f (h.riseAt (y + 1)) = y + 1 ∧
      ∀ t, h.riseAt y < t → t ≤ h.riseAt (y + 1) → y + 1 ≤ f t := by
  have ha := h.riseAt_spec y
  have hb := h.riseAt_spec (y + 1)
  refine ⟨?_, hb.1, fun t hlt _ => by have := ha.2.2 t hlt; omega⟩
  by_contra! he
  have hgt := hb.2.2 (h.riseAt y + 1) (by omega)
  rw [ha.2.1] at hgt
  omega

/-- A permanent rise of a two-label union occurs at a site bearing both labels. -/
theorem repeated_union_rise_has_two_labels {c : ℕ} (hc : 0 < c) (X Y : Fin c → Bool)
    {t y : ℤ} (ht : LastRise (periodicHeight (unionStep X Y) c) y t) :
    let i : Fin c := ⟨(t % (c : ℤ)).toNat, by
      have := Int.emod_lt_of_pos t (by omega : 0 < (c : ℤ))
      omega⟩
    X i = true ∧ Y i = true := by
  let r := (t % (c : ℤ)).toNat
  have hr : r < c := by have := Int.emod_lt_of_pos t (by omega : 0 < (c : ℤ)); omega
  have hs := periodicHeight_step (unionStep X Y) hc t
  rw [ht.1, ht.2.1, show y + 1 - y = 1 by omega] at hs
  change 1 = unionStep X Y r at hs
  rw [unionStep, dite_eq_left hr] at hs
  change X ⟨r, hr⟩ = true ∧ Y ⟨r, hr⟩ = true
  cases hx : X ⟨r, hr⟩ <;> cases hy : Y ⟨r, hr⟩ <;> simp_all

end SkewRestorationTensor
