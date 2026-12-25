/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.ClassSum
import SkewExistenceAyb.Reach.Conjugation

/-!
# `eq:negative-start-width` at zero pad

At reach `e = 0` the range of `eq:negative-conjugation` contains only positive `h`, where it is
`eq:short-conjugation`.  The confinement induction along the chain of periods kills every gauge
coefficient below `z`; the identity is then the invariance of the lists under translation by the
opening.

* `confinement`: the induction, on lists on the cycle of length `U`.
* `width_lt_of_moved`: for a matched item at opening `a` and reach `0`, if `z ∣ a` and
  translation by `a` moves a list of grade below `z`, then the width is below `U + z`.
-/

namespace SkewExistenceAyb.Forces

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
open PowerSeries (coeff)

open Classical in
/-- **The confinement induction.**  `1 = m_0 ∣ m_1 ∣ … ∣ m_r = z` are the periods, the lists of
grade below `m_k` have period `m_{k+1}`, and `m_{k+1}` is the least multiple of `m_k` with that
property, both outside the exceptional positions `E k u`, a set closed under the shifts by
`m_k` (the `r`-class modulo `m_k` when `m_k ∣ r + u`).  If
`∑_{s ≤ w} ν_s (P_{w-s}(h + x + s) - P_{w-s}(h)) = 0` for every `w < z` on the whole cycle,
`z ∣ x` and `ν_0 = 1`, then `ν_s = 0` for `0 < s < z` and translation by `x`
preserves every list of grade below `z`. -/
theorem confinement {K : Type*} [Field K] [CharZero K] {U x z r : ℕ} [NeZero U]
    (ν : ℕ → K) (ν0 : ν 0 = 1) (P : ℕ → ZMod U → K) (m : ℕ → ℕ) (m0 : m 0 = 1) (mr : m r = z)
    (chain : ∀ k < r, m k ∣ m (k + 1)) (zx : z ∣ x)
    (identity : ∀ w < z, ∀ h : ZMod U,
      ∑ s ∈ range (w + 1), ν s * (P (w - s) (h + x + s) - P (w - s) h) = 0)
    (E : ℕ → ℕ → Set (ZMod U))
    (invariant : ∀ k < r, ∀ u < m k, ∀ h : ZMod U, ∀ t : ℕ, m k ∣ t → (h + t ∈ E k u ↔ h ∈ E k u))
    (period : ∀ k < r, ∀ u < m k, ∀ h ∉ E k u, P u (h + m (k + 1)) = P u h)
    (growth : ∀ k < r, ∀ i : ℕ, m k ∣ i → (∀ u < m k, ∀ h ∉ E k u, P u (h + i) = P u h) →
      m (k + 1) ∣ i) :
    (∀ s, 0 < s → s < z → ν s = 0) ∧ ∀ w < z, ∀ h, P w (h + x) = P w h := by
  have down : ∀ k ≤ r, m k ∣ z := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => rw [mr]
    | of_succ k hk ih => exact (chain k hk).trans ih
  have confined : ∀ k ≤ r, ∀ s < z, ν s ≠ 0 → m k ∣ s := by
    intro k
    induction k with
    | zero =>
      intro _ s _ _
      rw [m0]
      exact one_dvd s
    | succ k ih =>
      intro hk i
      have kr : k < r := by omega
      induction i using Nat.strong_induction_on with
      | _ i below =>
        intro iz νi
        have mi := ih (by omega) i iz νi
        refine growth k kr i mi fun v hv h₀ h₀E => ?_
        have mz := down k (by omega)
        have fit : i + m k ≤ z := by
          have d : m k ∣ z - i := Nat.dvd_sub mz mi
          have := Nat.le_of_dvd (by omega) d
          omega
        set w := i + v with hw
        set H := AddSubgroup.zmultiples (m (k + 1) : ZMod U) with hH
        -- invariance on the classes avoiding the exception
        have out : ∀ y ∉ E k v, ∀ t : ℕ, m k ∣ t → y + t ∉ E k v := fun y hy t ht c =>
          hy ((invariant k kr v hv y t ht).1 c)
        have per : ∀ y ∉ E k v, ∀ g ∈ H, P v (y + g) = P v y ∧ y + g ∉ E k v := by
          intro y hy g hg
          obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
          clear hg
          have back : ∀ y : ZMod U, y + (m (k + 1) : ZMod U) ∈ E k v ↔ y ∈ E k v := fun y =>
            invariant k kr v hv y (m (k + 1)) (chain k kr)
          induction n using Int.induction_on with
          | zero => rw [zero_zsmul, add_zero]; exact ⟨rfl, hy⟩
          | succ n ih =>
            rw [add_zsmul, one_zsmul, ← add_assoc]
            exact ⟨(period k kr v hv _ ih.2).trans ih.1, fun c => ih.2 ((back _).1 c)⟩
          | pred n ih =>
            set q := y + (-(n : ℤ) - 1) • (m (k + 1) : ZMod U) with hq
            have step : q + (m (k + 1) : ZMod U)
                = y + (-(n : ℤ)) • (m (k + 1) : ZMod U) := by
              rw [hq, sub_zsmul, one_zsmul]
              abel
            have qE : q ∉ E k v := fun c => ih.2 (step ▸ (back q).2 c)
            exact ⟨by rw [← period k kr v hv q qE, step, ih.1], qE⟩
        have multiple : ∀ t : ℕ, m (k + 1) ∣ t → (t : ZMod U) ∈ H := by
          rintro t ⟨q, rfl⟩
          refine AddSubgroup.mem_zmultiples_iff.2 ⟨q, ?_⟩
          push_cast
          rw [zsmul_eq_mul]
          push_cast
          ring
        have xH : (x : ZMod U) ∈ H := multiple x ((down (k + 1) hk).trans zx)
        set S := (range (w + 1)).filter (fun s => s < i ∧ ν s ≠ 0) with hS
        have coset : ∀ g : H, h₀ + (g : ZMod U) ∉ E k v := fun g => (per h₀ h₀E g g.2).2
        have key := class_sum (K := K) H S (fun s => (x : ZMod U) + s)
          (fun s hs => by
            obtain ⟨_, si, νs⟩ := mem_filter.1 hs
            exact add_mem xH (multiple s (below s si (by omega) νs)))
          (fun s y => ν s * P (w - s) y)
          (fun _ => ν i * (P v (h₀ + i) - P v h₀))
          (fun _ _ _ => rfl)
          h₀ (fun g => by
            set y := h₀ + (g : ZMod U) with hy
            have e := identity w (by omega) y
            have only : ∀ s ∈ range (w + 1), s ∉ S → s ≠ i →
                ν s * (P (w - s) (y + x + s) - P (w - s) y) = 0 := by
              intro s hs ns ne
              have : ν s = 0 := by
                by_contra c
                rcases lt_or_gt_of_ne ne with l | l
                · exact ns (mem_filter.2 ⟨hs, l, c⟩)
                have sw : s ≤ w := Nat.lt_succ_iff.1 (mem_range.1 hs)
                have ms := ih (by omega) s (by omega) c
                have d : m k ∣ s - i := Nat.dvd_sub ms mi
                have := Nat.le_of_dvd (by omega) d
                omega
              rw [this, zero_mul]
            have iS : i ∉ S := fun c => lt_irrefl i (mem_filter.1 c).2.1
            have split : ∑ s ∈ range (w + 1), ν s * (P (w - s) (y + x + s) - P (w - s) y)
                = ∑ s ∈ S, ν s * (P (w - s) (y + x + s) - P (w - s) y)
                  + ν i * (P (w - i) (y + x + i) - P (w - i) y) := by
              rw [← (sum_insert (f := fun s =>
                ν s * (P (w - s) (y + x + s) - P (w - s) y)) iS).trans (add_comm _ _)]
              symm
              refine sum_subset (insert_subset (mem_range.2 (by omega)) (filter_subset _ _))
                fun s hs ns => ?_
              rw [mem_insert, not_or] at ns
              exact only s hs ns.2 ns.1
            rw [split, show w - i = v by omega] at e
            have shift : P v (y + x + i) = P v (h₀ + i) := by
              have yi : y + (i : ZMod U) ∉ E k v := out y (coset g) i mi
              have e1 : y + (x : ZMod U) + i = y + i + x := add_right_comm _ _ _
              have e2 : y + (i : ZMod U) = h₀ + i + g := by rw [hy, add_right_comm]
              rw [e1, (per _ yi _ xH).1, e2, (per _ (out h₀ h₀E i mi) _ g.2).1]
            have base : P v y = P v h₀ := (per h₀ h₀E g g.2).1
            rw [shift, base] at e
            refine Eq.trans ?_ e
            congr 1
            refine sum_congr rfl fun s _ => ?_
            rw [mul_sub, add_assoc (h₀ + (g : ZMod U))])
        exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left νi)
  have vanish : ∀ s, 0 < s → s < z → ν s = 0 := by
    intro s s0 sz
    by_contra c
    have := confined r le_rfl s sz c
    rw [mr] at this
    exact absurd (Nat.le_of_dvd s0 this) (not_le.2 sz)
  refine ⟨vanish, fun w wz h => ?_⟩
  have e := identity w wz h
  rw [sum_eq_single 0] at e
  · rwa [ν0, one_mul, Nat.sub_zero, Nat.cast_zero, add_zero, sub_eq_zero] at e
  · intro s hs s0
    have := mem_range.1 hs
    rw [vanish s (Nat.pos_of_ne_zero s0) (by omega), zero_mul]
  · exact fun c => absurd (mem_range.2 (Nat.succ_pos w)) c

/-- **`eq:negative-start-width` at zero pad.**  `M` is a matched item at opening `a` of width
`l` of a comparison of reach `0`; `P_u` are the lists, `P_u(t) = [X]_{t+u,t}` at the fitting
positions.  If `z ∣ a` is below the chain of periods and translation by `a` moves a list of grade
below `z`, then `l < U + z`. -/
theorem width_lt_of_moved {F G D D' : Diagram} {N a l U z r : ℕ} [NeZero U] {h : Coequal F G N}
    (M : Matched (D := D) (D' := D') h a l) (reach : h.ReachLE 0)
    (P : ℕ → ZMod U → HField)
    (lists : ∀ u < z, ∀ t, 0 < t → t + u < a + l → h.rx (t + u) t = P u t)
    (m : ℕ → ℕ) (m0 : m 0 = 1) (mr : m r = z)
    (chain : ∀ k < r, m k ∣ m (k + 1)) (za : z ∣ a)
    (E : ℕ → ℕ → Set (ZMod U))
    (invariant : ∀ k < r, ∀ u < m k, ∀ y : ZMod U, ∀ t : ℕ, m k ∣ t → (y + t ∈ E k u ↔ y ∈ E k u))
    (period : ∀ k < r, ∀ u < m k, ∀ y ∉ E k u, P u (y + m (k + 1)) = P u y)
    (growth : ∀ k < r, ∀ i : ℕ, m k ∣ i → (∀ u < m k, ∀ y ∉ E k u, P u (y + i) = P u y) →
      m (k + 1) ∣ i)
    (moved : ∃ w < z, ∃ y, P w (y + a) ≠ P w y) : l < U + z := by
  by_contra long
  rw [not_lt] at long
  have U0 : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have ν0 : coeff 0 (M.left.nu h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (constantCoeff_nu M.left h.left).1
  have identity : ∀ w < z, ∀ y : ZMod U, ∑ s ∈ range (w + 1),
      coeff s (M.left.nu h.left) * (P (w - s) (y + a + s) - P (w - s) y) = 0 := by
    intro w wz y
    -- the representative of `y` in `[1, U]`
    obtain ⟨t, t0, tU, rfl⟩ : ∃ t : ℕ, 0 < t ∧ t ≤ U ∧ (t : ZMod U) = y := by
      rcases Nat.eq_zero_or_pos y.val with e | e
      · refine ⟨U, U0, le_rfl, ?_⟩
        rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val y, e, Nat.cast_zero]
      · exact ⟨y.val, e, (ZMod.val_lt y).le, ZMod.natCast_zmod_val y⟩
    have conj := M.kernel_conjugation reach (j := t) (w := w) t0 (by omega)
    refine Eq.trans (sum_congr rfl fun s hs => ?_) conj
    have sw : s ≤ w := Nat.lt_succ_iff.1 (mem_range.1 hs)
    have e1 : h.rx (a + t + w) (a + t + 0 + s) = P (w - s) ((t : ZMod U) + a + s) := by
      have l1 := lists (w - s) (by omega) (a + t + s) (by omega) (by omega)
      rw [show a + t + s + (w - s) = a + t + w by omega] at l1
      rw [add_zero, l1]
      push_cast
      congr 1
      ring
    have e2 : h.rx (t + w - s) (t + 0) = P (w - s) (t : ZMod U) := by
      have l2 := lists (w - s) (by omega) t t0 (by omega)
      rwa [show t + (w - s) = t + w - s by omega] at l2
    rw [e1, e2]
  obtain ⟨_, preserved⟩ := confinement (U := U) (x := a) (z := z) (r := r)
    (fun s => coeff s (M.left.nu h.left)) ν0 P m m0 mr chain za identity E invariant period growth
  obtain ⟨w, wz, y, ne⟩ := moved
  exact ne (preserved w wz y)

/-- The hypotheses of `confinement` hold for a moving profile: period `2` at grade `0`, `U = 4`,
translation by `2`. -/
example : ∃ (P : ℕ → ZMod 4 → ℚ) (m : ℕ → ℕ), m 0 = 1 ∧ m 1 = 2 ∧
    (∀ w < 2, ∀ h : ZMod 4, ∑ s ∈ range (w + 1), (if s = 0 then (1 : ℚ) else 0)
      * (P (w - s) (h + (2 : ℕ) + s) - P (w - s) h) = 0) ∧
    (∀ u < m 0, ∀ h, P u (h + m 1) = P u h) ∧
    (∀ i : ℕ, m 0 ∣ i → (∀ u < m 0, ∀ h, P u (h + i) = P u h) → m 1 ∣ i) := by
  set P : ℕ → ZMod 4 → ℚ := fun u h => if u = 0 ∧ (h = 0 ∨ h = 2) then 1 else 0 with hP
  have two : ∀ u h, P u (h + 2) = P u h := by
    intro u h
    have : (h + 2 = 0 ∨ h + 2 = 2) = (h = 0 ∨ h = 2) := by
      revert h
      decide
    simp only [hP, this]
  refine ⟨P, fun k => if k = 0 then 1 else 2, rfl, rfl, fun w _ h => ?_,
    fun u _ h => by simpa using two u h, fun i _ inv => ?_⟩
  · refine sum_eq_zero fun s _ => ?_
    split_ifs with s0
    · rw [s0, Nat.cast_zero, add_zero, Nat.cast_ofNat, two, sub_self, mul_zero]
    · rw [zero_mul]
  · have v := inv 0 (by decide) 0
    rw [zero_add] at v
    have : (i : ZMod 4) = 0 ∨ (i : ZMod 4) = 2 := by
      by_contra c
      rw [hP] at v
      simp [c] at v
    change 2 ∣ i
    have d4 : ∀ j : ℕ, (j : ZMod 4) = i → j % 4 = i % 4 := fun j e => by
      have := congrArg ZMod.val e
      rwa [ZMod.val_natCast, ZMod.val_natCast] at this
    rcases this with e | e
    · have := d4 0 (by simpa using e.symm)
      omega
    · have := d4 2 (by simpa using e.symm)
      omega

end SkewExistenceAyb.Forces
