/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Confinement
import SkewExistenceAyb.Forces.Widths
import SkewExistenceAyb.Boundary.ReachMatch

/-!
# The chain of periods and the widths at zero pad

The chain is the growth rule taken as a definition: `m_0 = 1` and `m_{k+1}` is the least positive
multiple of `m_k` whose shift preserves the lists of grade below `m_k` outside the exceptional
positions.  Its divisibility, period and growth properties are then theorems.  At reach `0` every
positive item of the left word is matched, so the width bound holds for the items of a gap word.

* `step`, `step_dvd`, `step_pos`, `step_preserves`, `step_dvd_of_preserves`: the growth rule.
* `chain`: its iterates from `1`.
* `lists`: lists on the cycle from the period `U` of the diagonals.
* `width_lt_of_chain`: the width bound at an item whose opening is divisible by `m_r` and not by
  `m_{r+1}`.
* `item_width_lt`: the same for a positive item of the left word.
* `gapMask_stopFrom_lt_of_chain`: the touched whole of a gap mask.
-/

namespace SkewExistenceAyb.Forces

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.LastColumn
  SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {U : ℕ} [NeZero U]

section Growth

variable {K : Type*} (P : ℕ → ZMod U → K) (E : ℕ → ℕ → Set (ZMod U))

/-- The shift by `i` preserves the lists of grade below `d` outside the exceptional
positions. -/
def Preserves (d i : ℕ) : Prop := ∀ u < d, ∀ y ∉ E d u, P u (y + i) = P u y

private theorem exists_step {d : ℕ} (d0 : 0 < d) :
    ∃ i, 0 < i ∧ d ∣ i ∧ Preserves P E d i := by
  have U0 : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  refine ⟨d * U, Nat.mul_pos d0 U0, dvd_mul_right _ _, fun u _ y _ => ?_⟩
  rw [Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]

open Classical in
/-- **The growth rule**: the least positive multiple of `d` preserving the lists below `d`. -/
noncomputable def step (d : ℕ) : ℕ :=
  if d0 : 0 < d then Nat.find (exists_step P E d0) else 0

open Classical in
private theorem step_spec {d : ℕ} (d0 : 0 < d) :
    0 < step P E d ∧ d ∣ step P E d ∧ Preserves P E d (step P E d) := by
  rw [step, dite_eq_left d0]
  exact Nat.find_spec (exists_step P E d0)

theorem step_pos {d : ℕ} (d0 : 0 < d) : 0 < step P E d := (step_spec P E d0).1

theorem step_dvd {d : ℕ} (d0 : 0 < d) : d ∣ step P E d := (step_spec P E d0).2.1

theorem step_preserves {d : ℕ} (d0 : 0 < d) : Preserves P E d (step P E d) :=
  (step_spec P E d0).2.2

open Classical in
/-- **The growth property**: a multiple of `d` whose shift preserves the lists below `d` is a
multiple of the next period. -/
theorem step_dvd_of_preserves {d : ℕ} (d0 : 0 < d)
    (invariant : ∀ u, ∀ y : ZMod U, ∀ t : ℕ, d ∣ t → (y + t ∈ E d u ↔ y ∈ E d u))
    {i : ℕ} (di : d ∣ i) (hi : Preserves P E d i) : step P E d ∣ i := by
  obtain ⟨s0, ds, hs⟩ := step_spec P E d0
  set s := step P E d with hsd
  -- shifts by multiples of the period preserve
  have many : ∀ q : ℕ, ∀ u < d, ∀ y ∉ E d u, P u (y + (q * s : ℕ)) = P u y := by
    intro q
    induction q with
    | zero => intro u _ y _; rw [zero_mul, Nat.cast_zero, add_zero]
    | succ q ih =>
      intro u hu y hy
      have out : y + (q * s : ℕ) ∉ E d u := fun c =>
        hy ((invariant u y _ (dvd_mul_of_dvd_right ds q)).1 c)
      rw [show (q + 1) * s = q * s + s by ring, Nat.cast_add, ← add_assoc,
        hs u hu _ out, ih u hu y hy]
  refine Nat.dvd_of_mod_eq_zero ?_
  by_contra ne
  have dm : d ∣ i % s := (Nat.dvd_mod_iff ds).2 di
  have pres : Preserves P E d (i % s) := by
    intro u hu y hy
    have out : y + (i % s : ℕ) ∉ E d u := fun c => hy ((invariant u y _ dm).1 c)
    have split : y + (i : ZMod U) = y + (i % s : ℕ) + (i / s * s : ℕ) := by
      rw [add_assoc, ← Nat.cast_add, add_comm (i % s), Nat.div_add_mod']
    rw [← many (i / s) u hu _ out, ← split]
    exact hi u hu y hy
  have least : s ≤ i % s := by
    have e : s = Nat.find (exists_step P E d0) := by rw [hsd, step, dite_eq_left d0]
    exact e.le.trans (Nat.find_min' _ ⟨Nat.pos_of_ne_zero ne, dm, pres⟩)
  exact absurd (Nat.mod_lt i s0) (not_lt.2 least)

/-- **The chain of periods** `1 = m_0 ∣ m_1 ∣ …`. -/
noncomputable def chain : ℕ → ℕ
  | 0 => 1
  | k + 1 => step P E (chain k)

theorem chain_pos (k : ℕ) : 0 < chain P E k := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih => exact step_pos P E ih

theorem chain_dvd (k : ℕ) : chain P E k ∣ chain P E (k + 1) := step_dvd P E (chain_pos P E k)

end Growth

/-- **The lists on the cycle**: `P_u(y) = [X]_{t+u,t}` at the representative `t ∈ [1, U]` of
`y`. -/
noncomputable def lists {F G : Diagram} {N : ℕ} (h : Coequal F G N) (U : ℕ) [NeZero U]
    (u : ℕ) (y : ZMod U) : HField :=
  h.rx ((y - 1).val + 1 + u) ((y - 1).val + 1)

/-- With period `U` of the diagonals of grade below `z` through position `B`, the lists give the
entries at every fitting position. -/
theorem lists_eq {F G : Diagram} {N : ℕ} (h : Coequal F G N) {z B : ℕ}
    (periodic : ∀ u < z, ∀ t, 0 < t → t + U + u < B → h.rx (t + U + u) (t + U) = h.rx (t + u) t)
    (u : ℕ) (hu : u < z) (t : ℕ) (t0 : 0 < t) (tB : t + u < B) :
    h.rx (t + u) t = lists h U u t := by
  have U0 : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have rep : (((t : ZMod U) - 1).val) = (t - 1) % U := by
    rw [← ZMod.val_natCast, Nat.cast_sub (show 1 ≤ t by omega), Nat.cast_one]
  have down : ∀ q r : ℕ, 0 < r → r + q * U + u < B →
      h.rx (r + q * U + u) (r + q * U) = h.rx (r + u) r := by
    intro q
    induction q with
    | zero => intro r _ _; rw [zero_mul, add_zero]
    | succ q ih =>
      intro r r0 rB
      have e : r + (q + 1) * U = r + q * U + U := by ring
      rw [e] at rB ⊢
      rw [periodic u hu (r + q * U) (by omega) rB, ih r r0 (by omega)]
  have dm := Nat.div_add_mod' (t - 1) U
  have split : t = (t - 1) % U + 1 + (t - 1) / U * U := by omega
  unfold lists
  rw [rep, ← down ((t - 1) / U) ((t - 1) % U + 1) (by omega) (by omega), ← split]

/-- **The width bound along the chain.**  `M` is a matched item of a reach-`0` comparison at
opening `a`; `m_r` divides `a` and `m_{r+1}` does not; the diagonals of grade below `m_r` have
period `U`.  Then `l < U + m_r`. -/
theorem width_lt_of_chain {F G D D' : Diagram} {N a l r : ℕ} {h : Coequal F G N}
    (M : Matched (D := D) (D' := D') h a l) (reach : h.ReachLE 0)
    (E : ℕ → ℕ → Set (ZMod U))
    (invariant : ∀ d u, ∀ y : ZMod U, ∀ t : ℕ, d ∣ t → (y + t ∈ E d u ↔ y ∈ E d u))
    (periodic : ∀ u < chain (lists h U) E r, ∀ t, 0 < t → t + U + u < a + l →
      h.rx (t + U + u) (t + U) = h.rx (t + u) t)
    (divides : chain (lists h U) E r ∣ a) (last : ¬chain (lists h U) E (r + 1) ∣ a) :
    l < U + chain (lists h U) E r := by
  set P := lists h U with hP
  set z := chain P E r with hz
  refine width_lt_of_moved M reach P (fun u hu t t0 tl => ?_) (chain P E) rfl hz.symm
    (fun k _ => chain_dvd P E k) divides (fun k u => E (chain P E k) u)
    (fun k _ u _ y t d => invariant _ u y t d)
    (fun k _ u hu y hy => step_preserves P E (chain_pos P E k) u hu y hy)
    (fun k _ i di hi => step_dvd_of_preserves P E (chain_pos P E k) (invariant _) di hi) ?_
  · exact lists_eq h periodic u hu t t0 tl
  · by_contra still
    refine last (step_dvd_of_preserves P E (chain_pos P E r) (invariant _) divides ?_)
    intro u hu y _
    by_contra ne
    exact still ⟨u, hu, y, ne⟩

/-- **The items of the left word** at reach `0` are matched, so the bound applies to them. -/
theorem item_width_lt {F G : Diagram} {N a c r : ℕ} (h : Coequal F G N) (reach : h.ReachLE 0)
    (item : IsPositiveItem (wordX F) (wordY F) a c) (cN : c < N)
    (E : ℕ → ℕ → Set (ZMod U))
    (invariant : ∀ d u, ∀ y : ZMod U, ∀ t : ℕ, d ∣ t → (y + t ∈ E d u ↔ y ∈ E d u))
    (periodic : ∀ u < chain (lists h U) E r, ∀ t, 0 < t → t + U + u < c →
      h.rx (t + U + u) (t + U) = h.rx (t + u) t)
    (divides : chain (lists h U) E r ∣ a) (last : ¬chain (lists h U) E (r + 1) ∣ a) :
    c < a + U + chain (lists h U) E r := by
  have lt := item.lt
  obtain ⟨D, hD⟩ := exists_itemOf h.left item (h.span_left.symm ▸ cN)
  have e : a + (c - a) = c := by omega
  obtain ⟨D', M, _⟩ := h.reach_match_item reach hD (by rwa [e]) (by omega)
  have := width_lt_of_chain M reach E invariant (by rwa [e]) divides last
  omega

/-- **The touched whole of a gap mask** of the left word ends before `b`, when every positive
item opening in `[s, s + w]` has a last period `m_r` dividing its opening with
`a + U + m_r ≤ s + b`. -/
theorem gapMask_stopFrom_lt_of_chain {F G : Diagram} {N s n b : ℕ} (h : Coequal F G N)
    (reach : h.ReachLE 0) (s0 : 0 < s) (cut₀ : IsCut F (s - 1)) (cut₁ : IsCut F (s + n))
    (w : Fin (n + 1)) (wb : w.val < b) (bN : s + b ≤ N)
    (E : ℕ → ℕ → Set (ZMod U))
    (invariant : ∀ d u, ∀ y : ZMod U, ∀ t : ℕ, d ∣ t → (y + t ∈ E d u ↔ y ∈ E d u))
    (periodic : ∀ a c, s ≤ a → a ≤ s + w.val → IsPositiveItem (wordX F) (wordY F) a c →
      c < N ∧ ∃ r, chain (lists h U) E r ∣ a ∧ ¬chain (lists h U) E (r + 1) ∣ a ∧
        a + U + chain (lists h U) E r ≤ s + b ∧
        ∀ u < chain (lists h U) E r, ∀ t, 0 < t → t + U + u < c →
          h.rx (t + U + u) (t + U) = h.rx (t + u) t) :
    ((gapMask h.left s0 cut₀ cut₁).stopFrom w).val < b := by
  refine gapMask_stopFrom_lt_of_widths h.left s0 cut₀ cut₁ w wb (by rw [h.span_left]; exact bN)
    fun a c sa aw item => ?_
  obtain ⟨cN, r, divides, last, fit, per⟩ := periodic a c sa aw item
  have := item_width_lt h reach item cN E invariant per divides last
  omega

end SkewExistenceAyb.Forces
