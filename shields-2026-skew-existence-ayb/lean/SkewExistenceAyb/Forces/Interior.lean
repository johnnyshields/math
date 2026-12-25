/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.Conj
import SkewExistenceAyb.Forces.Opened
import SkewExistenceAyb.Forces.Chain

/-!
# The proper interior of a long first item

`eq:negative-start-width` on a nested item: `eq:negative-conjugation` on the enclosing intervals
(`DescLoad.Nest.conj`) replaces the conjugation of a matched item, and the chain of periods bounds
the width in the lists of the outer words.

* `width_lt_of_nest`: the width bound for a nested item at reach `0`.
* `InteriorPeriods`: the chain data for the items of the proper interior.
* `alignedBefore_of_periods`: the alignment of a gap with no cut before `w`, from these.
* `opened_of_periods`: `Opened` from these at the last opening.
-/

namespace SkewExistenceAyb.Forces

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.DescLoad
open PowerSeries (coeff)

variable {F G : Diagram} {N a l : ℕ}

/-- The gauge of a nested item has constant term `1`, and the item ends at a proper position. -/
theorem nest_facts {h : Coequal F G N} {g : PowerSeries HField} (n : Nest h a l g) :
    coeff 0 g = 1 ∧ a + l < N := by
  induction n with
  | @item F G D D' N a l h M =>
    refine ⟨?_, h.span_left ▸ M.left.lt_span⟩
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (constantCoeff_nu M.left h.left).1
  | @step F G D D' N a l a₂ l₂ h g M _ sub ih =>
    have p : a + l < N := h.span_left ▸ M.left.lt_span
    refine ⟨?_, by omega⟩
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, (constantCoeff_nu M.left h.left).1,
      one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact ih.1

/-- **`eq:negative-start-width` at zero pad on a nested item**: `m_r` divides the opening and
`m_{r+1}` does not; then the width is below `U + m_r`. -/
theorem width_lt_of_nest {U r : ℕ} [NeZero U] {h : Coequal F G N} {g : PowerSeries HField}
    (n : Nest h a l g) (reach : h.ReachLE 0) (E : ℕ → ℕ → Set (ZMod U))
    (invariant : ∀ d u, ∀ y : ZMod U, ∀ t : ℕ, d ∣ t → (y + t ∈ E d u ↔ y ∈ E d u))
    (periodic : ∀ u < chain (lists h U) E r, ∀ t, 0 < t → t + U + u < a + l →
      h.rx (t + U + u) (t + U) = h.rx (t + u) t)
    (divides : chain (lists h U) E r ∣ a) (last : ¬chain (lists h U) E (r + 1) ∣ a) :
    l < U + chain (lists h U) E r := by
  set P := lists h U with hP
  set z := chain P E r with hz
  by_contra long
  rw [not_lt] at long
  have U0 : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  obtain ⟨g0, inside⟩ := nest_facts n
  have conj := n.conj reach
  have vals : ∀ u < z, ∀ t, 0 < t → t + u < a + l → h.rx (t + u) t = P u t :=
    fun u hu t t0 tl => lists_eq h periodic u hu t t0 tl
  have identity : ∀ w < z, ∀ y : ZMod U, ∑ s ∈ range (w + 1),
      coeff s g * (P (w - s) (y + a + s) - P (w - s) y) = 0 := by
    intro w wz y
    obtain ⟨t, t0, tU, rfl⟩ : ∃ t : ℕ, 0 < t ∧ t ≤ U ∧ (t : ZMod U) = y := by
      rcases Nat.eq_zero_or_pos y.val with e | e
      · refine ⟨U, U0, le_rfl, ?_⟩
        rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val y, e, Nat.cast_zero]
      · exact ⟨y.val, e, (ZMod.val_lt y).le, ZMod.natCast_zmod_val y⟩
    have c := conj (t + w) t (by omega) t0
    -- the terms past `w` vanish on the left, the rows before `t` on the right
    rw [← sum_subset (range_mono (show w + 1 ≤ N + 1 by omega)) fun u _ hu => by
      rw [mem_range] at hu
      rw [Coequal.rx_of_reach reach (by omega), mul_zero]] at c
    have low : ∑ p ∈ range t, coeff (t + w - p) g * h.rx p t = 0 :=
      sum_eq_zero fun p hp => by
        rw [Coequal.rx_of_reach reach (by have := mem_range.1 hp; omega), mul_zero]
    rw [show t + w + 1 = t + (w + 1) by omega,
      sum_range_add (fun p => coeff (t + w - p) g * h.rx p t) t (w + 1), low, zero_add] at c
    have flip : ∑ x ∈ range (w + 1), coeff (t + w - (t + x)) g * h.rx (t + x) t
        = ∑ s ∈ range (w + 1), coeff s g * h.rx (t + w - s) t := by
      rw [← sum_range_reflect (fun s => coeff s g * h.rx (t + w - s) t)]
      refine sum_congr rfl fun x hx => ?_
      have := mem_range.1 hx
      rw [show t + w - (t + x) = w + 1 - 1 - x by omega,
        show t + w - (w + 1 - 1 - x) = t + x by omega]
    rw [flip, ← sub_eq_zero, ← sum_sub_distrib] at c
    refine Eq.trans (sum_congr rfl fun s hs => ?_) c
    have sw : s ≤ w := Nat.lt_succ_iff.1 (mem_range.1 hs)
    have e1 : h.rx (a + (t + w)) (a + t + s) = P (w - s) ((t : ZMod U) + a + s) := by
      have l1 := vals (w - s) (by omega) (a + t + s) (by omega) (by omega)
      rw [show a + t + s + (w - s) = a + (t + w) by omega] at l1
      rw [l1]
      push_cast
      congr 1
      ring
    have e2 : h.rx (t + w - s) t = P (w - s) (t : ZMod U) := by
      have l2 := vals (w - s) (by omega) t t0 (by omega)
      rwa [show t + (w - s) = t + w - s by omega] at l2
    rw [e1, e2, mul_sub]
  obtain ⟨_, preserved⟩ := confinement (U := U) (x := a) (z := z) (r := r)
    (fun s => coeff s g) g0 P (chain P E) rfl hz.symm (fun k _ => chain_dvd P E k) divides
    identity (fun k u => E (chain P E k) u) (fun k _ u _ y t d => invariant _ u y t d)
    (fun k _ u hu y hy => step_preserves P E (chain_pos P E k) u hu y hy)
    (fun k _ i di hi => step_dvd_of_preserves P E (chain_pos P E k) (invariant _) di hi)
  refine last (step_dvd_of_preserves P E (chain_pos P E r) (invariant _) divides ?_)
  intro u hu y _
  exact preserved u hu y

/-- **The openings of the proper interior** of the item of `F` opening at `s`, at the row `w` and
the bound `b`: each positive item of the intrinsic word opening by `w` has a last period `m_r`
dividing its global opening `s + a`, with `a + U + m_r ≤ b`, and the diagonals of grade below
`m_r` have period `U` through its end. -/
def InteriorPeriods {U : ℕ} [NeZero U] (h : Coequal F G N) (E : ℕ → ℕ → Set (ZMod U))
    (s w b : ℕ) : Prop :=
  ∀ (K : ℕ) (D : Diagram), ItemOf F s K D → ∀ a c, a ≤ w →
    IsPositiveItem (wordX D) (wordY D) a c →
    ∃ r, chain (lists h U) E r ∣ s + a ∧ ¬chain (lists h U) E (r + 1) ∣ s + a ∧
      a + U + chain (lists h U) E r ≤ b ∧
      ∀ u < chain (lists h U) E r, ∀ t, 0 < t → t + U + u < s + c →
        h.rx (t + U + u) (t + U) = h.rx (t + u) t

/-- **The alignment of a gap** before which no cut lies: a cut of the gap ends the whole touching
`w` before `b`, or the proper interior of its first item returns to the base height before `b`. -/
theorem alignedBefore_of_periods {U s n w b : ℕ} [NeZero U] (h : Coequal F G N)
    (reach : h.ReachLE 0) (E : ℕ → ℕ → Set (ZMod U))
    (invariant : ∀ d u, ∀ y : ZMod U, ∀ t : ℕ, d ∣ t → (y + t ∈ E d u ↔ y ∈ E d u))
    (s0 : 0 < s) (cut₀ : IsCut F (s - 1)) (cut₁ : IsCut F (s + n)) (wb : w < b)
    (nocut : ∀ i < w, ¬IsCut F (s + i)) (periods : InteriorPeriods h E s w b) :
    AlignedBefore F s n b w := by
  classical
  by_cases short : ∃ k, w ≤ k ∧ k < b ∧ k ≤ n ∧ IsCut F (s + k)
  · exact Or.inl short
  have cw := closedWord_wordX_wordY h.left
  have sF : s < span F := by have := cut₁.1; omega
  rcases exists_item_of_cut cw s0 sF cut₀.2 with q | ⟨e, eF, q⟩
  · have cs : IsCut F (s + 0) := by rw [Nat.add_zero]; exact ⟨sF, q.2.2⟩
    rcases Nat.eq_zero_or_pos w with w0 | w0
    · exact absurd ⟨0, by omega, by omega, Nat.zero_le _, cs⟩ short
    · exact absurd cs (nocut 0 w0)
  have lt := q.lt
  have ecut : IsCut F (s + (e - s)) := by
    rw [show s + (e - s) = e by omega]
    exact ⟨eF, q.ret⟩
  have en : e - s ≤ n := by
    by_contra c
    have := q.above (s + n) (by omega) (by omega)
    have r : wordHeight (wordX F) (wordY F) (s + n) = 1 := cut₁.2
    omega
  have wK : w ≤ e - s := by
    by_contra c
    exact nocut _ (by omega) ecut
  have bK : b ≤ e - s := by
    by_contra c
    exact short ⟨e - s, wK, by omega, en, ecut⟩
  obtain ⟨D, hD⟩ := exists_itemOf h.left q eF
  have back : s + (e - s) = e := by omega
  obtain ⟨D', M, -⟩ := h.reach_match_item reach hD (by rwa [back]) (by omega)
  have sD : span D = e - s := hD.span_eq
  by_cases atw : IsCut D w
  · exact alignedBefore_of_interior hD nocut le_rfl wb (by omega) atw
  -- the last cut of the intrinsic word before `w` opens an item through `w`
  have cwD := closedWord_wordX_wordY hD.connected
  have cut0 : IsCut D 0 := by
    refine ⟨by omega, ?_⟩
    exact cwD.height_first
  set c := Nat.findGreatest (IsCut D) w with hc
  have cc : IsCut D c := Nat.findGreatest_spec (P := IsCut D) (m := 0) (Nat.zero_le _) cut0
  have cw' : c < w := lt_of_le_of_ne (Nat.findGreatest_le _) fun eq => atw (eq ▸ cc)
  have great : ∀ k, c < k → k ≤ w → ¬IsCut D k := fun k h1 h2 q =>
    absurd (Nat.le_findGreatest (P := IsCut D) h2 q) (not_le.2 h1)
  have cD : c + 1 < span D := by omega
  rcases exists_item_of_cut cwD (a := c + 1) (by omega) cD
    (by rw [Nat.add_sub_cancel]; exact cc.2) with q₂ | ⟨e₂, e₂D, q₂⟩
  · exact absurd ⟨cD, q₂.2.2⟩ (great (c + 1) (by omega) (by omega))
  have lt₂ := q₂.lt
  have cute : IsCut D e₂ := ⟨e₂D, q₂.ret⟩
  have we : w < e₂ := by
    by_contra q
    exact great e₂ (by omega) (by omega) cute
  obtain ⟨D₂, hD₂⟩ := exists_itemOf hD.connected q₂ e₂D
  have rD := M.reach_interior reach
  have back₂ : c + 1 + (e₂ - (c + 1)) = e₂ := by omega
  obtain ⟨D₂', M₂, -⟩ := M.coequal.reach_match_item rD hD₂ (by rwa [back₂]) (by omega)
  obtain ⟨r, divides, last, small, periodic⟩ := periods _ D hD (c + 1) e₂ (by omega) q₂
  have nest := Nest.step M (Nest.item M₂) (show c + 1 + (e₂ - (c + 1)) ≤ e - s by omega)
  have width := width_lt_of_nest nest reach E invariant (r := r)
    (fun u hu t t0 tl => periodic u hu t t0 (by omega)) divides last
  exact alignedBefore_of_interior hD nocut (k := e₂) (by omega) (by omega) (by omega) cute

/-- **`Opened` from the chain data.**  `g` is the position after the last cut of the gap before
`w`; it is at most `δ`, and the whole ends before `2z` when `g > 0`. -/
theorem opened_of_periods {U s n z δ w g : ℕ} [NeZero U] (h : Coequal F G N)
    (reach : h.ReachLE 0) (E : ℕ → ℕ → Set (ZMod U))
    (invariant : ∀ d u, ∀ y : ZMod U, ∀ t : ℕ, d ∣ t → (y + t ∈ E d u ↔ y ∈ E d u))
    (s0 : 0 < s) (cut₀ : IsCut F (s - 1)) (cut₁ : IsCut F (s + n)) (gn : g ≤ n)
    (gδ : g ≤ δ) (gw : g ≤ w) (wz : w < z + δ)
    (opening : g = 0 ∨ IsCut F (s + g - 1)) (nocut : ∀ i, g ≤ i → i < w → ¬IsCut F (s + i))
    (periods : InteriorPeriods h E (s + g) (w - g) (z + δ - g))
    (short : g = 0 ∨ ∃ k, w ≤ k ∧ k < 2 * z ∧ k ≤ n ∧ IsCut F (s + k)) :
    Opened F s n z δ w := by
  have cut₀' : IsCut F (s + g - 1) := by
    rcases opening with rfl | q
    · simpa using cut₀
    · exact q
  have cut₁' : IsCut F (s + g + (n - g)) := by rwa [show s + g + (n - g) = s + n by omega]
  refine ⟨g, gδ, gw, opening, ?_, short⟩
  refine alignedBefore_of_periods h reach E invariant (by omega) cut₀' cut₁' (by omega)
    (fun i hi c => ?_) periods
  rw [Nat.add_assoc] at c
  exact nocut (g + i) (by omega) (by omega) c

end SkewExistenceAyb.Forces
