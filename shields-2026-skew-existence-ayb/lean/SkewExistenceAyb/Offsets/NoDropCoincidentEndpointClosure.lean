/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropCoincidentLowEndpointPayment

/-! Reflection closes the positive coincident endpoint cosets. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Top
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.OneShort
  SkewGluing SkewRestorationClock.Words Finset

/-- Reflection of a non-subgroup high endpoint lands at the low endpoint;
the shift by `a` does not change its joint-subgroup remainder. -/
theorem reflected_high_endpoint_remainder {H L b : ℕ} [NeZero b]
    (Lb : L ∣ b) (a r : ZMod b) (ha : a ∈ Slab.H b L)
    (outside : r ∉ Slab.H b L) (high : L ≤ r.val % L + H) :
    (-a - r) ∉ Slab.H b L ∧ (-a - r).val % L ≤ H := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have L0 : 0 < L := Nat.pos_of_dvd_of_pos Lb b0
  have sOutside : -r ∉ Slab.H b L := by
    intro hr
    apply outside
    simpa only [neg_neg] using (Slab.H b L).neg_mem hr
  have tOutside : -a - r ∉ Slab.H b L := by
    intro ht
    apply sOutside
    have sum := (Slab.H b L).add_mem ha ht
    convert sum using 1
    abel
  have same : (-a - r) - (-r) ∈ Slab.H b L := by
    convert (Slab.H b L).neg_mem ha using 1
    abel
  have remeq := coincident_coset_remainder Lb same
  have rklt := Nat.mod_lt r.val L0
  have sklt := Nat.mod_lt (-r).val L0
  have rk0 : 0 < r.val % L := by
    by_contra z
    have div : L ∣ r.val := Nat.dvd_of_mod_eq_zero (by omega)
    apply outside
    simpa only [ZMod.natCast_zmod_val] using (Slab.mem_H_nat (b := b) Lb r.val).2 div
  have sk0 : 0 < (-r).val % L := by
    by_contra z
    have div : L ∣ (-r).val := Nat.dvd_of_mod_eq_zero (by omega)
    apply sOutside
    simpa only [ZMod.natCast_zmod_val] using (Slab.mem_H_nat (b := b) Lb (-r).val).2 div
  have sumB : b ∣ r.val + (-r).val := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    simp only [Nat.cast_add, ZMod.natCast_zmod_val, add_neg_cancel]
  have sumL : L ∣ r.val + (-r).val := Lb.trans sumB
  have rem0 : (r.val % L + (-r).val % L) % L = 0 := by
    rw [← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd sumL
  have ge : L ≤ r.val % L + (-r).val % L := by
    by_contra ng
    have e := Nat.mod_eq_of_lt (show r.val % L + (-r).val % L < L by omega)
    omega
  rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt (by omega)] at rem0
  refine ⟨tOutside, ?_⟩
  rw [remeq]
  omega

/-- Reflection transfers the paid low-coset comparison to the original high
endpoint, using only the completed grade-H profile, not a gridded read. -/
theorem high_endpoint_phase_comparison {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (Lb : L ∣ b) (dL : d ∣ L)
    (a r : ZMod b) (a0 : a ≠ 0) (ha : a ∈ Slab.H b L)
    (delay : H ≤ delayAt Fu a) (changed : anchoredCoincidentArrival h b c a a ≠ 0)
    (outside : r ∉ Slab.H b L) (high : L ≤ r.val % L + H) (Hc : H ≤ c) :
    Fu H (a + r) = Fu H r := by
  obtain ⟨out, low⟩ := reflected_high_endpoint_remainder Lb a r ha outside high
  have eq := low_endpoint_phase_comparison S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth Lb dL a (-a - r) a0 ha delay changed out low Hc
  have Hb : H < b := by
    have step := S.step
    have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
    omega
  have refl (x : ZMod b) : Fu H (-x) = -Fu H x := by
    simpa only [sub_self, zero_sub] using S.reflect H Hb x
  have e1 : a + (-a - r) = -r := by abel
  have e2 : -a - r = -(a + r) := by abel
  rw [e1, e2, refl, refl] at eq
  exact neg_injective eq.symm

/-- Under the actual two-board hypotheses, a changed coincident arrival cannot
have delay exactly H in the positive `H≤c` branch. -/
theorem coincident_delay_ne_height_of_width {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (a : ZMod b)
    (changed : anchoredCoincidentArrival h b c a a ≠ 0) (Hc : H ≤ c) :
    delayAt Fu a ≠ H := by
  intro delay
  obtain ⟨L, Lb, dL, _, _, _, ha, _, r, outside, _, bad, high⟩ :=
    coincident_delay_gap_high_endpoint_coset S H0 headF headRF headB headRB bQ dvd room
      shortF shortRB growth a delay changed Hc
  have a0 : a ≠ 0 := by
    intro az
    have full : b ≤ delayAt Fu (0 : ZMod b) := (le_delayAt le_rfl).2 (by
      intro u ub z
      simp)
    rw [← az, delay] at full
    have step := S.step
    have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
    omega
  have eq := high_endpoint_phase_comparison S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth Lb dL a r a0 ha (by rw [delay]) changed outside high Hc
  exact bad (by simpa only [add_comm] using eq)

/-- The selected reduced witness carries the exclusion on its own measured
profile; the two actual short-item hypotheses remain explicit. -/
theorem selected_reduced_coincident_delay_ne_height {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n < m) (Hc : m - n ≤ c)
    (lose : TwoReadingsLose F B) (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField)
      (b : ℕ) (Fu : ℕ → ZMod b → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧ b ∣ Q ∧
      (b < Q → ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b ∧
        (ShortItems F (b + c) → ShortItems (rotate B) (b + c) →
          ∀ a : ZMod b, anchoredCoincidentArrival h b c a a ≠ 0 →
            delayAt Fu a ≠ m - n)) := by
  obtain ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, projected, selected⟩ :=
    selected_reduced_four_natural_heads FM OB pair c0 (by omega) lose data interior gcd
  refine ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, ?_⟩
  intro small
  obtain ⟨S, growth, half, headF, headB, headRF, headRB⟩ := selected small
  refine ⟨S, growth, ?_⟩
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos bQ data.lag_pos
  have d0 : 0 < d := by have := S.step; omega
  let : NeZero b := ⟨Nat.ne_of_gt b0⟩
  let : NeZero d := ⟨Nat.ne_of_gt d0⟩
  have ble : b ≤ Q := Nat.le_of_dvd data.lag_pos bQ
  have five : 5 * Q ≤ m := by have f := TL.five; exact_mod_cast f
  have room : 2 * Q + 3 * b + c ≤ m + c := by omega
  intro shortF shortRB a changed
  exact coincident_delay_ne_height_of_width S (by omega) headF headRF headB headRB
    ble bQ room shortF shortRB growth a changed Hc

end SkewExistenceAyb.Offsets
