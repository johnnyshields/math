/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropCoincidentHigh

/-! The measured earlier-period subgroup pays the physical lower arms. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Top
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.OneShort
  SkewGluing SkewRestorationClock.Words Finset

/-- Every lower grade has its actual completed-profile zero at the origin,
from the third lower-blank clause; no coincident-grade read is used. -/
theorem coincident_lower_zero_class {F B : Diagram} {N H b c d u : ℕ}
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (uH : u < H) : Fu u 0 = 0 := by
  have zero := S.lower_blank u (by omega) 0
    (Or.inr (Or.inr ⟨uH, by omega, by omega⟩)) (fun eq => by omega)
  simpa only [Int.cast_zero] using zero

/-- A genuine period L fixes every L-multiple of the cyclic argument. -/
theorem coincident_periodic_subgroup_value {b L : ℕ} {f : ZMod b → HField}
    (per : Function.Periodic f (L : ZMod b)) {r : ZMod b} (hr : r ∈ Slab.H b L) :
    f r = f 0 := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hr
  have e := (per.zsmul k) 0
  simpa only [zero_add, ← hk] using e

/-- Every real lower-grade arm in the two anchored tests is zero. The only
periodicity consumed is the certified period L of grades strictly below H. -/
theorem anchored_coincident_lower_arm_zero {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (HL : H < L) (Lb : L ∣ b)
    (earlier : ∀ u < H, Function.Periodic (Fu u) (L : ZMod b))
    (a t : ZMod b) (ha : a ∈ Slab.H b L) (ht : t ∈ Slab.H b L)
    (a0 : a ≠ 0) (t0 : t ≠ 0) (out : a + t ≠ 0) {u : ℕ} (uH : u < H) :
    coincidentArmDifference S a t.val u = 0 := by
  have fitted := anchored_quadratic_fitted_arms S H0 bQ room HL Lb a t a0 t0 ht out
  have zero := coincident_lower_zero_class S uH
  have per := earlier u uH
  have zA : Fu u (a + t) = 0 :=
    (coincident_periodic_subgroup_value per (add_mem ha ht)).trans zero
  have zB : Fu u (-a) = 0 :=
    (coincident_periodic_subgroup_value per (neg_mem ha)).trans zero
  have zK : Fu u (-t) = 0 :=
    (coincident_periodic_subgroup_value per (neg_mem ht)).trans zero
  obtain ⟨_, _, _, _, _, A, A', B, B', K⟩ := fitted.2 u (by omega)
  unfold coincidentArmDifference Board.armsZ
  dsimp only
  simp only [show (h.turn.board (H + c) S.reach).l = N from rfl,
    show (h.turn.board (H + c) S.reach).e = H + c from rfl]
  rw [A, A', B, B', K, zA, zB, zK]
  ring

/-- Any non-base node of the actual growth chain already certifies the periods
of all grades below H. The base node itself is not silently strengthened. -/
theorem earlier_periods_of_nonbase_growth {F B : Diagram} {N H b c d L : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (G : OffsetGrowth Fu H d L) (nonbase : L ≠ d) :
    ∀ u < H, Function.Periodic (Fu u) (L : ZMod b) := by
  have dvdD : ∀ D, OffsetGrowth Fu H d D → d ∣ D := by
    intro D GD
    induction GD with
    | base => exact dvd_rfl
    | step _ DE _ _ _ ih => exact ih.trans DE
  cases G with
  | base => exact (nonbase rfl).elim
  | @step D E prev DE Eb keeps least =>
    have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
    have D0 : 0 < D := Nat.pos_of_dvd_of_pos (DE.trans Eb) b0
    have dD := dvdD D prev
    have d_le : d ≤ D := Nat.le_of_dvd D0 dD
    have Hd : H < d := by have := S.step; omega
    have dE : d ∣ L := dD.trans DE
    intro u uH
    rcases Nat.eq_zero_or_pos u with rfl | u0
    · obtain ⟨k, hk⟩ := dE
      have p := S.lead_period.nsmul k
      have ek : (L : ZMod b) = k • (d : ZMod b) := by
        rw [hk, nsmul_eq_mul]
        push_cast
        ring
      rw [ek]
      exact p
    · intro r
      exact keeps u u0 (by omega) r (fun eq => by omega)

/-- The full lower physical arm sum vanishes term by term on the actual
subgroup, using no later-period or kernel-comparison premise. -/
theorem anchored_coincident_lower_sum_zero {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (HL : H < L) (Lb : L ∣ b)
    (earlier : ∀ u < H, Function.Periodic (Fu u) (L : ZMod b))
    (a t : ZMod b) (ha : a ∈ Slab.H b L) (ht : t ∈ Slab.H b L)
    (a0 : a ≠ 0) (t0 : t ≠ 0) (out : a + t ≠ 0) :
    ∑ u ∈ range H, coincidentArmDifference S a t.val u = 0 := by
  apply Finset.sum_eq_zero
  intro u hu
  exact anchored_coincident_lower_arm_zero S H0 bQ room HL Lb earlier a t ha ht a0 t0 out
    (Finset.mem_range.mp hu)

/-- The coincident-grade subgroup comparison is fully discharged from the
actual ordered tests once the earlier-period certificate is supplied.
No period at grade H, global shortness, or chart is assumed. -/
theorem anchored_coincident_grade_of_earlier_periods {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (HL : H < L) (Lb : L ∣ b)
    (earlier : ∀ u < H, Function.Periodic (Fu u) (L : ZMod b))
    (a : ZMod b) (ha : a ∈ Slab.H b L) (a0 : a ≠ 0)
    (changed : anchoredCoincidentArrival h b c a a ≠ 0) :
    ∀ t ∈ Slab.H b L, Fu H (a + t) = Fu H t := by
  apply anchored_coincident_grade_lower_only S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth HL Lb a ha a0 changed
  intro t ht t0 out
  exact anchored_coincident_lower_sum_zero S H0 bQ room HL Lb earlier a t ha ht a0 t0 out

/-- A non-base node of a supplied physical growth chain is an actual producer of
the earlier-period input for the coincident-grade comparison. -/
theorem anchored_coincident_grade_of_nonbase_growth {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (growthL : OffsetGrowth Fu H d L) (nonbase : L ≠ d)
    (HL : H < L) (Lb : L ∣ b)
    (a : ZMod b) (ha : a ∈ Slab.H b L) (a0 : a ≠ 0)
    (changed : anchoredCoincidentArrival h b c a a ≠ 0) :
    ∀ t ∈ Slab.H b L, Fu H (a + t) = Fu H t :=
  anchored_coincident_grade_of_earlier_periods S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth HL Lb (earlier_periods_of_nonbase_growth S growthL nonbase)
    a ha a0 changed

/-- The same selected reduced-pitch, positive-displacement witness supplies the
fully paid coincident comparison, conditional on physical shortness and the
measured earlier-period subgroup certificate. -/
theorem selected_reduced_coincident_grade {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n < m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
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
          ∀ L, m - n < L → L ∣ b →
            (∀ u < m - n, Function.Periodic (Fu u) (L : ZMod b)) →
            ∀ a : ZMod b, a ∈ Slab.H b L → a ≠ 0 →
              anchoredCoincidentArrival h b c a a ≠ 0 →
              ∀ v ∈ Slab.H b L, Fu (m - n) (a + v) = Fu (m - n) v)) := by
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
  intro shortF shortRB L HL Lb earlier a ha a0 changed
  exact anchored_coincident_grade_of_earlier_periods S (by omega) headF headRF headB headRB
    ble bQ room shortF shortRB growth HL Lb earlier a ha a0 changed

end SkewExistenceAyb.Offsets
