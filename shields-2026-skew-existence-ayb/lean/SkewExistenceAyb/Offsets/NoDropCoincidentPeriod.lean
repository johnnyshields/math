/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropCoincidentLower
import SkewExistenceAyb.Placements.CellSteps

/-! Exact joint lower-grade periods and the remaining off-subgroup seam. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Top
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words

/-- The exact subgroup preserving every earlier profile, without including grade H. -/
def EarlierPeriodSubgroup {b H : ℕ} (Fu : ℕ → ZMod b → HField) : AddSubgroup (ZMod b) where
  carrier := {x | ∀ u < H, Function.Periodic (Fu u) x}
  zero_mem' := fun u _ z => by rw [add_zero]
  add_mem' := fun p q u hu => (p u hu).add_period (q u hu)
  neg_mem' := fun p u hu => (p u hu).neg

/-- A period generator with its actual membership gives both inclusions, not
just a one-way divisibility condition. -/
theorem earlier_period_subgroup_eq {b H L : ℕ} [NeZero b]
    {Fu : ℕ → ZMod b → HField} (Lb : L ∣ b)
    (LP : ∀ u < H, Function.Periodic (Fu u) (L : ZMod b))
    (least : ∀ z : ℕ, (∀ u < H, Function.Periodic (Fu u) (z : ZMod b)) → L ∣ z) :
    EarlierPeriodSubgroup (H := H) Fu = Slab.H b L := by
  ext x
  constructor
  · intro hx
    have hx' : ∀ u < H, Function.Periodic (Fu u) x := hx
    have div : L ∣ x.val := least x.val (by
      simpa only [ZMod.natCast_zmod_val] using hx')
    have member := (Slab.mem_H_nat (b := b) Lb x.val).2 div
    simpa only [ZMod.natCast_zmod_val] using member
  · intro hx
    change ∀ u < H, Function.Periodic (Fu u) x
    intro u uH
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
    rw [← hk]
    exact (LP u uH).zsmul k

/-- For positive H the true joint period is a multiple of the leading least
period, hence exceeds H by the actual step bound. -/
theorem earlier_generator_divisible_and_large {F B : Diagram} {N H b c d L : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (Lb : L ∣ b)
    (LP : ∀ u < H, Function.Periodic (Fu u) (L : ZMod b)) :
    d ∣ L ∧ H < L := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have L0 : 0 < L := Nat.pos_of_dvd_of_pos Lb b0
  have L_le := Nat.le_of_dvd b0 Lb
  have dval := S.lead_least (L : ZMod b) (LP 0 H0)
  have dL : d ∣ L := by
    rcases lt_or_eq_of_le L_le with lt | eq
    · simpa only [ZMod.val_natCast_of_lt lt] using dval
    · simpa only [eq] using S.dvd
  have d_le := Nat.le_of_dvd L0 dL
  have step := S.step
  exact ⟨dL, by omega⟩

/-- A delay of at least H is exactly membership in the joint earlier subgroup. -/
theorem delay_ge_iff_earlier_subgroup {b H : ℕ} [NeZero b]
    {Fu : ℕ → ZMod b → HField} (Hb : H ≤ b) (a : ZMod b) :
    H ≤ delayAt Fu a ↔ a ∈ EarlierPeriodSubgroup (H := H) Fu := by
  exact le_delayAt Hb

/-- The actual least generator of the joint earlier periods, with its membership,
leading-grid divisibility, strict grade bound and exact subgroup. -/
theorem exists_exact_earlier_period_generator {F B : Diagram} {N H b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) :
    ∃ L : ℕ, L ∣ b ∧ d ∣ L ∧ H < L ∧
      (∀ u < H, Function.Periodic (Fu u) (L : ZMod b)) ∧
      EarlierPeriodSubgroup (H := H) Fu = Slab.H b L ∧
      (∀ a : ZMod b, H ≤ delayAt Fu a ↔ a ∈ Slab.H b L) := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have Hb : H < b := by have := S.step; omega
  have grow : ∀ x : ZMod b, x ≠ 0 →
      (∀ u < H, Function.Periodic (Fu u) x) → H < x.val := by
    intro x x0 periods
    have x0' : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr x0)
    have div : d ∣ x.val := S.lead_least x (periods 0 H0)
    have lower := Nat.le_of_dvd x0' div
    have := S.step
    omega
  obtain ⟨L, Lb, HL, LP, least⟩ :=
    exists_period_generator_with_period (Fp := Fu) Hb grow
  have bounds := earlier_generator_divisible_and_large S H0 Lb LP
  have exactGroup := earlier_period_subgroup_eq Lb LP least
  refine ⟨L, Lb, bounds.1, HL, LP, exactGroup, ?_⟩
  intro a
  rw [← exactGroup]
  exact delay_ge_iff_earlier_subgroup Hb.le a

/-- On the actual joint earlier-period subgroup the physical coincident comparison
is paid. If the true delay is exactly H, its first failure necessarily lies
outside that subgroup, together with its a-translate. -/
theorem coincident_joint_period_off_subgroup_seam {F B : Diagram}
    {N H Q b c d : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (a : ZMod b)
    (delay : delayAt Fu a = H) (changed : anchoredCoincidentArrival h b c a a ≠ 0) :
    ∃ L : ℕ, L ∣ b ∧ d ∣ L ∧ H < L ∧
      (∀ u < H, Function.Periodic (Fu u) (L : ZMod b)) ∧
      EarlierPeriodSubgroup (H := H) Fu = Slab.H b L ∧
      a ∈ Slab.H b L ∧
      (∀ t ∈ Slab.H b L, Fu H (a + t) = Fu H t) ∧
      ∃ r : ZMod b, r ∉ Slab.H b L ∧ r + a ∉ Slab.H b L ∧
        Fu H (r + a) ≠ Fu H r := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have Hb : H < b := by have := S.step; omega
  obtain ⟨L, Lb, dL, HL, LP, exactGroup, delayMember⟩ :=
    exists_exact_earlier_period_generator S H0
  have ha : a ∈ Slab.H b L := (delayMember a).1 (by rw [delay])
  have a0 : a ≠ 0 := by
    intro az
    have full : b ≤ delayAt Fu (0 : ZMod b) := (le_delayAt le_rfl).2 (by
      intro u ub z
      simp)
    rw [← az, delay] at full
    omega
  have invariant := anchored_coincident_grade_of_earlier_periods S H0 headF headRF headB headRB
    bQ dvd room shortF shortRB growth HL Lb LP a ha a0 changed
  have aPeriods : ∀ u < H, Function.Periodic (Fu u) a :=
    (le_delayAt Hb.le).1 (by rw [delay])
  have missing : ¬Function.Periodic (Fu H) a := by
    intro per
    have all : ∀ u < H + 1, Function.Periodic (Fu u) a := by
      intro u uH
      rcases lt_or_eq_of_le (by omega : u ≤ H) with lt | eq
      · exact aPeriods u lt
      · simpa only [eq] using per
    have larger : H + 1 ≤ delayAt Fu a := (le_delayAt (by omega)).2 all
    omega
  have ex : ∃ r : ZMod b, Fu H (r + a) ≠ Fu H r := by
    by_contra none
    apply missing
    intro r
    by_contra bad
    exact none ⟨r, bad⟩
  obtain ⟨r, bad⟩ := ex
  have outside : r ∉ Slab.H b L := by
    intro mem
    exact bad (by simpa only [add_comm] using invariant r mem)
  have outside' : r + a ∉ Slab.H b L := by
    intro mem
    have m : r + a - a ∈ Slab.H b L := (Slab.H b L).sub_mem mem ha
    exact outside (by simpa only [add_sub_cancel_right] using m)
  exact ⟨L, Lb, dL, HL, LP, exactGroup, ha, invariant, r, outside, outside', bad⟩

/-- The selected reduced positive-displacement witness uses the actual joint
period generator, and exposes the exact remaining off-subgroup discrepancy. -/
theorem selected_reduced_joint_period_seam {F B : Diagram} {m c n Q t q₀ : ℕ}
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
          ∀ a : ZMod b, delayAt Fu a = m - n →
            anchoredCoincidentArrival h b c a a ≠ 0 →
            ∃ L : ℕ, L ∣ b ∧ d ∣ L ∧ m - n < L ∧
              (∀ u < m - n, Function.Periodic (Fu u) (L : ZMod b)) ∧
              EarlierPeriodSubgroup (H := m - n) Fu = Slab.H b L ∧
              a ∈ Slab.H b L ∧
              (∀ v ∈ Slab.H b L, Fu (m - n) (a + v) = Fu (m - n) v) ∧
              ∃ r : ZMod b, r ∉ Slab.H b L ∧ r + a ∉ Slab.H b L ∧
                Fu (m - n) (r + a) ≠ Fu (m - n) r)) := by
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
  intro shortF shortRB a delay changed
  exact coincident_joint_period_off_subgroup_seam S (by omega) headF headRF headB headRB
    ble bQ room shortF shortRB growth a delay changed

end SkewExistenceAyb.Offsets
