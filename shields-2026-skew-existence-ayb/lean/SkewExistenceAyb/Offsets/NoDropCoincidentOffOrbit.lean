/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: the finite zero-set permutation adapts Offsets.coincident_grade
-- from a subgroup to a single invariant coset.
import SkewExistenceAyb.Offsets.NoDropCoincidentOffSubgroup

/-! Real off-subgroup rows on a complete fitted `+a` coset. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Top
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.OneShort
  SkewGluing SkewRestorationClock.Words Finset

/-- The finite zero-set argument needs only an invariant finite coset; the
profile value at the group origin is not used. -/
theorem coincident_finite_invariant_set {G K : Type*} [AddCommGroup G] [Finite G] [Field K]
    (C : Set G) {a : G} (stable : ∀ x ∈ C, a + x ∈ C)
    (P Δ : G → K) {w : K} (w0 : w ≠ 0) (changing : P a = 0)
    (corner : ∀ x ∈ C, Δ x ≠ 0 → P x = 0)
    (eqn : ∀ x ∈ C, w * (P (a + x) - P x) + (P a + P x) * Δ (a + x) = 0) :
    ∀ x ∈ C, P (a + x) = P x := by
  set Z : Set G := {x | x ∈ C ∧ P x = 0} with hZ
  have maps : Set.MapsTo (fun x => a + x) Z Z := by
    rintro x ⟨hx, hx0⟩
    refine ⟨stable x hx, ?_⟩
    have e := eqn x hx
    rw [hx0, changing, sub_zero, add_zero, zero_mul, add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left w0
  have onto : Set.SurjOn (fun x => a + x) Z Z :=
    ((Set.toFinite Z).injOn_iff_bijOn_of_mapsTo maps).1
      (add_right_injective a).injOn |>.surjOn
  intro x hx
  by_cases zero : P x = 0
  · rw [(maps ⟨hx, zero⟩).2, zero]
  have target : P (a + x) ≠ 0 := fun h => by
    obtain ⟨z, hz, e⟩ := onto ⟨stable x hx, h⟩
    exact zero (add_right_injective a e ▸ hz.2)
  have arrival : Δ (a + x) = 0 := by
    by_contra ne
    exact target (corner (a + x) (stable x hx) ne)
  have e := eqn x hx
  rw [arrival, mul_zero, add_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left w0)

/-- The natural representatives of a single `L`-coset have the same remainder
modulo L, including the wrap at b. -/
theorem coincident_coset_remainder {b L : ℕ} [NeZero b]
    (Lb : L ∣ b) {r t : ZMod b} (same : r - t ∈ Slab.H b L) :
    r.val % L = t.val % L := by
  have mem : (((r.val : ℤ) - (t.val : ℤ) : ℤ) : ZMod b) ∈ Slab.H b L := by
    simpa only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] using same
  have div := (Slab.mem_H (b := b) Lb ((r.val : ℤ) - t.val)).1 mem
  have eq : (((t.val : ℤ) : ZMod L)) = ((r.val : ℤ) : ZMod L) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).2 div
  have vals := congrArg ZMod.val eq
  simpa only [Int.cast_natCast, ZMod.val_natCast] using vals.symm

/-- Every representative of a middle L-coset is a genuine fitted test
`H<r.val<b-H`, regardless of b-wrap. -/
theorem coincident_middle_coset_fits {H L b : ℕ} [NeZero b]
    (H0 : 0 < H) (HL : H < L) (Lb : L ∣ b) (t r : ZMod b)
    (middleLo : H < t.val % L) (middleHi : t.val % L + H < L)
    (same : r - t ∈ Slab.H b L) : H < r.val ∧ H + r.val < b := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have L0 : 0 < L := by omega
  have rlt := ZMod.val_lt r
  have remEq := coincident_coset_remainder Lb same
  have mlo : H < r.val % L := by rw [remEq]; exact middleLo
  have mhi : r.val % L + H < L := by rw [remEq]; exact middleHi
  have modle : r.val % L ≤ r.val := Nat.mod_le _ _
  have div : L ∣ b - (r.val - r.val % L) := Nat.dvd_sub Lb (Nat.dvd_sub_mod r.val)
  have bound := Nat.le_of_dvd (by omega : 0 < b - (r.val - r.val % L)) div
  omega

/-- Every phase in a genuinely fitted middle off-subgroup coset satisfies the
actual grade-H comparison, including when the arriving difference equals the
original change. No off-subgroup period is assumed. -/
theorem coincident_middle_coset_comparison {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (HL : H < L) (Lb : L ∣ b)
    (a t : ZMod b) (a0 : a ≠ 0) (ha : a ∈ Slab.H b L)
    (delay : H ≤ delayAt Fu a) (changed : anchoredCoincidentArrival h b c a a ≠ 0)
    (tOutside : t ∉ Slab.H b L)
    (middleLo : H < t.val % L) (middleHi : t.val % L + H < L) (Hc : H ≤ c) :
    ∀ r : ZMod b, r - t ∈ Slab.H b L → Fu H (a + r) = Fu H r := by
  let C : Set (ZMod b) := {r | r - t ∈ Slab.H b L}
  have stable : ∀ r ∈ C, a + r ∈ C := by
    intro r hr
    change r - t ∈ Slab.H b L at hr
    change a + r - t ∈ Slab.H b L
    have sum := (Slab.H b L).add_mem ha hr
    convert sum using 1
    abel
  have outside : ∀ r ∈ C, r ∉ Slab.H b L := by
    intro r hr member
    change r - t ∈ Slab.H b L at hr
    have result := (Slab.H b L).sub_mem member hr
    apply tOutside
    simpa only [sub_sub_cancel] using result
  have nonzero : ∀ r ∈ C, r ≠ 0 := by
    intro r hr eq
    exact outside r hr (by rw [eq]; exact (Slab.H b L).zero_mem)
  have changing := (anchored_physical_corner_nonzero_phase S H0 headF headRF headB headRB
    bQ dvd room shortF shortRB growth a a a0 changed).1
  have corner : ∀ r ∈ C, anchoredCoincidentArrival h b c a r ≠ 0 → Fu H r = 0 := by
    intro r hr nz
    exact (anchored_physical_corner_nonzero_phase S H0 headF headRF headB headRB
      bQ dvd room shortF shortRB growth a r (nonzero r hr) nz).1
  have equation : ∀ r ∈ C,
      anchoredCoincidentArrival h b c a a * (Fu H (a + r) - Fu H r) +
        (Fu H a + Fu H r) * anchoredCoincidentArrival h b c a (a + r) = 0 := by
    intro r hr
    have bounds := coincident_middle_coset_fits H0 HL Lb t r middleLo middleHi hr
    have out : a + r ≠ 0 := nonzero (a + r) (stable r hr)
    have low := off_subgroup_low_sum_zero_of_width S headF headRF bQ dvd room shortF growth
      HL Lb a r a0 ha out Hc bounds.1 bounds.2 delay
    have row := off_subgroup_actual_shifted_row S H0 headF headRF bQ dvd room shortF growth
      HL Lb a r a0 ha delay (outside r hr) bounds.1 bounds.2 (by omega)
    have Hle : H ≤ b := by
      have step := S.step
      have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
      omega
    have periods : ∀ u < H, Function.Periodic (Fu u) a := (le_delayAt Hle).1 delay
    have lowerEq : offSubgroupLowerResidual S a r =
        ∑ u ∈ range H, coincidentArmDifference S a r.val u := by
      unfold offSubgroupLowerResidual
      refine (Finset.sum_congr rfl fun u hu => ?_).symm
      have uH := Finset.mem_range.mp hu
      exact off_subgroup_lower_arm_expression S bQ room a r uH bounds.1 bounds.2 (periods u uH)
    rw [lowerEq, low, add_zero] at row
    exact row
  have result := coincident_finite_invariant_set C stable (Fu H) (anchoredCoincidentArrival h b c a)
    changed changing corner equation
  intro r hr
  exact result r hr

/-- In particular, the named original nonzero off-subgroup phase is compared;
there is no distinct-arrival side condition. -/
theorem coincident_middle_phase_comparison {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (HL : H < L) (Lb : L ∣ b)
    (a t : ZMod b) (a0 : a ≠ 0) (ha : a ∈ Slab.H b L)
    (delay : H ≤ delayAt Fu a) (changed : anchoredCoincidentArrival h b c a a ≠ 0)
    (tOutside : t ∉ Slab.H b L)
    (middleLo : H < t.val % L) (middleHi : t.val % L + H < L) (Hc : H ≤ c) :
    Fu H (a + t) = Fu H t := by
  apply coincident_middle_coset_comparison S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth HL Lb a t a0 ha delay changed tOutside middleLo middleHi Hc
  simpa only [sub_self] using (Slab.H b L).zero_mem

/-- If an actual delay-H discrepancy exists in the `H≤c` branch, the exact
joint subgroup and the paid middle cosets force it to an endpoint coset. -/
theorem coincident_delay_gap_endpoint_coset {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (a : ZMod b) (delay : delayAt Fu a = H)
    (changed : anchoredCoincidentArrival h b c a a ≠ 0) (Hc : H ≤ c) :
    ∃ L : ℕ, L ∣ b ∧ d ∣ L ∧ H < L ∧
      (∀ u < H, Function.Periodic (Fu u) (L : ZMod b)) ∧
      EarlierPeriodSubgroup (H := H) Fu = Slab.H b L ∧
      a ∈ Slab.H b L ∧
      (∀ v ∈ Slab.H b L, Fu H (a + v) = Fu H v) ∧
      ∃ r : ZMod b, r ∉ Slab.H b L ∧ r + a ∉ Slab.H b L ∧
        Fu H (r + a) ≠ Fu H r ∧
        (r.val % L ≤ H ∨ L ≤ r.val % L + H) := by
  obtain ⟨L, Lb, dL, HL, LP, exactGroup, ha, inv, r, outside, outside', bad⟩ :=
    coincident_joint_period_off_subgroup_seam S H0 headF headRF headB headRB bQ dvd room
      shortF shortRB growth a delay changed
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have Hb : H < b := by have := S.step; omega
  have a0 : a ≠ 0 := by
    intro az
    have full : b ≤ delayAt Fu (0 : ZMod b) := (le_delayAt le_rfl).2 (by
      intro u ub z
      simp)
    rw [← az, delay] at full
    omega
  have endpoint : r.val % L ≤ H ∨ L ≤ r.val % L + H := by
    by_contra no
    have lo : H < r.val % L := by omega
    have hi : r.val % L + H < L := by omega
    have eq := coincident_middle_phase_comparison S H0 headF headRF headB headRB bQ dvd room
      shortF shortRB growth HL Lb a r a0 ha (by rw [delay]) changed outside lo hi Hc
    exact bad (by simpa only [add_comm] using eq)
  exact ⟨L, Lb, dL, HL, LP, exactGroup, ha, inv, r, outside, outside', bad, endpoint⟩

/-- On the same selected reduced witness, a delay-H discrepancy in `H≤c`
must lie in an endpoint coset of the actual joint period. -/
theorem selected_reduced_endpoint_coset_seam {F B : Diagram} {m c n Q t q₀ : ℕ}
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
          ∀ a : ZMod b, delayAt Fu a = m - n →
            anchoredCoincidentArrival h b c a a ≠ 0 →
            ∃ L : ℕ, L ∣ b ∧ d ∣ L ∧ m - n < L ∧
              (∀ u < m - n, Function.Periodic (Fu u) (L : ZMod b)) ∧
              EarlierPeriodSubgroup (H := m - n) Fu = Slab.H b L ∧
              a ∈ Slab.H b L ∧
              (∀ v ∈ Slab.H b L, Fu (m - n) (a + v) = Fu (m - n) v) ∧
              ∃ r : ZMod b, r ∉ Slab.H b L ∧ r + a ∉ Slab.H b L ∧
                Fu (m - n) (r + a) ≠ Fu (m - n) r ∧
                (r.val % L ≤ m - n ∨ L ≤ r.val % L + (m - n)))) := by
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
  exact coincident_delay_gap_endpoint_coset S (by omega) headF headRF headB headRB
    ble bQ room shortF shortRB growth a delay changed Hc

end SkewExistenceAyb.Offsets
