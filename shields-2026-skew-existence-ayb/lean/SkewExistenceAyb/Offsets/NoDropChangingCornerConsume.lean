/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropChangingCornerLeaf
import SkewExistenceAyb.Offsets.CoincidentGrade

/-! Actual private changing corners and the coincident-grade consumer. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Top
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.OneShort
  SkewGluing SkewRestorationClock.Words

/-- An actual off-grid d-divisible corner determines the two fitted phase slabs
and the same strict private offset, with no extra placement hypothesis. -/
theorem private_corner_phase_windows {N b c d i j : ℕ} [NeZero b]
    (cd : c < d) (db : d ∣ b) (di : d ∣ i)
    (wi : InWindow N b c i) (wj : InWindow N b c j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0) :
    ∃ (s s' : ℕ) (x : Fin (b - c - 1)),
      (s : ZMod b) = c ∧ (s' : ZMod b) = c ∧
      s + (b - c - 1) + c < N ∧ s' + (b - c - 1) + c < N ∧
      x.val + c < b - c - 1 ∧ s + 1 + x.val = i ∧ s' + 1 + x.val = j := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  let r := i % b
  have rlt : r < b := Nat.mod_lt i b0
  have rle : r ≤ i := Nat.mod_le _ _
  have jm : j % b = r := by
    have e := congrArg ZMod.val same
    simpa only [ZMod.val_natCast] using e.symm
  have rj : r ≤ j := by rw [← jm]; exact Nat.mod_le _ _
  have r0 : 0 < r := by
    by_contra z
    apply off
    apply (ZMod.natCast_eq_zero_iff _ _).2
    exact Nat.dvd_of_mod_eq_zero (by dsimp [r] at *; omega)
  have dr : d ∣ r := by
    have dbase : d ∣ i - r := db.trans (by dsimp [r]; exact Nat.dvd_sub_mod i)
    have e := Nat.dvd_sub di dbase
    have eq : i - (i - r) = r := Nat.sub_sub_self rle
    rwa [eq] at e
  have dlo := Nat.le_of_dvd r0 dr
  have dr' : d ∣ b - r := Nat.dvd_sub db dr
  have dhi := Nat.le_of_dvd (by omega : 0 < b - r) dr'
  have cr : c < r := by omega
  have rcb : r + c < b := by omega
  let s := i - r + c
  let s' := j - r + c
  let x : Fin (b - c - 1) := ⟨r - c - 1, by omega⟩
  have bdi : b ∣ i - r := by dsimp [r]; exact Nat.dvd_sub_mod i
  have bdj : b ∣ j - r := by rw [← jm]; exact Nat.dvd_sub_mod j
  refine ⟨s, s', x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [s]
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 bdi, zero_add]
  · dsimp [s']
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 bdj, zero_add]
  · dsimp [s]; have := wi.2; omega
  · dsimp [s']; have := wj.2; omega
  · dsimp [x]; omega
  · dsimp [s, x]; omega
  · dsimp [s', x]; omega

/-- The actual private discrepancy directly supplies the grade-H zero: the
phase slabs and all free/leaf alternatives are constructed, not assumed. -/
theorem natural_private_changing_zero {F B : Diagram} {N H Q b c d T : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (T0 : 0 < T) {i j : ℕ}
    (wi : InWindow N b T i) (wj : InWindow N b T j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (close : (i : ZMod b) + T ≠ c)
    (changing : entryAt h.left h.span_left T i ≠ entryAt h.left h.span_left T j) :
    T = c ∧ d ∣ i ∧ d < b ∧ Fu H i = 0 ∧
      ent h.turn.xM i (N - (i + c)) = 0 ∧
      ent h.rot.swap.turn.xM i (N - (i + c)) = 0 := by
  have corner := natural_private_slab_corner h S headF headRF bQ dvd room shortF growth T0
    wi wj same off close changing
  have Tc : T = c := corner.1
  have di : d ∣ i := corner.2
  subst T
  have cd : c < d := by have := S.step; omega
  obtain ⟨s, s', x, ph, ph', fit, fit', xc, iEq, jEq⟩ :=
    private_corner_phase_windows cd S.dvd di wi wj same off
  have wi' : InWindow N b c (s + 1 + x.val) := by rwa [iEq]
  have wj' : InWindow N b c (s' + 1 + x.val) := by rwa [jEq]
  have changed : ent (cM h.left h.span_left) (s + 1 + x.val)
      (N - (s + 1 + x.val + c)) ≠
      ent (cM h.left h.span_left) (s' + 1 + x.val)
        (N - (s' + 1 + x.val + c)) := by
    rw [iEq, jEq]
    rw [entryAt_eq h.left h.span_left (by have := wi.2; omega),
      entryAt_eq h.left h.span_left (by have := wj.2; omega)] at changing
    exact changing
  have result := natural_phased_changing_corner_zero S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth ph ph' fit fit' x xc wi' wj' changed
  have castEq : (s : ZMod b) + 1 + x.val = i := by
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → ZMod b) iEq
  rw [iEq, castEq] at result
  exact ⟨rfl, di, result.1, result.2.1, result.2.2.1, result.2.2.2⟩

/-- The arriving difference at a cyclic phase is read from two actual fitted
root corners. At phase zero these are still real entries, not a completed list value. -/
noncomputable def physicalCoincidentArrival {F B : Diagram} {N : ℕ}
    (h : Coequal F B N) (b c : ℕ) (r : ZMod b) : HField :=
  entryAt h.left h.span_left c (b + r.val) -
    entryAt h.left h.span_left c (2 * b + r.val)

/-- The exact zero-changing input on every genuinely fitted nonzero arriving phase.
The phase-zero value of the coincident profile is deliberately not read. -/
theorem physical_coincident_corner_nonzero_phase {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) :
    ∀ r : ZMod b, r ≠ 0 → physicalCoincidentArrival h b c r ≠ 0 →
      Fu H r = 0 ∧
      ent h.turn.xM (b + r.val) (N - (b + r.val + c)) = 0 ∧
      ent h.rot.swap.turn.xM (b + r.val) (N - (b + r.val + c)) = 0 := by
  intro r off nz
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have rv := ZMod.val_lt r
  let i := b + r.val
  let j := 2 * b + r.val
  have ci : (i : ZMod b) = r := by
    dsimp [i]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  have cj : (j : ZMod b) = r := by
    dsimp [j]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
  have same : (i : ZMod b) = j := ci.trans cj.symm
  have op : (i : ZMod b) ≠ 0 := ci ▸ off
  have wi : InWindow N b c i := by dsimp [InWindow, i]; omega
  have wj : InWindow N b c j := by dsimp [InWindow, j]; omega
  have close : (i : ZMod b) + c ≠ c := by
    intro eq
    apply op
    exact add_right_cancel (by simpa only [zero_add] using eq)
  have changing : entryAt h.left h.span_left c i ≠ entryAt h.left h.span_left c j := by
    intro eq
    apply nz
    change entryAt h.left h.span_left c i - entryAt h.left h.span_left c j = 0
    rw [eq, sub_self]
  have result := natural_private_changing_zero S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth S.width wi wj same op close changing
  exact ⟨by rw [← ci]; exact result.2.2.2.1, result.2.2.2.2.1, result.2.2.2.2.2⟩

/-- The coincident-grade consumer with the real arriving difference. Its omitted
zero-class value and measured cyclic equation are explicit independent inputs. -/
theorem physical_coincident_grade_consumer {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (K : AddSubgroup (ZMod b)) {a : ZMod b} (ha : a ∈ K)
    (changed : physicalCoincidentArrival h b c a ≠ 0)
    (zeroClass : Fu H 0 = 0)
    {w : HField} (w0 : w ≠ 0)
    (measured : ∀ t ∈ K, a + t ≠ 0 →
      w * (Fu H (a + t) - Fu H t) +
        (Fu H a + Fu H t) * physicalCoincidentArrival h b c (a + t) = 0) :
    ∀ t ∈ K, Fu H (a + t) = Fu H t := by
  have physical := physical_coincident_corner_nonzero_phase S H0 headF headRF headB headRB
    bQ dvd room shortF shortRB growth
  have corner : ∀ y, physicalCoincidentArrival h b c y ≠ 0 → Fu H y = 0 := by
    intro y ny
    by_cases y0 : y = 0
    · simpa only [y0] using zeroClass
    · exact (physical y y0 ny).1
  exact coincident_grade K ha (Fu H) (physicalCoincidentArrival h b c) w0 zeroClass
    (corner a changed) corner measured

/-- The same selected reduced witness supplies zero-changing on all nonzero
genuinely measured arriving phases, under the two explicit short-item bounds. -/
theorem selected_reduced_physical_coincident_corner {F B : Diagram} {m c n Q t q₀ : ℕ}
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
          ∀ r : ZMod b, r ≠ 0 → physicalCoincidentArrival h b c r ≠ 0 →
            Fu (m - n) r = 0 ∧
            ent h.turn.xM (b + r.val) (m + c - (b + r.val + c)) = 0 ∧
            ent h.rot.swap.turn.xM (b + r.val) (m + c - (b + r.val + c)) = 0)) := by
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
  intro shortF shortRB
  exact physical_coincident_corner_nonzero_phase S (by omega) headF headRF headB headRB
    ble bQ room shortF shortRB growth

end SkewExistenceAyb.Offsets
