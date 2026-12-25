/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropCoincidentOffOrbit

/-! Physical lower-arm entries at strictly negative signed reach. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset

/-- The two ordered lower entries at negative reach, in their actual individual
kernel coordinates. The row and column here are both physical: this is not an
upper-triangular entry or an application of an upper cut-zero. -/
theorem off_subgroup_negative_reach_physical {F B : Diagram} {N H Q b c d u : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (a t : ZMod b)
    (negative : c + u < H) :
    let y := b + a.val
    let y' := 2 * b + a.val
    let k := H - (c + u)
    offSubgroupFirstWeight S a t u =
      ent (cM h.left h.span_left) (y + c + k) (N - (y + c)) -
      ent (cM h.left h.span_left) (y' + c + k) (N - (y' + c)) ∧
    offSubgroupSecondWeight S a t u =
      ent (cM h.left h.span_left) (y + t.val) (N - (y + t.val - k)) -
      ent (cM h.left h.span_left) (y' + t.val) (N - (y' + t.val - k)) := by
  let y := b + a.val
  let y' := 2 * b + a.val
  let k := H - (c + u)
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have step := S.step
  have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
  have hk : 0 < k := by dsimp [k]; omega
  have f1 := TwoCapsTranslatedContact.board_entry_actual h.turn S.reach
    (i := y + c + k) (j := y + c) (by dsimp [y]; omega)
  have f2 := TwoCapsTranslatedContact.board_entry_actual h.turn S.reach
    (i := y' + c + k) (j := y' + c) (by dsimp [y']; omega)
  have s1 := TwoCapsTranslatedContact.board_entry_actual h.turn S.reach
    (i := y + t.val) (j := y + t.val - k) (by dsimp [y]; omega)
  have s2 := TwoCapsTranslatedContact.board_entry_actual h.turn S.reach
    (i := y' + t.val) (j := y' + t.val - k) (by dsimp [y']; omega)
  have eqL : h.turn.left = h.left := Subsingleton.elim _ _
  have eqS : h.turn.span_left = h.span_left := Subsingleton.elim _ _
  rw [eqL, eqS] at f1 f2 s1 s2
  have row1 : ((y : ℤ) + H - u) = (y + c + k : ℕ) := by dsimp [k]; omega
  have row2 : ((y' : ℤ) + H - u) = (y' + c + k : ℕ) := by dsimp [k]; omega
  have col1 : ((y + c : ℕ) : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u =
      (y + t.val - k : ℕ) := by dsimp [k, y]; omega
  have col2 : ((y' + c : ℕ) : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u =
      (y' + t.val - k : ℕ) := by dsimp [k, y']; omega
  simp only [Nat.cast_add] at col1 col2
  constructor
  · change (h.turn.board (H + c) S.reach).ent ((y : ℤ) + H - u) (y + c : ℕ) -
      (h.turn.board (H + c) S.reach).ent ((y' : ℤ) + H - u) (y' + c : ℕ) = _
    rw [row1, row2, f1, f2]
  · change (h.turn.board (H + c) S.reach).ent (y + t.val : ℕ)
        ((y + c : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u) -
      (h.turn.board (H + c) S.reach).ent (y' + t.val : ℕ)
        ((y' + c : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u) = _
    simp only [Nat.cast_add] at s1 s2 ⊢
    rw [col1, col2, s1, s2]

/-- In the negative range the two physical intervals are strictly reversed,
with both endpoints inside the board. -/
theorem off_subgroup_negative_reach_fit {F B : Diagram} {N H Q b c d u : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (a t : ZMod b)
    (negative : c + u < H) :
    let y := b + a.val
    let y' := 2 * b + a.val
    let k := H - (c + u)
    0 < k ∧ y + c < y + c + k ∧ y' + c < y' + c + k ∧
      k ≤ y + t.val ∧ y + t.val - k < y + t.val ∧
      k ≤ y' + t.val ∧ y' + t.val - k < y' + t.val ∧
      y + c + k < N ∧ y' + c + k < N ∧
      y + t.val < N ∧ y' + t.val < N := by
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have step := S.step
  have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
  dsimp only
  omega

/-- Two real cut windows of the same word with equal input and test masks
compare all their entries, including below the diagonal. Their two low units
agree literally because both windows belong to the same word. -/
theorem negative_reach_cut_window_compare {F : Diagram} {N b s n x j : ℕ}
    (hF : IsConnectedSkew F) (spanF : span F = N)
    (w : Slab.Window hF spanF s n) (w' : Slab.Window hF spanF (s + b) n)
    (sameS : Slab.wS w = Slab.wS w') (sameP : Slab.wP w = Slab.wP w')
    (xlo : s + 1 ≤ x) (jlo : s + 1 ≤ j)
    (xhi : x < s + 1 + n) (jhi : j < s + 1 + n) :
    ent (cM hF spanF) x (N - j) =
      ent (cM hF spanF) (x + b) (N - (j + b)) := by
  have units : Slab.CommonUnits hF hF n := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have e := ent_eq_of_windows w w' sameS sameP units
    (i := x - (s + 1)) (j := j - (s + 1)) (by omega) (by omega)
  have one : s + 1 + (x - (s + 1)) = x := by omega
  have two : s + 1 + (j - (s + 1)) = j := by omega
  have three : s + b + 1 + (x - (s + 1)) = x + b := by omega
  have four : s + b + 1 + (j - (s + 1)) = j + b := by omega
  rw [one, two, three, four] at e
  exact e

/-- The first negative-reach weight is paid whenever the actual cut windows
cover its reversed interval and carry the same two physical masks. -/
theorem off_subgroup_negative_first_of_cut_windows {F B : Diagram}
    {N H Q b c d u s n : ℕ} [NeZero b] {h : Coequal F B N}
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (bQ : b ≤ Q) (room : 2 * Q + 3 * b + c ≤ N) (a t : ZMod b)
    (negative : c + u < H)
    (w : Slab.Window h.left h.span_left s n)
    (w' : Slab.Window h.left h.span_left (s + b) n)
    (sameS : Slab.wS w = Slab.wS w') (sameP : Slab.wP w = Slab.wP w')
    (fitLeft : s + 1 ≤ b + a.val + c)
    (fitRight : b + a.val + c + (H - (c + u)) < s + 1 + n) :
    offSubgroupFirstWeight S a t u = 0 := by
  let y := b + a.val
  let k := H - (c + u)
  have hk : 0 < k := by dsimp [k]; omega
  have e := negative_reach_cut_window_compare h.left h.span_left w w' sameS sameP
    (x := y + c + k) (j := y + c) (by dsimp [y, k] at *; omega)
    (by dsimp [y] at *; omega) (by dsimp [y, k] at *; omega)
    (by dsimp [y, k] at *; omega)
  have physical := (off_subgroup_negative_reach_physical S bQ room a t negative).1
  have row : y + c + k + b = 2 * b + a.val + c + k := by dsimp [y]; omega
  have col : y + c + b = 2 * b + a.val + c := by dsimp [y]; omega
  rw [row, col] at e
  rw [physical]
  change ent (cM h.left h.span_left) (y + c + k) (N - (y + c)) -
    ent (cM h.left h.span_left) (2 * b + a.val + c + k)
      (N - (2 * b +a.val + c)) = 0
  rw [e, sub_self]

/-- The second negative-reach weight is likewise paid by actual matching cut
windows containing its reversed interval. -/
theorem off_subgroup_negative_second_of_cut_windows {F B : Diagram}
    {N H Q b c d u s n : ℕ} [NeZero b] {h : Coequal F B N}
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (bQ : b ≤ Q) (room : 2 * Q + 3 * b + c ≤ N) (a t : ZMod b)
    (negative : c + u < H)
    (w : Slab.Window h.left h.span_left s n)
    (w' : Slab.Window h.left h.span_left (s + b) n)
    (sameS : Slab.wS w = Slab.wS w') (sameP : Slab.wP w = Slab.wP w')
    (fitLeft : s + 1 ≤ b + a.val + t.val - (H - (c + u)))
    (fitRight : b + a.val + t.val < s + 1 + n) :
    offSubgroupSecondWeight S a t u = 0 := by
  let y := b + a.val
  let k := H - (c + u)
  have bounds := off_subgroup_negative_reach_fit S bQ room a t negative
  dsimp only at bounds
  have kfit : k ≤ y + t.val := by dsimp [k, y]; omega
  have e := negative_reach_cut_window_compare h.left h.span_left w w' sameS sameP
    (x := y + t.val) (j := y + t.val - k)
    (by dsimp [y, k] at *; omega) (by dsimp [y, k] at *; omega)
    (by dsimp [y] at *; omega) (by dsimp [y, k] at *; omega)
  have physical := (off_subgroup_negative_reach_physical S bQ room a t negative).2
  have row : y + t.val + b = 2 * b + a.val + t.val := by dsimp [y]; omega
  have col : y + t.val - k + b = 2 * b + a.val + t.val - k := by dsimp [y]; omega
  rw [row, col] at e
  rw [physical]
  change ent (cM h.left h.span_left) (y + t.val) (N - (y + t.val - k)) -
    ent (cM h.left h.span_left) (2 * b + a.val + t.val)
      (N - (2 * b + a.val + t.val - k)) = 0
  rw [e, sub_self]

/-- At an omitted closing phase the genuine lower multiplier vanishes, also
when the reach is negative; no value is assigned to the corresponding weight. -/
theorem off_subgroup_negative_closing_multiplier_zero {F B : Diagram}
    {N H b c d u : ℕ} [NeZero b] {h : Coequal F B N}
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (a t : ZMod b) (uH : u < H) (per : Function.Periodic (Fu u) a)
    (close : a + t + u - H = 0) : coincidentShiftedProfile Fu H u t = 0 := by
  have zero := coincident_lower_zero_class S uH
  have negPeriod := per.neg 0
  have negZero : Fu u (-a) = 0 := by simpa only [zero_add, zero] using negPeriod
  have arg : t + u - H = -a := by linear_combination close
  unfold coincidentShiftedProfile
  rw [arg, negZero]

/-- Only the strictly negative-reach lower grades survive the already paid
positive and diagonal comparisons, on the actual fitted off-subgroup test. -/
theorem off_subgroup_lower_residual_negative {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (out : a + t ≠ 0)
    (tH : H < t.val) (tfit : H + t.val < b)
    (delay : H ≤ delayAt Fu a) :
    offSubgroupLowerResidual S a t =
      ∑ u ∈ (range H).filter (fun u => c + u < H),
        ((coincidentShiftedProfile Fu H u (t + H - u) -
            coincidentShiftedProfile Fu H u t) * offSubgroupFirstWeight S a t u +
          coincidentShiftedProfile Fu H u t * offSubgroupSecondWeight S a t u) := by
  have Hle : H ≤ b := by
    have step := S.step
    have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
    omega
  have periods : ∀ u < H, Function.Periodic (Fu u) a := (le_delayAt Hle).1 delay
  unfold offSubgroupLowerResidual
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro u hu hnot
  have uH := Finset.mem_range.mp hu
  have nonneg : H ≤ c + u := by
    by_contra bad
    exact hnot (Finset.mem_filter.mpr ⟨hu, by omega⟩)
  have expr := off_subgroup_lower_arm_expression S bQ room a t uH tH tfit (periods u uH)
  have zero : coincidentArmDifference S a t.val u = 0 := by
    rcases lt_or_eq_of_le nonneg with positive | axis
    · exact off_subgroup_positive_reach_lower_arm_zero S headF headRF bQ dvd room short growth
        HL Lb a t a0 ha out uH positive tH tfit (periods u uH)
    · exact off_subgroup_zero_reach_lower_arm_zero S headF headRF bQ dvd room short growth
        HL Lb a t a0 ha out uH axis tH tfit (periods u uH)
  exact expr.symm.trans zero

/-- The true differentiated row with only its unpaid negative-reach physical
coefficients retained. No period at grade H is assumed. -/
theorem off_subgroup_row_negative_residual {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b)
    (a0 : a ≠ 0) (ha : a ∈ Slab.H b L) (delay : H ≤ delayAt Fu a)
    (tOutside : t ∉ Slab.H b L) (tH : H < t.val) (tfit : H + t.val < b)
    (targetFit : H ≤ c + (a + t).val) :
    anchoredCoincidentArrival h b c a a * (Fu H (a + t) - Fu H t) +
      (Fu H a + Fu H t) * anchoredCoincidentArrival h b c a (a + t) +
      (∑ u ∈ (range H).filter (fun u => c + u < H),
        ((coincidentShiftedProfile Fu H u (t + H - u) -
            coincidentShiftedProfile Fu H u t) * offSubgroupFirstWeight S a t u +
          coincidentShiftedProfile Fu H u t * offSubgroupSecondWeight S a t u)) = 0 := by
  have out : a + t ≠ 0 := by
    intro eq
    have mem : t ∈ Slab.H b L := by
      have zeroMem : a + t ∈ Slab.H b L := by rw [eq]; exact (Slab.H b L).zero_mem
      have hmem := (Slab.H b L).sub_mem zeroMem ha
      simpa only [add_sub_cancel_left] using hmem
    exact tOutside mem
  have row := off_subgroup_actual_shifted_row S H0 headF headRF bQ dvd room short growth
    HL Lb a t a0 ha delay tOutside tH tfit targetFit
  rw [off_subgroup_lower_residual_negative S headF headRF bQ dvd room short growth
    HL Lb a t a0 ha out tH tfit delay] at row
  exact row

/-- Every actual representative in a fully fitted middle off-subgroup coset
satisfies the row with its exact negative-reach remainder. -/
theorem off_subgroup_middle_coset_negative_rows {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (_Hc : c < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b)
    (a0 : a ≠ 0) (ha : a ∈ Slab.H b L) (delay : H ≤ delayAt Fu a)
    (tOutside : t ∉ Slab.H b L)
    (middleLo : H < t.val % L) (middleHi : t.val % L + H < L) :
    ∀ r : ZMod b, r - t ∈ Slab.H b L →
      anchoredCoincidentArrival h b c a a * (Fu H (a + r) - Fu H r) +
        (Fu H a + Fu H r) * anchoredCoincidentArrival h b c a (a + r) +
        (∑ u ∈ (range H).filter (fun u => c + u < H),
          ((coincidentShiftedProfile Fu H u (r + H - u) -
              coincidentShiftedProfile Fu H u r) * offSubgroupFirstWeight S a r u +
            coincidentShiftedProfile Fu H u r * offSubgroupSecondWeight S a r u)) = 0 := by
  intro r same
  have fit := coincident_middle_coset_fits H0 HL Lb t r middleLo middleHi same
  have targetSame : (a + r) - t ∈ Slab.H b L := by
    have sum := (Slab.H b L).add_mem ha same
    convert sum using 1
    abel
  have targetFit := coincident_middle_coset_fits H0 HL Lb t (a + r)
    middleLo middleHi targetSame
  have outside : r ∉ Slab.H b L := by
    intro member
    have result := (Slab.H b L).sub_mem member same
    apply tOutside
    simpa only [sub_sub_cancel] using result
  exact off_subgroup_row_negative_residual S H0 headF headRF bQ dvd room short growth
    HL Lb a r a0 ha delay outside fit.1 fit.2 (by omega)

end SkewExistenceAyb.Offsets
