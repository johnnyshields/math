/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.Joint

/-!
# The grades from `d` to below `d + a` at equal totals (`subsec:tied-first`)

* `UpperData`: the inputs of the induction below `d` and the rows used from the grade `d` on.
* `UpperData.grid_at_d`: **the grid at `d`**: a nonzero entry of grade `d` has both exponents on
  `d`.
* `UpperData.upper`: at every grade `d < s < d + a` the comparison is supported on the two caps
  and the list of the new component has the step `d` (**`eq:tied-regular`**).
* `upperData_witness`: the inputs are satisfiable with nonzero leading lists.
-/

namespace SkewExistenceAyb.FirstGrid

open Finset SkewExistenceAyb.Offsets

variable {K : Type*} [Field K]

/-- The inputs from the grade `d` on: the whole rows below the lag, the rows strictly between `d`
and `2 d` at the grades `d ≤ s < d + a`, and the normalization there. -/
structure UpperData (d n a e N M P : ℕ) (X Y : ℕ → ℕ → K) (F : ZMod d → K) (B : ℤ → K) : Prop
    extends TiedData d n a e N M P X Y F B where
  below : ∀ x q, x < d → Y x q = 0
  high : ∀ s x q, d ≤ s → s < d + a → d < x → x < 2 * d → x + q = n + s → Y x q = 0
  norm_high : ∀ s, d < s → s < d + a → Y (n - d) (d + s) = 0

omit [Field K] in
/-- The step `d` of the list of grade `h`, iterated `m` times off the grid. -/
theorem iterate_step [Zero K] {d n a h : ℕ} {X : ℕ → ℕ → K}
    (reg : ∀ j, ¬d ∣ n + a - j → ¬d ∣ j + h → j + d + h ≤ n + a →
      X (n + a - j) (j + h) = X (n + a - (j + d)) (j + d + h))
    (m j : ℕ) (off : ¬d ∣ n + a - j) (partner : ¬d ∣ j + h) (room : j + m * d + h ≤ n + a) :
    X (n + a - j) (j + h) = X (n + a - (j + m * d)) (j + m * d + h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_mul, Nat.one_mul] at room
    have dm : d ∣ m * d := dvd_mul_left d m
    have st := reg (j + m * d) (fun c => by
        refine off ?_
        have := dvd_add c dm
        rwa [show n + a - (j + m * d) + m * d = n + a - j by omega] at this)
      (fun c => by
        rw [Nat.add_right_comm] at c
        exact partner ((Nat.dvd_add_left dm).1 c))
      (by omega)
    rw [ih (by omega), st, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]

namespace UpperData

variable {d n a e N M P : ℕ} {X Y : ℕ → ℕ → K} {F : ZMod d → K} {B : ℤ → K}

/-- The support at the grades strictly between `d` and `s`. -/
private def Caps (d n a : ℕ) (Y : ℕ → ℕ → K) (s : ℕ) : Prop :=
  ∀ g, d < g → g < s → g < d + a → ∀ x q, x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d

private theorem rows_low (D : UpperData d n a e N M P X Y F B) {s : ℕ} :
    ∀ x q, x < d → x + q = n + s → Y x q = 0 := fun x q c _ => D.below x q c

private theorem rows_all (D : UpperData d n a e N M P X Y F B) {s : ℕ} (ds : d ≤ s)
    (sd : s < d + a) : ∀ x q, x + a ≤ d + s → x ≠ d → x + q = n + s → Y x q = 0 :=
  fun x q xa xne sum => by
    have := D.a_lt
    rcases Nat.lt_or_ge x d with c | c
    · exact D.below x q c
    · exact D.high s x q ds sd (by omega) (by omega) sum

/-- The inputs of the vanishing lemmas at a grade `d ≤ s < d + a`. -/
private theorem lower [NeZero d] [NeZero (2 : K)] (D : UpperData d n a e N M P X Y F B) {s : ℕ}
    (ds : d ≤ s) (sd : s < d + a) (ih : Caps d n a Y s)
    (grid : d < s → ∀ x q, x + q = n + d → Y x q ≠ 0 → d ∣ x ∧ d ∣ q) :
    LowerGrades d n a N s X Y := by
  have := D.a_lt
  have := D.a_pos
  have := D.toTiedData.M4
  have st : ∀ g, 0 < g → g < d → Settled d n a M X Y g := fun g g0 gd =>
    D.toTiedData.settled g0 gd
  refine ⟨D.toSiteArrays, D.lead, fun g v g0 gs off ne => ?_, fun h h0 hs u du uA ow => ?_⟩
  · unfold lift zEntry at ne
    split_ifs at ne with c
    swap
    · exact absurd rfl ne
    rw [Int.toNat_natCast] at ne
    have sum : ((n : ℤ) + g - v).toNat + v = n + g := by omega
    rcases lt_trichotomy g d with gd | rfl | gd
    · obtain ⟨ag, c' | c'⟩ := (st g g0 gd).support _ v sum ne
      · exact ⟨ag, by omega⟩
      · exact absurd (c' ▸ dvd_rfl) off
    · exact absurd (grid gs _ v sum ne).2 off
    · rcases ih g gd gs (by omega) _ v sum ne with c' | c'
      · exact ⟨by omega, by omega⟩
      · exact absurd (c' ▸ dvd_rfl) off
  have hd : h < d := by omega
  by_cases du' : d ∣ u
  swap
  · have r := (st h h0 hd).regular (n + a - u)
      (by rwa [show n + a - (n + a - u) = u by omega])
      (by
        intro c
        refine ow ?_
        rw [show n + a + d + h - u = (n + a - u + h) + d by omega]
        exact dvd_add c dvd_rfl)
      (by omega)
    rw [show n + a - (n + a - u) = u by omega,
      show n + a - (n + a - u + d) = u - d by omega] at r
    rw [show n + a + h - (u - d) = n + a - u + d + h by omega,
      show n + a + h - u = n + a - u + h by omega]
    exact r.symm
  -- a grid site: the singular case at the grade `h + a`
  have un : u ≤ n := by
    by_contra c
    have q := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub du' D.d_n) (by omega : u - n < d)
    omega
  obtain ⟨i, hi⟩ : d ∣ n - u := Nat.dvd_sub D.d_n du'
  rw [Nat.mul_comm] at hi
  have iM : i + 1 < M := by
    by_contra c
    have := Nat.mul_le_mul_right d (show M ≤ i + 1 by omega)
    have := D.grid
    rw [Nat.add_mul, Nat.one_mul] at *
    omega
  have sing : ∀ k < M, X (n - k * d) (a + k * d + h) = X n (a + h) := by
    intro k kM
    rcases lt_trichotomy (h + a) d with c | c | c
    · exact (st (h + a) (by omega) c).singular h h0 rfl k kM
    · refine absurd ?_ ow
      have h2 : d ∣ n + a + d + h := by
        rw [show n + a + d + h = n + d + d by omega]
        exact dvd_add (dvd_add D.d_n dvd_rfl) dvd_rfl
      exact Nat.dvd_sub h2 du'
    · have T : SiteArrays.TiedArrays d n a h N X Y := by
        refine ⟨D.toSiteArrays, hd, fun q => ?_, D.X_below, D.lead,
          fun x y g g0 gv sum ne => (st g g0 (by omega)).support x y sum ne,
          fun x y sum ne => ih (h + a) c hs (by omega) x y (by omega) ne⟩
        have m := Nat.dvd_sub q (dvd_rfl : d ∣ d)
        have := Nat.eq_zero_of_dvd_of_lt m (by omega : a + h - d < d)
        omega
      exact SiteArrays.tied_singular T D.grid D.three D.P_M D.P_lt D.sample D.odd D.periodic
        D.first D.active kM
  have e1 := sing i (by omega)
  have e2 := sing (i + 1) iM
  rw [show n - i * d = u by omega, show a + i * d + h = n + a + h - u by omega] at e1
  rw [Nat.add_mul, Nat.one_mul, show n - (i * d + d) = u - d by omega,
    show a + (i * d + d) + h = n + a + h - (u - d) by omega] at e2
  rw [e1, e2]

/-- **The grid at `d`.** -/
theorem grid_at_d [NeZero d] [NeZero (2 : K)] (D : UpperData d n a e N M P X Y F B) {x q : ℕ}
    (sum : x + q = n + d) (ne : Y x q ≠ 0) : d ∣ x ∧ d ∣ q := by
  have := D.a_pos
  have := D.a_lt
  have d0 : 0 < d := by omega
  have L := D.lower (s := d) le_rfl (by omega) (fun g dg gd => by omega) (fun c => by omega)
  have total : d ∣ x + q := sum ▸ dvd_add D.d_n dvd_rfl
  by_cases dx : d ∣ x
  · exact ⟨dx, (Nat.dvd_add_right dx).1 total⟩
  refine absurd (D.toTiedData.off_off d0 (by omega) L D.rows_low (D.rows_all le_rfl (by omega))
    sum dx fun dq => dx ((Nat.dvd_add_left dq).1 total)) ne

/-- **The grades `d < s < d + a`**: support on the caps, and `eq:tied-regular`. -/
theorem upper [NeZero d] [NeZero (2 : K)] (D : UpperData d n a e N M P X Y F B) {s : ℕ}
    (ds : d < s) (sd : s < d + a) :
    (∀ x q, x + q = n + s → Y x q ≠ 0 → x = d ∨ q = d) ∧
      ∀ j, ¬d ∣ n + a - j → ¬d ∣ j + s → j + d + s ≤ n + a →
        X (n + a - j) (j + s) = X (n + a - (j + d)) (j + d + s) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  have := D.a_pos
  have := D.a_lt
  have := D.toTiedData.M4
  have := D.fit
  have d0 : 0 < d := by omega
  have s0 : 0 < s := by omega
  have caps : Caps d n a Y s := fun g dg gs ga => (ih g gs dg ga).1
  have L := D.lower ds.le sd caps fun _ x q sum ne => D.grid_at_d sum ne
  have st : ∀ g, 0 < g → g < d → Settled d n a M X Y g := fun g g0 gd =>
    D.toTiedData.settled g0 gd
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have ns : ¬d ∣ s := fun c => by
    have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub c (dvd_rfl : d ∣ d)) (by omega : s - d < d)
    omega
  have offoff : ∀ x q, x + q = n + s → ¬d ∣ x → ¬d ∣ q → Y x q = 0 := fun x q sum ox oq =>
    D.toTiedData.off_off s0 sd L D.rows_low (D.rows_all ds.le sd) sum ox oq
  -- the anchor leg carries nothing at the lower grades
  have anchorTerm : ∀ g, 0 < g → g < s → ∀ v w, ¬d ∣ v → ¬d ∣ w → v ≤ n + a → w ≤ n + a →
      n - d + v + w = n + (n + a) + s →
      lift Y n g (n - d) * (X v (n + a + s - g - v) + X w (n + a + s - g - w)) = 0 := by
    intro g g0 gs v w ov ow vA wA sum
    have val : lift Y n g (n - d) = Y (d + g) (n - d) := by
      unfold lift zEntry
      rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
        show ((n : ℤ) + g - (n - d : ℕ)).toNat = d + g by omega]
    have zero : g ≠ d → Y (d + g) (n - d) = 0 := by
      intro gd
      by_contra ne
      rcases lt_or_gt_of_ne gd with c | c
      · obtain ⟨-, q | q⟩ := (st g g0 c).support (d + g) (n - d) (by omega) ne <;> omega
      · rcases caps g c gs (by omega) (d + g) (n - d) (by omega) ne with q | q <;> omega
    rcases eq_or_ne g d with rfl | gd
    swap
    · rw [val, zero gd, zero_mul]
    -- the order-`d` term acts by `2 d` on the list of grade `s - d`
    refine mul_eq_zero_of_right _ ?_
    set b := s - g with hb
    set j := n + a - v with hj
    have b0 : 0 < b := by omega
    have bd : b < g := by omega
    have oj : ¬g ∣ n + a - j := by rwa [show n + a - j = v by omega]
    have opart : ¬g ∣ j + b := fun c => by
      refine ow ?_
      rw [show w = j + b + g + g by omega]
      exact dvd_add (dvd_add c dvd_rfl) dvd_rfl
    have two := iterate_step (h := b) (st b b0 bd).regular 2 j oj opart (by omega)
    have e1 : X v (n + a + s - g - v) = X (n + a - j) (j + b) := by
      rw [show n + a - j = v by omega, show n + a + s - g - v = j + b by omega]
    have e2 : X w (n + a + s - g - w) = -X (n + a - (j + 2 * g)) (j + 2 * g + b) := by
      rw [D.X_skew, show n + a + s - g - w = n + a - (j + 2 * g) by omega,
        show w = j + 2 * g + b by omega]
    rw [e1, e2, two, add_neg_cancel]
  have reg : ∀ j, ¬d ∣ n + a - j → ¬d ∣ j + s → j + d + s ≤ n + a →
      X (n + a - j) (j + s) = X (n + a - (j + d)) (j + d + s) := fun j oj partner room =>
    D.toTiedData.step_off s0 L offoff (D.norm_high s ds sd) anchorTerm oj partner room
  refine ⟨?_, reg⟩
  -- a grid exponent other than `d` carries nothing
  have zero : ∀ I : ℕ, d ∣ I → I ≠ d → I ≤ n + s → Y I (n + s - I) = 0 := by
    intro I dI Id Is
    rcases Nat.lt_or_ge n I with nI | In
    · have le : d ≤ I - n := Nat.le_of_dvd (by omega) (Nat.dvd_sub dI D.d_n)
      rw [D.Y_skew, D.below _ I (by omega), neg_zero]
    rcases Nat.eq_zero_or_pos I with c | c
    · exact D.below I _ (by omega)
    have d2 : 2 * d ≤ I := by
      obtain ⟨m, rfl⟩ := dI
      have m2 : 2 ≤ m := by
        by_contra q
        rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · omega
        · exact Id (Nat.mul_one d)
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left d m2
    have row : Y s n = 0 := D.high s s n ds.le sd ds (by omega) (by omega)
    rcases In.lt_or_eq with lt | rfl
    swap
    · rw [show I + s - I = s by omega, D.Y_skew, row, neg_zero]
    by_cases act : X I (n - I) = 0
    swap
    · exact D.toTiedData.old_active (by omega) (by omega) ns row
        (fun g g0 gs => (st g g0 (by omega)).support) dI (by omega) (by omega) lt act
    have v := L.grid_vanish s0 D.X_below D.cycle D.values
      (fun c => ns ((ZMod.natCast_eq_zero_iff _ _).1 c)) (Or.inl fun c => by
        have e1 : (s : ZMod d) = ((s - d : ℕ) : ZMod d) := by
          rw [Nat.cast_sub ds.le, ZMod.natCast_self, sub_zero]
        rw [e1, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt D.a_lt] at c
        omega)
      (fun i i0 room iA r1 r2 => by
        rcases Nat.lt_or_ge (n + s) (n + a - i) with c' | c'
        · unfold lift zEntry
          rw [ite_eq_right (by omega)]
        have oq : ¬d ∣ n + a - i := fun c => by
          have := (ZMod.natCast_eq_zero_iff _ _).2 c
          rw [Nat.cast_sub iA, Nat.cast_add, n0, zero_add, sub_eq_zero] at this
          exact r1 this.symm
        have ox : ¬d ∣ n + s - (n + a - i) := fun c => by
          have := (ZMod.natCast_eq_zero_iff _ _).2 c
          rw [Nat.cast_sub c', Nat.cast_sub iA, Nat.cast_add, Nat.cast_add, n0] at this
          exact r2 (by linear_combination this)
        have v := offoff (n + s - (n + a - i)) (n + a - i) (by omega) ox oq
        unfold lift zEntry
        rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
          show ((n : ℤ) + s - (n + a - i : ℕ)).toNat = n + s - (n + a - i) by omega, v])
      dI In (by omega) act
      (fun g g0 gs v w ov ow vA wA sum => by
        have val : lift Y n g I = Y (n + g - I) I := by
          unfold lift zEntry
          rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
            show ((n : ℤ) + g - I).toNat = n + g - I by omega]
        have cap : g ≠ d → g < d + a → (n + g - I = d ∨ I = d) → False := by
          intro gd ga h
          rcases h with h | h
          swap
          · exact Id h
          have h1 : d ∣ g := by
            have : d ∣ n + g := by
              rw [show n + g = I + d by omega]
              exact dvd_add dI dvd_rfl
            exact (Nat.dvd_add_right D.d_n).1 this
          obtain ⟨m, hm⟩ := h1
          have m2 : m < 2 := by
            by_contra q
            have := Nat.mul_le_mul_left d (show 2 ≤ m by omega)
            omega
          rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
          · omega
          · exact gd (by rw [hm, Nat.mul_one])
        rcases lt_trichotomy g d with gd | rfl | gd
        · refine mul_eq_zero_of_left ?_ _
          rw [val]
          by_contra ne
          obtain ⟨-, h⟩ := (st g g0 gd).support (n + g - I) I (by omega) ne
          exact cap (by omega) (by omega) h
        swap
        · refine mul_eq_zero_of_left ?_ _
          rw [val]
          by_contra ne
          exact cap (by omega) (by omega) (caps g gd gs (by omega) (n + g - I) I (by omega) ne)
        -- the grade `d` cancels on the two private legs
        refine mul_eq_zero_of_right _ ?_
        set b := s - g with hb
        set j := n + a - v with hj
        have b0 : 0 < b := by omega
        have bd : b < g := by omega
        obtain ⟨m, hm⟩ : g ∣ n - I + g := dvd_add (Nat.dvd_sub D.d_n dI) dvd_rfl
        rw [Nat.mul_comm] at hm
        have oj : ¬g ∣ n + a - j := by rwa [show n + a - j = v by omega]
        have opart : ¬g ∣ j + b := fun c => by
          refine ow ?_
          rw [show w = (j + b) + (n - I + g) by omega]
          exact dvd_add c (dvd_add (Nat.dvd_sub D.d_n dI) dvd_rfl)
        have it := iterate_step (h := b) (st b b0 bd).regular m j oj opart (by omega)
        have e1 : X v (n + a + s - g - v) = X (n + a - j) (j + b) := by
          rw [show n + a - j = v by omega, show n + a + s - g - v = j + b by omega]
        have e2 : X w (n + a + s - g - w) = -X (n + a - (j + m * g)) (j + m * g + b) := by
          rw [D.X_skew, show n + a + s - g - w = n + a - (j + m * g) by omega,
            show w = j + m * g + b by omega]
        rw [e1, e2, it, add_neg_cancel])
      (fun j j0 jd r1 r2 => by
        have jA : j ≤ n + a := by omega
        have oj : ¬d ∣ n + a - j := fun c => by
          have := (ZMod.natCast_eq_zero_iff _ _).2 c
          rw [Nat.cast_sub jA, Nat.cast_add, n0, zero_add, sub_eq_zero] at this
          exact r1 this.symm
        have opart : ¬d ∣ j + s := fun c => by
          have := (ZMod.natCast_eq_zero_iff _ _).2 c
          rw [Nat.cast_add] at this
          exact r2 (by linear_combination this)
        obtain ⟨m, hm⟩ : d ∣ n - I := Nat.dvd_sub D.d_n dI
        rw [Nat.mul_comm] at hm
        have it := iterate_step (h := s) reg m j oj opart (by omega)
        rwa [show n + a - (j + m * d) = I + a - j by omega,
          show j + m * d + s = n + s + j - I by omega] at it)
    unfold lift zEntry at v
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + s - I).toNat = n + s - I by omega] at v
    rw [D.Y_skew, v, neg_zero]
  intro x q sum ne
  by_contra none
  rw [not_or] at none
  by_cases dx : d ∣ x
  · refine ne ?_
    have := zero x dx none.1 (by omega)
    rwa [show n + s - x = q by omega] at this
  by_cases dq : d ∣ q
  · refine ne ?_
    have := zero q dq none.2 (by omega)
    rw [show n + s - q = x by omega] at this
    rw [D.Y_skew, this, neg_zero]
  exact ne (offoff x q sum dx dq)

end UpperData

/-- **The inputs are satisfiable** with nonzero leading lists; here `a = 2`, so the grade `6`
lies in the range `d < s < d + a`. -/
theorem upperData_witness : ∃ (X Y : ℕ → ℕ → ℚ) (F : ZMod 5 → ℚ) (B : ℤ → ℚ),
    UpperData 5 30 2 2 32 6 3 X Y F B ∧ X 29 3 ≠ 0 ∧ Y 5 25 ≠ 0 := by
  obtain ⟨X, Y, F, B, D, hX, hY, low, off⟩ := tiedData_witness_rows
  exact ⟨X, Y, F, B, ⟨D, low, fun s x q ds _ _ _ sum => off x q (by omega),
    fun s ds _ => off _ _ (by omega)⟩, hX, hY⟩

end SkewExistenceAyb.FirstGrid
