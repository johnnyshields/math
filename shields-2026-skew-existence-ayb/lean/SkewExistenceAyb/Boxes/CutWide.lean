/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.CutChart
import SkewExistenceAyb.Reach.FullStep

/-!
# Items wider than the period in `lem:two-cuts`

* `Heading.cuts_everywhere`: the hypotheses of `two_cuts_of_largeZero` put a cut of the first
  word in every window of length `b`.  So no item is wider than `b` under them: `ColumnsFree` on
  both headings is **false** on a word with a wider item, and `two_cuts_of_largeZero` does not
  reach beyond `two_cuts_of_cuts`.
* `lower_alignment`: on the lower comparison, `lem:proper-alignment` holds at `d = b`, `e = 0`:
  a positive item of the first word wider than `b + c` starts on the grid, has length `c` modulo
  `b` and at least `2 b + c`, and both its gauges are one through order `b - 1`.  This needs only
  the measured lists (`LowerFacts`).

The measured lists of the child comparisons are in `Boxes.child_facts`; the arguments of the lemma
inside the child domains are **not** formalized.
-/

namespace SkewExistenceAyb.Boxes

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements
open PowerSeries (coeff)

variable {F G : Diagram} {N b c A C : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- **The hypotheses on both headings exclude items wider than `b`.** -/
theorem Heading.cuts_everywhere (H : Heading h hreach b c A C B)
    (free' : ColumnsFree (h.rot.board 0 (reach_rot hreach)) b c) :
    ∀ x, x + b ≤ N → ∃ k, x ≤ k ∧ k < x + b ∧ heightB F k = 1 := by
  intro x xb
  have b0 := H.b_pos
  have cb := H.cb
  have Z := H.openZero (H.turned free')
  obtain ⟨i, i1, i2⟩ : ∃ i, x ≤ i * b + c ∧ i * b + c < x + b := by
    rcases le_or_gt x c with p | p
    · exact ⟨0, by omega, by omega⟩
    refine ⟨(x - c + b - 1) / b, ?_, ?_⟩
    · have := Nat.lt_div_mul_add (a := x - c + b - 1) b0
      omega
    · have := Nat.div_mul_le_self (x - c + b - 1) b
      omega
  exact ⟨i * b + c, i1, i2, H.closing_cut Z (by omega)⟩

/-! ## Proper alignment on the lower comparison -/

/-- The list of grade `u` as a function of the residue, read at one representative. -/
noncomputable def lowerList (Bd : Board HField) (b : ℕ) (B : ZMod b → HField) (u : ℕ)
    (z : ZMod b) : HField :=
  if u = 0 then B z else Bd.arm u (z.val + b)

theorem lower_leading (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (least : ∀ p, Periodic B p → p = 0) : LeadingCycle h 0 b c b B := by
  have b0 : 0 < b := by omega
  refine
    { reach := fun i j _ _ ij => hreach i j (by omega)
      lt_step := b0
      step_dvd := dvd_rfl
      pos := b0
      span_eq := L.span
      values := fun i i1 iN ex => ?_
      blank := fun k k1 k0 => by omega
      odd := fun x => by rw [Nat.cast_zero, sub_zero]; exact L.odd x
      least := fun t ht => least t ht }
  have d := L.diag i (by omega) (show i < N by omega) (fun c0 => fun h => ex ⟨c0, h⟩)
  unfold Board.arm armF at d
  change (if i + 0 ≤ N + 0 then SkewExistenceAyb.ent h.xM i (N + 0 - 0 - i) else 0) = _ at d
  rwa [ite_eq_left (by omega), show N + 0 - 0 - i = N - i by omega] at d

theorem lower_lists (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (N2 : 2 * b ≤ N) : FullLists h 0 b c (lowerList (h.board 0 hreach) b B) := by
  have b0 : 0 < b := by omega
  have : NeZero b := ⟨b0.ne'⟩
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  intro u ub i i1 ui iN _ ex
  rw [Nat.add_zero] at ui iN ⊢
  change SkewExistenceAyb.ent h.xM i (N - (i - u)) = _
  rw [← arm_eq_ent (h := h) (hreach := hreach) ui.le (by omega)]
  unfold lowerList
  rcases Nat.eq_zero_or_pos u with u0 | u0
  · rw [ite_eq_left u0, u0]
    refine L.diag i (by omega) (show i < N by omega) fun c0 d => ex ?_
    exact ⟨by rw [c0, u0]; simp, (ZMod.natCast_eq_zero_iff i b).2 d⟩
  rw [ite_eq_right u0.ne']
  set z : ZMod b := (i : ZMod b) with hz
  set r := z.val + b with hr
  have zb : z.val < b := ZMod.val_lt z
  have rz : (r : ZMod b) = z := by
    rw [hr, Nat.cast_add, self, add_zero, ZMod.natCast_zmod_val]
  have exc : ∀ n : ℕ, (n : ZMod b) = z → 0 < c → u = b - c → ¬b ∣ n := by
    intro n nz c0 uc d
    refine ex ⟨?_, ?_⟩
    · rw [Nat.cast_zero, sub_zero, uc, Nat.cast_sub cb.le, self]; ring
    · rw [← nz]
      exact (ZMod.natCast_eq_zero_iff n b).2 d
  -- both positions are lifts of the smaller one
  have lift : ∀ p q : ℕ, (p : ZMod b) = z → (q : ZMod b) = z → u ≤ p → p ≤ q → q ≤ N →
      (h.board 0 hreach).arm u q = (h.board 0 hreach).arm u p := by
    intro p q pz qz up pq qN
    obtain ⟨k, hk⟩ : b ∣ q - p := by
      refine (ZMod.natCast_eq_zero_iff _ b).1 ?_
      rw [Nat.cast_sub pq, pz, qz, sub_self]
    have e : q = p + k * b := by rw [mul_comm]; omega
    rw [e]
    exact arm_period L u0 ub up (exc p pz) k (by rw [← e]; exact qN)
  have rN : r ≤ N := by omega
  rcases le_total i r with le | le
  · exact (lift i r hz.symm rz (by omega) le rN).symm
  · exact lift r i rz hz.symm (by omega) le (by omega)

/-- **`lem:proper-alignment` on the lower comparison**, at `d = b`. -/
theorem lower_alignment (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (N2 : 2 * b ≤ N) (least : ∀ p, Periodic B p → p = 0) {a l : ℕ} {D : Diagram}
    (hD : ItemOf F a l D) (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l))
    (wide : b + c < l) :
    b ∣ a ∧ (l : ZMod b) = c ∧ 2 * b + c ≤ l ∧
      (∀ s, 0 < s → s < b → coeff s (hD.nu h.left) = 0) ∧
      ∀ s, 0 < s → s < b → coeff s (hD.mu h.left) = 0 :=
  LeadingCycle.proper_alignment_full (lower_leading L cb least) (lower_lists L cb N2) hD hpos
    wide

end SkewExistenceAyb.Boxes
