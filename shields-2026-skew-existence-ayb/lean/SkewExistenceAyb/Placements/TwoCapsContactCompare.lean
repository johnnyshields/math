/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsContact

/-! # Fixed-arm blocks at terminal contact

Work inside the actual matched item, including its true closing. Above the
measured reach, inherited proper rows make the exact local-block rectangle
common; this is not an identification of a terminal column by periodicity.
-/

namespace SkewExistenceAyb.Placements.TwoCapsContactCompare

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words

/-- The intrinsic block consumed by the local-block formula is common above
the reach, by the actual matched item's inherited proper rows. -/
theorem intrinsic_upper_block {F G D D' : Diagram} {N A L e x y : ℕ}
    {h : Coequal F G N} (M : Matched (D := D) (D' := D') h A L)
    (reach : h.ReachLE e) (fit : x+y+e < L) :
    ∀ p ≤ x, ∀ q ≤ y, ent M.coequal.xM p q = 0 := by
  intro p hp q hq
  exact M.reach_interior reach p q (by omega) (by omega) (by omega)

/-- Opening fixed arm: if its actual endpoints fit a matched item and its
length exceeds the reach, the required common block and both low-factor bounds
follow. The item retains its real right cut. -/
theorem opening_fixed_above_reach {F G D D' : Diagram}
    {N A L e q T v : ℕ} {h : Coequal F G N}
    (M : Matched (D := D) (D' := D') h A L) (reach : h.ReachLE e)
    (nonnegative : T+v ≤ q) (left : A ≤ q-T-v) (right : q ≤ A+L)
    (above : e < T+v) :
    IsCut F (A+L) ∧ IsCut G (A+L) ∧
      ent (cM h.right h.span_right) (q-T-v) (N-q) =
        ent (cM h.left h.span_left) (q-T-v) (N-q) := by
  have block : (q-T-v-A)+(A+L-q)+e < L := by omega
  have common := intrinsic_upper_block M reach block
  refine ⟨M.left.cut_right, M.right.cut_right, ?_⟩
  exact TwoCapsContact.opening_fixed_from_common_item M reach nonnegative left right
    (by omega) (by omega) common

/-- Closing fixed arm: the same deduction applies only if *its own* endpoints
fit an actual matched item. This condition is independent of the opening
arm's containing item and does not replace a terminal value. -/
theorem closing_fixed_above_reach {F G D D' : Diagram}
    {N A L e q T v : ℕ} {h : Coequal F G N}
    (M : Matched (D := D) (D' := D') h A L) (reach : h.ReachLE e)
    (qfit : q ≤ N) (left : A ≤ N-q) (right : N-q+T+v ≤ A+L)
    (above : e < T+v) :
    IsCut F (A+L) ∧ IsCut G (A+L) ∧
      ent (cM h.right h.span_right) (N-q) (N-(N-q+T+v)) =
        ent (cM h.left h.span_left) (N-q) (N-(N-q+T+v)) := by
  have block : (N-q-A)+(A+L-(N-q+T+v))+e < L := by omega
  have common := intrinsic_upper_block M reach block
  refine ⟨M.left.cut_right, M.right.cut_right, ?_⟩
  exact TwoCapsContact.closing_fixed_from_common_item M reach qfit left right
    (by omega) (by omega) common

/-- The two fixed entries compare simultaneously when each has its own
actual matched item and fitting interval. The two real closing cuts need not
be at the same location. -/
theorem both_fixed_above_reach {F G D₁ D₁' D₂ D₂' : Diagram}
    {N A₁ L₁ A₂ L₂ e q T v : ℕ} {h : Coequal F G N}
    (M₁ : Matched (D := D₁) (D' := D₁') h A₁ L₁)
    (M₂ : Matched (D := D₂) (D' := D₂') h A₂ L₂)
    (reach : h.ReachLE e) (qfit : q ≤ N) (nonnegative : T+v ≤ q)
    (openLeft : A₁ ≤ q-T-v) (openRight : q ≤ A₁+L₁)
    (closeLeft : A₂ ≤ N-q) (closeRight : N-q+T+v ≤ A₂+L₂)
    (above : e < T+v) :
    (IsCut F (A₁+L₁) ∧ IsCut G (A₁+L₁)) ∧
    (IsCut F (A₂+L₂) ∧ IsCut G (A₂+L₂)) ∧
    (ent (cM h.right h.span_right) (q-T-v) (N-q) =
      ent (cM h.left h.span_left) (q-T-v) (N-q)) ∧
    (ent (cM h.right h.span_right) (N-q) (N-(N-q+T+v)) =
      ent (cM h.left h.span_left) (N-q) (N-(N-q+T+v))) := by
  obtain ⟨cut₁, cut₁', op⟩ :=
    opening_fixed_above_reach M₁ reach nonnegative openLeft openRight above
  obtain ⟨cut₂, cut₂', cl⟩ :=
    closing_fixed_above_reach M₂ reach qfit closeLeft closeRight above
  exact ⟨⟨cut₁, cut₁'⟩, ⟨cut₂, cut₂'⟩, op, cl⟩

/-- At the zero-grade contact `q=T+v`, the opening fixed start is the true
axis and the closing fixed endpoint is the true terminal. Neither can be
contained in any proper matched item. -/
theorem zero_grade_has_no_proper_container {F G D D' : Diagram}
    {N A L q T v : ℕ} {h : Coequal F G N}
    (M : Matched (D := D) (D' := D') h A L)
    (qfit : q ≤ N) (zeroGrade : q = T+v) :
    ¬ A ≤ q-T-v ∧ ¬ N-q+T+v ≤ A+L := by
  have aPos := M.left.one_le
  have terminal : A+L < N := h.span_left ▸ M.left.lt_span
  constructor <;> omega

/-- At zero grade the actual global axes settle both fixed entries directly.
These are axes of the whole comparison, not an internal item's closing. -/
theorem zero_grade_actual_axes {F G : Diagram} {N q T v : ℕ} (h : Coequal F G N)
    (qfit : q ≤ N) (zeroGrade : q = T+v) :
    ent (cM h.right h.span_right) (q-T-v) (N-q) = 0 ∧
    ent (cM h.left h.span_left) (q-T-v) (N-q) = 0 ∧
    ent (cM h.right h.span_right) (N-q) (N-(N-q+T+v)) = 0 ∧
    ent (cM h.left h.span_left) (N-q) (N-(N-q+T+v)) = 0 := by
  have h0 : q-T-v = 0 := by omega
  have hN : N-(N-q+T+v) = 0 := by omega
  rw [h0, hN]
  exact ⟨ent_cM_row_zero _ _ _, ent_cM_row_zero _ _ _,
    ent_cM_col_zero _ _ _, ent_cM_col_zero _ _ _⟩

/-- On the same actual comparison, both fitted fixed entries agree whenever
their reach exceeds the parent reach. This also covers the global axes,
without claiming that an internal closing is an axis. -/
theorem both_fixed_from_parent_reach {F G : Diagram} {N e q T v : ℕ}
    {h : Coequal F G N} (reach : h.ReachLE e)
    (qfit : q ≤ N) (nonnegative : T+v ≤ q) (above : e < T+v) :
    (ent (cM h.right h.span_right) (q-T-v) (N-q) =
      ent (cM h.left h.span_left) (q-T-v) (N-q)) ∧
    (ent (cM h.right h.span_right) (N-q) (N-(N-q+T+v)) =
      ent (cM h.left h.span_left) (N-q) (N-(N-q+T+v))) := by
  have H₁ := reach.entry (i := q-T-v) (j := q) (by omega) qfit
  have H₂ := reach.entry (i := N-q) (j := N-q+T+v) (by omega) (by omega)
  rw [h.ent_xM, sub_eq_zero] at H₁ H₂
  exact ⟨H₁, H₂⟩

/-- At the verified terminal contact, for fitted fixed arms above reach, the
two actual fixed entries agree on the coequal cap comparison. The contact
reduction keeps the true closing multiplier and needs no last-column copy. -/
theorem terminal_contact_fixed_comparison
    {F G P Zs : Diagram} {N t c a : ℕ}
    (E : Layers.CapData F G P Zs N t c)
    (reach : (Layers.cap_input E).1.turn.ReachLE (c-a))
    {x s T v : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (beforeClose : x+T < t+c) (dirfit : (c-a)+s ≤ t+c)
    (landing : x+T+s+v = t+c)
    (nonnegative : T+v ≤ (c-a)+s) (above : c-a < T+v) :
    let q := (c-a)+s
    let K := (Layers.cap_input E).1.turn
    let hr := TwoCapsContact.board_reach_of_actual reach (by omega)
    let B := K.board (c-a) hr
    (B.arms x T q (x+s) (x+T) v =
      TwoCapsFixedArms.fixedTerm B (x+s) (x+T) q T v) ∧
    (ent (cM K.right K.span_right) (q-T-v) ((t+c)-q) =
      ent (cM K.left K.span_left) (q-T-v) ((t+c)-q)) ∧
    (ent (cM K.right K.span_right) ((t+c)-q) ((t+c)-((t+c)-q+T+v)) =
      ent (cM K.left K.span_left) ((t+c)-q) ((t+c)-((t+c)-q+T+v))) := by
  have arms := TwoCapsContact.actual_contact_arms E reach before inHead beforeClose dirfit landing
  have fixed := both_fixed_from_parent_reach reach dirfit nonnegative above
  exact ⟨arms, fixed.1, fixed.2⟩

/-- The fixed-entry dichotomy at a terminal contact: either the fixed intervals
clip, or both fitted fixed entries compare on the actual coequal cap.
The true contact geometry forces their reach above `c`. -/
theorem terminal_contact_dichotomy
    {F G P Zs : Diagram} {N t c a : ℕ}
    (E : Layers.CapData F G P Zs N t c)
    (reach : (Layers.cap_input E).1.turn.ReachLE (c-a))
    {x s T v : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (beforeClose : x+T < t+c) (dirfit : (c-a)+s ≤ t+c)
    (landing : x+T+s+v = t+c) :
    let q := (c-a)+s
    let K := (Layers.cap_input E).1.turn
    let hr := TwoCapsContact.board_reach_of_actual reach (by omega)
    let B := K.board (c-a) hr
    (B.arms x T q (x+s) (x+T) v =
      TwoCapsFixedArms.fixedTerm B (x+s) (x+T) q T v) ∧
    (TwoCapsFixedArms.fixedTerm B (x+s) (x+T) q T v = 0 ∨
      ((ent (cM K.right K.span_right) (q-T-v) ((t+c)-q) =
        ent (cM K.left K.span_left) (q-T-v) ((t+c)-q)) ∧
       (ent (cM K.right K.span_right) ((t+c)-q) ((t+c)-((t+c)-q+T+v)) =
        ent (cM K.left K.span_left) ((t+c)-q) ((t+c)-((t+c)-q+T+v))))) := by
  have arms := TwoCapsContact.actual_contact_arms E reach before inHead beforeClose dirfit landing
  refine ⟨arms, ?_⟩
  rcases Nat.lt_or_ge ((c-a)+s) (T+v) with neg | fit
  · left
    have clip := TwoCapsContact.contact_negative_grade_clips
      ((Layers.cap_input E).1.turn.board (c-a)
        (TwoCapsContact.board_reach_of_actual reach (by omega))) neg
    unfold TwoCapsFixedArms.fixedTerm
    rw [clip.1, clip.2, mul_zero, mul_zero, sub_self]
  · right
    have above : c-a < T+v := by omega
    exact both_fixed_from_parent_reach reach dirfit fit above

end SkewExistenceAyb.Placements.TwoCapsContactCompare
