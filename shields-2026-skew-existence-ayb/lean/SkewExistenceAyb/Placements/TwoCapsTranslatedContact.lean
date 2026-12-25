/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsContactCompare

/-! # Two actual translated terminal contacts

Both placements are read on their own cap, with their own true terminal and
before-cut. Only explicit measured profile positions are compared; no global
word or terminal-column equality is assumed.
-/

namespace SkewExistenceAyb.Placements.TwoCapsTranslatedContact

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words

/-- The actual `v`-arm at a valid positive row is the measured cap profile.
The exceptional grid is explicitly excluded. -/
theorem measured_arm {F G : Diagram} {N t b c d a : ℕ} {h : Coequal F G N}
    (f : ℕ → ZMod b → HField) (C : CapLists h t b c d a f)
    (hr : ∀ i j, i+j+(c-a) < N → ent h.turn.xM i j = 0)
    {i v : ℕ} (hv : v < b) (hi : 0 < i) (window : i < t+b)
    (low : v ≤ i+(c-a)) (fit : i+(c-a) ≤ N+v)
    (safe : ¬(v = b-a ∧ b ∣ i)) (row : i ≤ N) :
    (h.turn.board (c-a) hr).arm v i = f v i := by
  change armF (ent h.turn.xM) N (c-a) v i = f v i
  rw [armF, ite_eq_left (by omega)]
  rw [show N+v-(c-a)-i = N-(i+(c-a)-v) by omega]
  exact C.lists v hv i hi window (by omega) fit safe row

/-- The turned word's multiplier is read from its own actual strip with the
opposite profile; the exceptional output remains excluded. -/
theorem measured_turned_arm {F G : Diagram} {N t b c d a : ℕ} {h : Coequal F G N}
    (f : ℕ → ZMod b → HField) (C : CapLists h t b c d a f)
    (hr : ∀ i j, i+j+(c-a) < N → ent h.rot.turn.xM i j = 0)
    {i v : ℕ} (hv : v < b) (hi : 0 < i) (window : i < t+b)
    (low : v ≤ i+(c-a)) (fit : i+(c-a) ≤ N+v)
    (safe : ¬(v = b-a ∧ b ∣ i)) (row : i ≤ N) :
    (h.rot.turn.board (c-a) hr).arm v i = -f v i := by
  have H := measured_arm (-f) (TwoCapsTurnedGauge.capLists_rot f C) hr
    hv hi window low fit safe row
  simpa only [Pi.neg_apply] using H

/-- Translation by a multiple of the measured pitch preserves the actual
retained-row multiplier on two separately measured caps. The exceptional
grid value is never supplied at either row. -/
theorem translated_retained_multiplier
    {F₁ G₁ P₁ Z₁ F₂ G₂ P₂ Z₂ : Diagram} {N₁ N₂ t₁ t₂ b c d a δ : ℕ}
    [NeZero b]
    (E₁ : Layers.CapData F₁ G₁ P₁ Z₁ N₁ t₁ c)
    (E₂ : Layers.CapData F₂ G₂ P₂ Z₂ N₂ t₂ c)
    (f : ℕ → ZMod b → HField)
    (C₁ : CapLists (Layers.cap_input E₁).1 t₁ b c d a f)
    (C₂ : CapLists (Layers.cap_input E₂).1 t₂ b c d a f)
    (r₁ : (Layers.cap_input E₁).1.turn.ReachLE (c-a))
    (r₂ : (Layers.cap_input E₂).1.turn.ReachLE (c-a))
    (stop : t₂ = t₁+δ) (step : b ∣ δ)
    {x s v : ℕ} (before : x+s < t₁) (positive : 0 < x+s)
    (grade : v < b) (low : v ≤ x+s+(c-a))
    (safe : ¬ (v = b-a ∧ b ∣ x+s)) :
    let R₁ := TwoCapsContact.board_reach_of_actual r₁ (by omega)
    let R₂ := TwoCapsContact.board_reach_of_actual r₂ (by omega)
    let B₁ := (Layers.cap_input E₁).1.turn.board (c-a) R₁
    let B₂ := (Layers.cap_input E₂).1.turn.board (c-a) R₂
    B₁.arm v (x+s) = B₂.arm v (x+δ+s) := by
  have safe₂ : ¬ (v = b-a ∧ b ∣ x+δ+s) := by
    rintro ⟨eq, div⟩
    apply safe
    refine ⟨eq, ?_⟩
    have hd : b ∣ (x+s)+δ := by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using div
    exact (Nat.dvd_add_right step).mp (by simpa only [Nat.add_comm] using hd)
  have H₁ := measured_arm f C₁ (TwoCapsContact.board_reach_of_actual r₁ (by omega))
    grade positive (by omega) low (by omega) safe (by omega)
  have H₂ := measured_arm f C₂ (TwoCapsContact.board_reach_of_actual r₂ (by omega))
    grade (by omega) (by omega) (by omega) (by omega) safe₂ (by omega)
  have castδ : (δ : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff δ b).mpr step
  dsimp only
  rw [H₁, H₂]
  simp only [Nat.cast_add, castδ, add_zero]

/-- The opening-fixed multiplier is read at the same actual low row
`s+v` on both caps, because each moved arm lands at its own true terminal.
That row is positive and strictly below `b`, hence never exceptional. -/
theorem translated_terminal_end_multiplier
    {F₁ G₁ P₁ Z₁ F₂ G₂ P₂ Z₂ : Diagram} {N₁ N₂ t₁ t₂ b c d a δ : ℕ}
    [NeZero b]
    (E₁ : Layers.CapData F₁ G₁ P₁ Z₁ N₁ t₁ c)
    (E₂ : Layers.CapData F₂ G₂ P₂ Z₂ N₂ t₂ c)
    (f : ℕ → ZMod b → HField)
    (C₁ : CapLists (Layers.cap_input E₁).1 t₁ b c d a f)
    (C₂ : CapLists (Layers.cap_input E₂).1 t₂ b c d a f)
    (r₁ : (Layers.cap_input E₁).1.turn.ReachLE (c-a))
    (r₂ : (Layers.cap_input E₂).1.turn.ReachLE (c-a))
    (stop : t₂ = t₁+δ) {x s T v : ℕ}
    (inHead : t₁ ≤ x+T) (beforeClose : x+T < t₁+c)
    (landing : x+T+s+v = t₁+c) (grade : v < b) :
    let R₁ := TwoCapsContact.board_reach_of_actual r₁ (by omega)
    let R₂ := TwoCapsContact.board_reach_of_actual r₂ (by omega)
    let B₁ := (Layers.cap_input E₁).1.turn.board (c-a) R₁
    let B₂ := (Layers.cap_input E₂).1.turn.board (c-a) R₂
    B₁.arm v ((t₁+c)-(x+T)) = B₂.arm v ((t₂+c)-(x+δ+T)) := by
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd bpos C₁.dvd
  have cd := C₁.lt
  have room₁ := C₁.room
  have room₂ := C₂.room
  have kpos : 0 < s+v := by omega
  have kb : s+v < b := by omega
  have safe : ¬ (v = b-a ∧ b ∣ s+v) := by
    rintro ⟨_, h⟩
    have := Nat.le_of_dvd kpos h
    omega
  have H₁ := measured_arm f C₁ (TwoCapsContact.board_reach_of_actual r₁ (by omega))
    (i := s+v) grade kpos (by omega) (by omega) (by omega) safe (by omega)
  have H₂ := measured_arm f C₂ (TwoCapsContact.board_reach_of_actual r₂ (by omega))
    (i := s+v) grade kpos (by omega) (by omega) (by omega) safe (by omega)
  dsimp only
  rw [show t₁+c-(x+T) = s+v by omega,
    show t₂+c-(x+δ+T) = s+v by omega, H₁, H₂]

/-- The precise residual relation between the actual fixed entries of two
different placements. Neither field asserts equality of whole words or of a
head's closing column. -/
structure FixedEntries (B₁ B₂ : Board HField) (q T v : ℕ) : Prop where
  opening : B₁.ent ((q : ℤ)-T-v) q = B₂.ent ((q : ℤ)-T-v) q
  closing : B₁.ent ((B₁.l : ℤ)-q) ((B₁.l : ℤ)-q+T+v) =
    B₂.ent ((B₂.l : ℤ)-q) ((B₂.l : ℤ)-q+T+v)

/-- Both actual fixed entries agree automatically in the negative-grade
case, by each board's own clipping. -/
theorem fixedEntries_of_clipping (B₁ B₂ : Board HField) {q T v : ℕ}
    (negative : q < T+v) : FixedEntries B₁ B₂ q T v := by
  have h₁ := TwoCapsContact.contact_negative_grade_clips B₁ negative
  have h₂ := TwoCapsContact.contact_negative_grade_clips B₂ negative
  exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩

/-- A fitted board entry is the real individual kernel entry. -/
theorem board_entry_actual {F G : Diagram} {N e : ℕ} (h : Coequal F G N)
    (hr : ∀ i j, i+j+e < N → ent h.xM i j = 0) {i j : ℕ} (hj : j ≤ N) :
    (h.board e hr).ent i j = ent (cM h.left h.span_left) i (N-j) := by
  change cint (ent (cM h.left h.span_left)) (i : ℤ) ((N : ℤ)-j) = _
  unfold cint
  rw [ite_eq_left (by omega)]
  have col : ((N : ℤ)-j).toNat = N-j := by omega
  rw [Int.toNat_natCast, col]

/-- For nonnegative fixed grade, the missing relation consists of exactly the
two genuine kernel entries at the opening and the turned closing. -/
theorem fixedEntries_of_actual_kernels {F₁ G₁ F₂ G₂ : Diagram}
    {N₁ N₂ e q T v : ℕ} (h₁ : Coequal F₁ G₁ N₁) (h₂ : Coequal F₂ G₂ N₂)
    (r₁ : ∀ i j, i+j+e < N₁ → ent h₁.xM i j = 0)
    (r₂ : ∀ i j, i+j+e < N₂ → ent h₂.xM i j = 0)
    (q₁ : q ≤ N₁) (q₂ : q ≤ N₂) (nonnegative : T+v ≤ q)
    (opening : ent (cM h₁.left h₁.span_left) (q-T-v) (N₁-q) =
      ent (cM h₂.left h₂.span_left) (q-T-v) (N₂-q))
    (closing : ent (cM h₁.left h₁.span_left) (N₁-q) (q-T-v) =
      ent (cM h₂.left h₂.span_left) (N₂-q) (q-T-v)) :
    FixedEntries (h₁.board e r₁) (h₂.board e r₂) q T v := by
  constructor
  · have h₁' := board_entry_actual h₁ r₁ (i := q-T-v) (j := q) q₁
    have h₂' := board_entry_actual h₂ r₂ (i := q-T-v) (j := q) q₂
    have hi : ((q : ℤ)-T-v) = ((q-T-v : ℕ) : ℤ) := by omega
    simpa only [hi] using h₁'.trans (opening.trans h₂'.symm)
  · have h₁' := board_entry_actual h₁ r₁ (i := N₁-q) (j := N₁-q+T+v) (by omega)
    have h₂' := board_entry_actual h₂ r₂ (i := N₂-q) (j := N₂-q+T+v) (by omega)
    have pos₁ : ((N₁ : ℤ)-q) = ((N₁-q : ℕ) : ℤ) := by omega
    have pos₂ : ((N₂ : ℤ)-q) = ((N₂-q : ℕ) : ℤ) := by omega
    have end₁ : ((N₁ : ℤ)-q+T+v) = ((N₁-q+T+v : ℕ) : ℤ) := by omega
    have end₂ : ((N₂ : ℤ)-q+T+v) = ((N₂-q+T+v : ℕ) : ℤ) := by omega
    have rem₁ : N₁-(N₁-q+T+v) = q-T-v := by omega
    have rem₂ : N₂-(N₂-q+T+v) = q-T-v := by omega
    rw [rem₁] at h₁'
    rw [rem₂] at h₂'
    change (h₁.board e r₁).ent ((N₁ : ℤ)-q) ((N₁ : ℤ)-q+T+v) =
      (h₂.board e r₂).ent ((N₂ : ℤ)-q) ((N₂ : ℤ)-q+T+v)
    simpa only [pos₁, pos₂, end₁, end₂, Nat.cast_add] using h₁'.trans (closing.trans h₂'.symm)

/-- Transfer the two precise cross-placement fixed entries through each
coequal cap's checked same-cap comparison. Only the two specified entries of
the opposite readings must agree; no global word identity is assumed. -/
theorem fixedEntries_via_opposite_readings {F₁ G₁ F₂ G₂ : Diagram}
    {N₁ N₂ e q T v : ℕ} (h₁ : Coequal F₁ G₁ N₁) (h₂ : Coequal F₂ G₂ N₂)
    (r₁ : h₁.ReachLE e) (r₂ : h₂.ReachLE e)
    (efit₁ : e ≤ N₁) (efit₂ : e ≤ N₂)
    (q₁ : q ≤ N₁) (q₂ : q ≤ N₂) (nonnegative : T+v ≤ q) (above : e < T+v)
    (oppositeOpen : ent (cM h₁.right h₁.span_right) (q-T-v) (N₁-q) =
      ent (cM h₂.right h₂.span_right) (q-T-v) (N₂-q))
    (oppositeClose : ent (cM h₁.right h₁.span_right) (N₁-q) (q-T-v) =
      ent (cM h₂.right h₂.span_right) (N₂-q) (q-T-v)) :
    FixedEntries (h₁.board e (TwoCapsContact.board_reach_of_actual r₁ efit₁))
      (h₂.board e (TwoCapsContact.board_reach_of_actual r₂ efit₂)) q T v := by
  have same₁ := TwoCapsContactCompare.both_fixed_from_parent_reach r₁ q₁ nonnegative above
  have same₂ := TwoCapsContactCompare.both_fixed_from_parent_reach r₂ q₂ nonnegative above
  apply fixedEntries_of_actual_kernels h₁ h₂ _ _ q₁ q₂ nonnegative
  · exact same₁.1.symm.trans (oppositeOpen.trans same₂.1)
  · have c₁ := same₁.2
    have c₂ := same₂.2
    have rem₁ : N₁-(N₁-q+T+v) = q-T-v := by omega
    have rem₂ : N₂-(N₂-q+T+v) = q-T-v := by omega
    rw [rem₁] at c₁
    rw [rem₂] at c₂
    exact c₁.symm.trans (oppositeClose.trans c₂)

/-- Two genuinely distinct translates with the same direction, grade and reach
cannot both land at the same global terminal. In a same-span pair the second
placement must therefore be treated by a different contact/clipping branch. -/
theorem same_terminal_forces_no_translation {x δ T s v L : ℕ}
    (first : x+T+s+v = L) (second : x+δ+T+s+v = L) : δ = 0 := by omega

/-- A positive translate of a terminal-contact landing is clipped by the same
board; its unshifted contact entry is not replaced by a copied value. -/
theorem translated_landing_clips (B : Board HField) {x δ s T v : ℕ}
    (δpos : 0 < δ) (landing : x+T+s+v = B.l) :
    B.ent (x+δ+s) ((x+δ+T : ℕ)+s+v) = 0 := by
  unfold Board.ent cint
  rw [ite_eq_right (by omega)]

/-- At a final-head start, shifting by at least one pitch sends the input
itself beyond the cap terminal when `c<b`. The second derivative must then
be read on its genuine continuation or another actual representative. -/
theorem pitch_translate_input_outside {t c b x T δ : ℕ}
    (short : c < b) (step : b ≤ δ) (inHead : t ≤ x+T) :
    t+c < x+δ+T := by omega

/-- The two actual ordered equations, each on its own board and with its own
quadratic term. No derivative or quadratic equality is assumed. -/
theorem paired_ordered_equations (B₁ B₂ : Board HField)
    {η x₁ x₂ s T U : ℕ} (reach₁ : B₁.e = η) (reach₂ : B₂.e = η)
    (I₁ : x₁+s ≤ B₁.l) (I₂ : x₂+s ≤ B₂.l)
    (J₁ : x₁+T ≤ B₁.l) (J₂ : x₂+T ≤ B₂.l)
    (qpos : 0 < η+s) (q₁ : η+s ≤ B₁.l) (q₂ : η+s ≤ B₂.l)
    (U₁ : B₁.e+B₁.l < U) (U₂ : B₂.e+B₂.l < U) :
    (B₁.deriv (x₁+s) (B₁.l-(x₁+T)) (B₁.l-(η+s)) =
      (∑ v ∈ Finset.range U, B₁.arms x₁ T (η+s) (x₁+s) (x₁+T) v) +
        quadPart B₁.X (x₁+s) (B₁.l-(x₁+T)) (B₁.l-(η+s))) ∧
    (B₂.deriv (x₂+s) (B₂.l-(x₂+T)) (B₂.l-(η+s)) =
      (∑ v ∈ Finset.range U, B₂.arms x₂ T (η+s) (x₂+s) (x₂+T) v) +
        quadPart B₂.X (x₂+s) (B₂.l-(x₂+T)) (B₂.l-(η+s))) := by
  constructor
  · exact B₁.ordered_arms (by rw [reach₁]; omega) (by omega) I₁ J₁ qpos q₁ U₁
  · exact B₂.ordered_arms (by rw [reach₂]; omega) (by omega) I₂ J₂ qpos q₂ U₂

/-- Two distinct translated end placements, each at its own true terminal.
The two retained multipliers come from their own measured strips, each first
moving entry crosses its own cap cut, and each second multiplier vanishes by
its own terminal skewness. The only cross-placement input is `FixedEntries`,
the two specifically named fixed entries, not equality of entire words. -/
theorem paired_terminal_contact
    {F₁ G₁ P₁ Z₁ F₂ G₂ P₂ Z₂ : Diagram} {N₁ N₂ t₁ t₂ b c d a δ : ℕ}
    [NeZero b]
    (E₁ : Layers.CapData F₁ G₁ P₁ Z₁ N₁ t₁ c)
    (E₂ : Layers.CapData F₂ G₂ P₂ Z₂ N₂ t₂ c)
    (f : ℕ → ZMod b → HField)
    (C₁ : CapLists (Layers.cap_input E₁).1 t₁ b c d a f)
    (C₂ : CapLists (Layers.cap_input E₂).1 t₂ b c d a f)
    (r₁ : (Layers.cap_input E₁).1.turn.ReachLE (c-a))
    (r₂ : (Layers.cap_input E₂).1.turn.ReachLE (c-a))
    (stop : t₂ = t₁+δ) (δpos : 0 < δ) (step : b ∣ δ)
    {x s T v : ℕ} (before : x+s < t₁) (positive : 0 < x+s)
    (inHead : t₁ ≤ x+T) (beforeClose : x+T < t₁+c)
    (dirfit : (c-a)+s ≤ t₁+c) (landing : x+T+s+v = t₁+c)
    (grade : v < b) (low : v ≤ x+s+(c-a))
    (safe : ¬ (v = b-a ∧ b ∣ x+s))
    (fixed :
      let R₁ := TwoCapsContact.board_reach_of_actual r₁ (by omega)
      let R₂ := TwoCapsContact.board_reach_of_actual r₂ (by omega)
      FixedEntries ((Layers.cap_input E₁).1.turn.board (c-a) R₁)
        ((Layers.cap_input E₂).1.turn.board (c-a) R₂) ((c-a)+s) T v) :
    let R₁ := TwoCapsContact.board_reach_of_actual r₁ (by omega)
    let R₂ := TwoCapsContact.board_reach_of_actual r₂ (by omega)
    let B₁ := (Layers.cap_input E₁).1.turn.board (c-a) R₁
    let B₂ := (Layers.cap_input E₂).1.turn.board (c-a) R₂
    x < x+δ ∧ t₁ < t₂ ∧ IsCut P₁ (t₁-1) ∧ IsCut P₂ (t₂-1) ∧
    B₁.arm v (x+s) = B₂.arm v (x+δ+s) ∧
    B₁.arm v ((t₁+c)-(x+T)) = B₂.arm v ((t₂+c)-(x+δ+T)) ∧
    B₁.arms x T ((c-a)+s) (x+s) (x+T) v =
      B₂.arms (x+δ) T ((c-a)+s) (x+δ+s) (x+δ+T) v := by
  have start := translated_retained_multiplier E₁ E₂ f C₁ C₂ r₁ r₂ stop step
    before positive grade low safe
  have ending := translated_terminal_end_multiplier E₁ E₂ f C₁ C₂ r₁ r₂ stop
    inHead beforeClose landing grade
  have a₁ := TwoCapsContact.actual_contact_arms E₁ r₁ before inHead beforeClose dirfit landing
  have a₂ := TwoCapsContact.actual_contact_arms E₂ r₂
    (x := x+δ) (s := s) (T := T) (v := v)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at start ending a₁ a₂ fixed ⊢
  refine ⟨by omega, by omega, TwoCapsContact.cap_before_cut E₁,
    TwoCapsContact.cap_before_cut E₂, start, ending, ?_⟩
  rw [Nat.cast_add] at a₂
  rw [a₁, a₂]
  unfold TwoCapsFixedArms.fixedTerm
  change ((Layers.cap_input E₁).1.turn.board (c-a)
      (TwoCapsContact.board_reach_of_actual r₁ (by omega))).arm v
      (((Layers.cap_input E₁).1.turn.board (c-a)
        (TwoCapsContact.board_reach_of_actual r₁ (by omega))).l - (x+T)) =
    ((Layers.cap_input E₂).1.turn.board (c-a)
      (TwoCapsContact.board_reach_of_actual r₂ (by omega))).arm v
      (((Layers.cap_input E₂).1.turn.board (c-a)
        (TwoCapsContact.board_reach_of_actual r₂ (by omega))).l - (x+δ+T)) at ending
  rw [ending, start, fixed.opening, fixed.closing]

end SkewExistenceAyb.Placements.TwoCapsTranslatedContact
