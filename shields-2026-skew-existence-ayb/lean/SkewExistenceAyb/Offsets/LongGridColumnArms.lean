/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongCrossDomainArms

/-!
# The high mixed column

At a tested closing on the grid, the leading column arm is not a measured profile value.
It multiplies a difference between a fixed reference and the actual moving entry. We retain
that arm and compare its two entries, using the already proved two-private comparison.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words

variable {F G D : Diagram} {N b c d a l : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

/-- At a grid column and a direction off the closing phase, the unweighted leading moving
entry is the canonical entry. The row is kept fixed; in the clipped case its true containing
child has a strictly interior moving end, including when the tested column is its terminal. -/
theorem long_grid_moving_entry (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) {x T t : ℕ}
    (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (fit : c ≤ x + t)
    (rowpriv : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (grid : ((x + T : ℕ) : ZMod b) = c) (tphase : (t : ZMod b) ≠ c)
    (deepest : ∀ p w, IsPositiveItem (wordX F) (wordY F) p (p + w) →
      p + w < span F → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w)) :
    ent (cM h.left h.span_left) (x + t - c) (N - ((x + t - c) + T)) =
      domEntry (b + c) F h.left (x + t - c) ((x + t - c) + T) := by
  classical
  let r := x + t - c
  let j := r + T
  by_cases has : ∃ p w, Wide F (b + c) r j p w
  · obtain ⟨p, w, W⟩ := has
    let I := itemWord_spec h.left W.1 W.2.1
    obtain ⟨aligned, phase, -, -, -⟩ := long_item_alignment h S growth I W.1 W.2.2.1
    have startne : r ≠ p := by
      intro eq
      apply rowpriv
      change (r : ZMod b) = 0
      rw [eq, (ZMod.natCast_eq_zero_iff _ _).2 aligned]
    have termphase : ((p + w : ℕ) : ZMod b) = c := by
      rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 aligned, zero_add, phase]
    have jphase : (j : ZMod b) = t := by
      dsimp [j, r]
      rw [Nat.cast_add] at grid
      rw [Nat.cast_add, Nat.cast_sub fit, Nat.cast_add]
      linear_combination grid
    have endne : j ≠ p + w := by
      intro eq
      apply tphase
      rw [← jphase, eq, termphase]
    have rowinside : p < r ∧ r < p + w := by
      have low := W.2.2.2.1
      have high := W.2.2.2.2
      have T0 := S.width
      dsimp [j] at high
      omega
    have coloutside : x + T ≤ p ∨ p + w ≤ x + T := by
      have notboth := deepest p w W.1 W.2.1 W.2.2.1
      dsimp [r] at rowinside
      omega
    let p' := r - p
    let q' := j - p
    have p0 : 0 < p' := by dsimp [p']; omega
    have pq : p' < q' := by dsimp [p', q', j]; omega
    have qw : q' < w := by
      have high := W.2.2.2.2
      dsimp [q']
      omega
    have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
    have step := S.step
    have near : p' < b ∨ w - q' < b := by
      rcases coloutside with left | right
      · left
        dsimp [p', r]
        omega
      · right
        dsimp [q', j, r]
        omega
    have high : c < q' - p' := by dsimp [q', p', j]; omega
    have eq := long_kernel_near_domEntry h S growth I W.1 W.2.2.1 p0 pq qw near high
    rw [show p + p' = r by dsimp [p']; have := W.2.2.2.1; omega,
      show p + q' = j by dsimp [q']; have := W.2.2.2.1; dsimp [j] at *; omega] at eq
    exact eq
  · exact (domEntry_root h.left h.span_left (fun p w W => has ⟨p, w, W⟩)).symm

/-- The omitted grade-zero grid-column contact is paid by the already established
two-private comparison at the same reach. The reference is the true fixed row when it
fits, and otherwise a real zero across the designated item's before-cut. -/
theorem long_grid_contact
    {E : Diagram} {a₀ l₀ y T t : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I₀ : ItemOf F a₀ l₀ E)
    (pos₀ : IsPositiveItem (wordX F) (wordY F) a₀ (a₀ + l₀))
    (wide₀ : b + c < l₀) (left : 2 * b ≤ a₀) (right : a₀ + l₀ + 2 * b ≤ N)
    (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b)
    (window : InWindow N b T y) (grid : ((y + T : ℕ) : ZMod b) = c)
    (rowpriv : ((y + t - c : ℕ) : ZMod d) ≠ 0)
    (tphase : (t : ZMod d) ≠ c)
    (two : ∀ z z', InWindow N b T z → InWindow N b T z' → (z : ZMod b) = z' →
      (z : ZMod d) ≠ 0 → (z : ZMod d) + T ≠ c →
      domEntry (b + c) F h.left z (z + T) =
        domEntry (b + c) F h.left z' (z' + T)) :
    let C := fun T z => domEntry (b + c) F h.left z (z + T)
    C T (y + t - c) = gridFix C T 0 t := by
  let C := fun T z => domEntry (b + c) F h.left z (z + T)
  let z := y + t - c
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have cb : c < b := by omega
  have yw := window.1
  have yend := window.2
  have fit : c ≤ y + t := by omega
  have aligned := (long_item_alignment h S growth I₀ pos₀ wide₀).1
  have zphase : (z : ZMod b) = (t : ZMod b) - T := by
    dsimp [z]
    rw [Nat.cast_sub fit, Nat.cast_add]
    rw [Nat.cast_add] at grid
    linear_combination grid
  have zphase_d := congrArg (ZMod.castHom S.dvd (ZMod d)) zphase
  simp only [map_natCast, map_sub] at zphase_d
  have zend : z + c < N := by dsimp [z]; omega
  have off : (z : ZMod d) ≠ 0 ∧ (z : ZMod d) + T ≠ c := by
    refine ⟨rowpriv, ?_⟩
    intro eq
    exact tphase (by linear_combination eq - zphase_d)
  have reloc := long_domain_relocation h S growth I₀ pos₀ wide₀ left right
  have large : ∀ U v, b + c < U → C U v = 0 :=
    fun _ _ big => long_canonical_large h.left h.span_left big
  have cmp : ∀ p q, p + c < N → q + c < N → (p : ZMod b) = q →
      (p : ZMod d) ≠ 0 ∧ (p : ZMod d) + T ≠ c → C T p = C T q := by
    intro p q pN qN same good
    exact compared_any S.dvd reloc large Tc (fun w => w ≠ 0 ∧ w + T ≠ c)
      (fun v v' wv wv' e g => two v v' wv wv' e g.1 g.2) pN qN same good
  change C T z = gridFix C T 0 t
  unfold gridFix
  simp only [Nat.add_zero, Nat.sub_zero]
  split_ifs with tT
  · exact cmp z (t - T) zend (by omega) (by rw [Nat.cast_sub tT]; exact zphase) off
  · obtain ⟨v, vN, vphase, vz⟩ := long_domain_zero_reference (b := b) (c := c) h I₀
      (by omega) aligned
      (by omega) T t t0 tb (by omega)
    have zv : (z : ZMod b) = v := zphase.trans vphase.symm
    exact (cmp z v zend vN zv off).trans vz

/-- Both actual placements of the mixed test use the same fixed contact, without identifying
the unknown grid-column arm values on their derivative boards. -/
theorem long_grid_contacts
    {E : Diagram} {a₀ l₀ y y' T t : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I₀ : ItemOf F a₀ l₀ E)
    (pos₀ : IsPositiveItem (wordX F) (wordY F) a₀ (a₀ + l₀))
    (wide₀ : b + c < l₀) (left : 2 * b ≤ a₀) (right : a₀ + l₀ + 2 * b ≤ N)
    (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b)
    (wy : InWindow N b T y) (wy' : InWindow N b T y')
    (same : (y : ZMod b) = y') (grid : ((y + T : ℕ) : ZMod b) = c)
    (rowpriv : ((y + t - c : ℕ) : ZMod d) ≠ 0) (tphase : (t : ZMod d) ≠ c)
    (two : ∀ z z', InWindow N b T z → InWindow N b T z' → (z : ZMod b) = z' →
      (z : ZMod d) ≠ 0 → (z : ZMod d) + T ≠ c →
      domEntry (b + c) F h.left z (z + T) =
        domEntry (b + c) F h.left z' (z' + T)) :
    let C := fun T z => domEntry (b + c) F h.left z (z + T)
    C T (y + t - c) = gridFix C T 0 t ∧
      C T (y' + t - c) = gridFix C T 0 t := by
  have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
  have step := S.step
  have fity : c ≤ y + t := by have := wy.1; omega
  have fity' : c ≤ y' + t := by have := wy'.1; omega
  have sameRow : ((y + t - c : ℕ) : ZMod b) = ((y' + t - c : ℕ) : ZMod b) := by
    rw [Nat.cast_sub fity, Nat.cast_sub fity', Nat.cast_add, Nat.cast_add, same]
  have sameD := congrArg (ZMod.castHom S.dvd (ZMod d)) sameRow
  simp only [map_natCast] at sameD
  have grid' : ((y' + T : ℕ) : ZMod b) = c := by
    rw [Nat.cast_add, ← same, ← Nat.cast_add]
    exact grid
  refine ⟨long_grid_contact h S growth I₀ pos₀ wide₀ left right Tc t0 tb wy grid rowpriv tphase two,
    long_grid_contact h S growth I₀ pos₀ wide₀ left right Tc t0 tb wy' grid' ?_ tphase two⟩
  rwa [← sameD]

/-- In an actual matched long derivative domain, the exceptional leading moving entry
is the ambient canonical entry at the same protected row. -/
theorem long_grid_cross_moving {D' : Diagram} (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {x T t : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (fit : c ≤ x + t)
    (rowfit : x + t - c < l) (rowpriv : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (grid : ((x + T : ℕ) : ZMod b) = c) (tphase : (t : ZMod b) ≠ c)
    (deepest : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w)) :
    ent (cM M.left.connected M.left.span_eq) (x + t - c) (l - ((x + t - c) + T)) =
      domEntry (b + c) F h.left (a + (x + t - c)) (a + ((x + t - c) + T)) := by
  obtain ⟨_, lc, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  have child := long_domain_lists h S M bl lc ν μ
  exact (long_grid_moving_entry M.coequal.turn child growth Tc t0 tb fit rowpriv grid tphase
    deepest).trans
      (long_cross_domEntry_right h.left M.left pos wide (by omega) rowfit)

/-- The fixed high reference in each actual long derivative domain is the same physical
root reference. If the row is negative the padded reference is the literal zero. -/
theorem long_grid_cross_fixed {D' : Diagram} (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {T t : ℕ} (Tc : c < T) (tb : t ≤ b) :
    gridFix (entryAt M.left.connected M.left.span_eq) T 0 t =
      gridFix (fun U z => domEntry (b + c) F h.left z (z + U)) T 0 t := by
  obtain ⟨_, _, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  have afit : a + l < N := h.span_left ▸ M.left.lt_span
  unfold gridFix
  simp only [Nat.add_zero, Nat.sub_zero]
  split_ifs with Tt
  · have fixed := long_fixed_open h S growth M.left (by omega) ν μ tb Tt (by omega)
      (Or.inl Tc)
    have root := long_near_domEntry h S growth (x := t - T) (j := t)
      (Or.inl (by omega : t - T < b))
    rw [entryAt_eq h.left h.span_left (by omega),
      show t - T + T = t by omega] at fixed
    rw [show t - T + T = t by omega]
    exact fixed.symm.trans root.symm
  · rfl

/-- The fixed entry in the actual derivative board, including a negative padded row,
is the ambient fixed reference. -/
theorem long_grid_board_fixed {D' : Diagram} (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {T t : ℕ} (Tc : c < T) (tb : t ≤ b) :
    let al := long_item_alignment h S growth M.left pos wide
    let child := long_domain_lists h S M al.2.2.1 al.2.1 al.2.2.2.1 al.2.2.2.2
    let B := M.coequal.turn.turn.board (0 + c) child.reach
    B.ent ((t : ℤ) - T) t =
      gridFix (fun U z => domEntry (b + c) F h.left z (z + U)) T 0 t := by
  obtain ⟨_, lc, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  let child := long_domain_lists h S M bl lc ν μ
  let B := M.coequal.turn.turn.board (0 + c) child.reach
  have lists := (natural_domains M.coequal.turn child).1
  have fixed := long_grid_cross_fixed h S growth M pos wide Tc tb
  change B.ent ((t : ℤ) - T) t = _
  rw [← fixed]
  unfold gridFix
  simp only [Nat.add_zero, Nat.sub_zero]
  by_cases Tt : T ≤ t
  · rw [ite_eq_left Tt]
    have e := lists.ent T (t - T)
    have i : ((t - T : ℕ) : ℤ) = (t : ℤ) - T := by omega
    have j : t - T + T = t := by omega
    rwa [i, j] at e
  · rw [ite_eq_right Tt]
    have e := lists.neg ((t : ℤ) - T) T (by omega)
    have j : (t : ℤ) - T + T = t := by ring
    rwa [j] at e

/-- The actual derivative-board entry at the omitted moving contact is the ambient
canonical value at that very row, even when it lies past the local closing. -/
theorem long_grid_board_moving {D' : Diagram} (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {x T t : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (fit : c ≤ x + t)
    (rowfit : x + t - c < l) (rowpriv : ((x + t - c : ℕ) : ZMod b) ≠ 0)
    (grid : ((x + T : ℕ) : ZMod b) = c) (tphase : (t : ZMod b) ≠ c)
    (deepest : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w)) :
    let al := long_item_alignment h S growth M.left pos wide
    let child := long_domain_lists h S M al.2.2.1 al.2.1 al.2.2.2.1 al.2.2.2.2
    let B := M.coequal.turn.turn.board (0 + c) child.reach
    B.ent (x + t - c : ℕ) ((x + t - c : ℕ) + T) =
      domEntry (b + c) F h.left (a + (x + t - c)) (a + ((x + t - c) + T)) := by
  obtain ⟨_, lc, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  let child := long_domain_lists h S M bl lc ν μ
  let B := M.coequal.turn.turn.board (0 + c) child.reach
  have lists := (natural_domains M.coequal.turn child).1
  have moving := long_grid_cross_moving h S growth M pos wide Tc t0 tb fit rowfit rowpriv grid
    tphase deepest
  change B.ent ((x + t - c : ℕ) : ℤ) (((x + t - c) + T : ℕ) : ℤ) = _
  rw [lists.ent]
  by_cases in_ : (x + t - c) + T ≤ l
  · rw [entryAt_eq M.left.connected M.left.span_eq in_]
    exact moving
  · have zero : ent (cM M.left.connected M.left.span_eq) (x + t - c)
        (l - ((x + t - c) + T)) = 0 := by
      rw [show l - ((x + t - c) + T) = 0 by omega]
      exact ent_cM_col_zero M.left.connected M.left.span_eq _
    rw [entryAt, ite_eq_right in_, ← moving, zero]

/-- At an actual long-domain grid-column placement, the entire omitted leading column-arm
factor multiplies zero. Both `B.arm 0 (l-J)` and the value at `K` are retained as their
actual board values; neither is assigned a profile value. -/
theorem long_grid_actual_contact {D' E : Diagram} {a₀ l₀ x T t : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (I₀ : ItemOf F a₀ l₀ E)
    (pos₀ : IsPositiveItem (wordX F) (wordY F) a₀ (a₀ + l₀))
    (wide₀ : b + c < l₀) (left : 2 * b ≤ a₀) (right : a₀ + l₀ + 2 * b ≤ N)
    (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (fit : c ≤ x + t)
    (rowfit : x + t - c < l) (_colfit : x + T ≤ l)
    (window : InWindow N b T (a + x)) (grid : ((a + x + T : ℕ) : ZMod b) = c)
    (rowpriv : ((a + x + t - c : ℕ) : ZMod d) ≠ 0) (tphase : (t : ZMod d) ≠ c)
    (deepest : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w →
      ¬ (p < x + t - c ∧ x + t - c < p + w ∧ p < x + T ∧ x + T < p + w))
    (two : ∀ z z', InWindow N b T z → InWindow N b T z' → (z : ZMod b) = z' →
      (z : ZMod d) ≠ 0 → (z : ZMod d) + T ≠ c →
      domEntry (b + c) F h.left z (z + T) =
        domEntry (b + c) F h.left z' (z' + T)) :
    let al := long_item_alignment h S growth M.left pos wide
    let child := long_domain_lists h S M al.2.2.1 al.2.1 al.2.2.2.1 al.2.2.2.2
    let B := M.coequal.turn.turn.board (0 + c) child.reach
    (B.arm 0 (l - (x + T)) + B.arm 0 (l - t)) *
      (B.ent ((t : ℤ) - T) t -
        B.ent ((x + t - c : ℕ) : ℤ) (((x + T : ℕ) : ℤ) + t - c)) = 0 := by
  obtain ⟨_, lc, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  let child := long_domain_lists h S M bl lc ν μ
  let B := M.coequal.turn.turn.board (0 + c) child.reach
  have coord := long_cross_coordinates h S growth M.left pos wide (T := T) fit
  have localgrid : ((x + T : ℕ) : ZMod b) = c := by rwa [coord.2.2.2.2] at grid
  have localrow : ((x + t - c : ℕ) : ZMod b) ≠ 0 := by
    intro zero
    apply rowpriv
    have mapped := congrArg (ZMod.castHom S.dvd (ZMod d)) coord.2.2.2.1
    simp only [map_natCast] at mapped
    rw [mapped]
    exact (ZMod.natCast_eq_zero_iff _ _).2
      (S.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 zero))
  have localt : (t : ZMod b) ≠ c := by
    intro eq
    apply tphase
    have e := congrArg (ZMod.castHom S.dvd (ZMod d)) eq
    simpa only [map_natCast] using e
  have contact := long_grid_contact h S growth I₀ pos₀ wide₀ left right Tc t0 tb
    window grid rowpriv tphase two
  have fixed := long_grid_board_fixed h S growth M pos wide Tc tb
  have moving := long_grid_board_moving h S growth M pos wide Tc t0 tb fit rowfit localrow
    localgrid localt deepest
  have moveEq : B.ent ((x + t - c : ℕ) : ℤ) (((x + T : ℕ) : ℤ) + t - c) =
      domEntry (b + c) F h.left (a + x + t - c) (a + x + t - c + T) := by
    have e : (((x + T : ℕ) : ℤ) + t - c) = (((x + t - c) + T : ℕ) : ℤ) := by
      omega
    rw [e]
    have endeq : a + ((x + t - c) + T) = a + x + t - c + T := by omega
    rw [coord.2.1, endeq] at moving
    simpa only [Nat.cast_add] using moving
  change (B.arm 0 (l - (x + T)) + B.arm 0 (l - t)) * _ = 0
  change (B.arm 0 (l - (x + T)) + B.arm 0 (l - t)) *
      (B.ent ((t : ℤ) - T) t -
        B.ent ((x + t - c : ℕ) : ℤ) (((x + T : ℕ) : ℤ) + t - c)) = 0
  rw [fixed, moveEq]
  rw [← contact, sub_self, mul_zero]

/-- Away from the exceptional direction the actual leading arm at `K=l-t` is measured
in every inherited long domain. -/
theorem long_grid_K_arm {D' : Diagram} (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    (M : Matched (D := D) (D' := D') h.turn a l)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l)
    {t : ℕ} (t0 : 0 < t) (tb : t ≤ b) (tphase : (t : ZMod b) ≠ c) :
    let al := long_item_alignment h S growth M.left pos wide
    let child := long_domain_lists h S M al.2.2.1 al.2.1 al.2.2.2.1 al.2.2.2.2
    let B := M.coequal.turn.turn.board (0 + c) child.reach
    B.arm 0 (l - t) = -Fu 0 ((t : ZMod b) - c) := by
  obtain ⟨_, lc, bl, ν, μ⟩ := long_item_alignment h S growth M.left pos wide
  let child := long_domain_lists h S M bl lc ν μ
  have lists := (natural_domains M.coequal.turn child).1
  have neq : t + 0 ≠ 0 + c := by
    intro eq
    apply tphase
    congr 1
    omega
  have e := lists.arm_close 0 (Nat.pos_of_ne_zero (NeZero.ne b)) t t0 (by omega) neq
    (fun _ => tphase)
  simpa only [Nat.cast_zero, Nat.zero_add, add_zero] using e

/-- The paired omitted leading grid-column contributions cancel. The actual column arms
are kept through the contact; the two actual `K`-arms agree by their measured profiles.
No unmeasured grid value is set to zero. -/
theorem long_grid_paired_contact
    {D₁ E₁ D₂ E₂ E : Diagram} {a₀ l₀ a₁ l₁ a₂ l₂ x₁ x₂ T t : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b)
    (I₀ : ItemOf F a₀ l₀ E)
    (pos₀ : IsPositiveItem (wordX F) (wordY F) a₀ (a₀ + l₀))
    (wide₀ : b + c < l₀) (left : 2 * b ≤ a₀) (right : a₀ + l₀ + 2 * b ≤ N)
    (M₁ : Matched (D := D₁) (D' := E₁) h.turn a₁ l₁)
    (M₂ : Matched (D := D₂) (D' := E₂) h.turn a₂ l₂)
    (pos₁ : IsPositiveItem (wordX F) (wordY F) a₁ (a₁ + l₁))
    (pos₂ : IsPositiveItem (wordX F) (wordY F) a₂ (a₂ + l₂))
    (wide₁ : b + c < l₁) (wide₂ : b + c < l₂)
    (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b)
    (fit₁ : c ≤ x₁ + t) (fit₂ : c ≤ x₂ + t)
    (row₁ : x₁ + t - c < l₁) (row₂ : x₂ + t - c < l₂)
    (col₁ : x₁ + T ≤ l₁) (col₂ : x₂ + T ≤ l₂)
    (wy₁ : InWindow N b T (a₁ + x₁)) (wy₂ : InWindow N b T (a₂ + x₂))
    (same : ((a₁ + x₁ : ℕ) : ZMod b) = ((a₂ + x₂ : ℕ) : ZMod b))
    (grid : ((a₁ + x₁ + T : ℕ) : ZMod b) = c)
    (rowpriv : ((a₁ + x₁ + t - c : ℕ) : ZMod d) ≠ 0)
    (tphase : (t : ZMod d) ≠ c)
    (deep₁ : ∀ p w, IsPositiveItem (wordX D₁) (wordY D₁) p (p + w) →
      p + w < span D₁ → b + c < w →
      ¬ (p < x₁ + t - c ∧ x₁ + t - c < p + w ∧ p < x₁ + T ∧ x₁ + T < p + w))
    (deep₂ : ∀ p w, IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) →
      p + w < span D₂ → b + c < w →
      ¬ (p < x₂ + t - c ∧ x₂ + t - c < p + w ∧ p < x₂ + T ∧ x₂ + T < p + w))
    (two : ∀ z z', InWindow N b T z → InWindow N b T z' → (z : ZMod b) = z' →
      (z : ZMod d) ≠ 0 → (z : ZMod d) + T ≠ c →
      domEntry (b + c) F h.left z (z + T) =
        domEntry (b + c) F h.left z' (z' + T)) :
    let al₁ := long_item_alignment h S growth M₁.left pos₁ wide₁
    let al₂ := long_item_alignment h S growth M₂.left pos₂ wide₂
    let child₁ := long_domain_lists h S M₁ al₁.2.2.1 al₁.2.1 al₁.2.2.2.1 al₁.2.2.2.2
    let child₂ := long_domain_lists h S M₂ al₂.2.2.1 al₂.2.1 al₂.2.2.2.1 al₂.2.2.2.2
    let B₁ := M₁.coequal.turn.turn.board (0 + c) child₁.reach
    let B₂ := M₂.coequal.turn.turn.board (0 + c) child₂.reach
    let K₁ := B₁.arm 0 (l₁ - t)
    let K₂ := B₂.arm 0 (l₂ - t)
    let A₁ := B₁.arm 0 (l₁ - (x₁ + T))
    let A₂ := B₂.arm 0 (l₂ - (x₂ + T))
    let R₁ := B₁.ent ((t : ℤ) - T) t
    let R₂ := B₂.ent ((t : ℤ) - T) t
    let V₁ := B₁.ent ((x₁ + t - c : ℕ) : ℤ) (((x₁ + T : ℕ) : ℤ) + t - c)
    let V₂ := B₂.ent ((x₂ + t - c : ℕ) : ℤ) (((x₂ + T : ℕ) : ℤ) + t - c)
    (-(A₁ + K₁) * V₁ + A₁ * R₁) - (-(A₂ + K₂) * V₂ + A₂ * R₂) = 0 := by
  have fit₁' : c ≤ a₁ + x₁ + t := by omega
  have fit₂' : c ≤ a₂ + x₂ + t := by omega
  have sameRow : ((a₁ + x₁ + t - c : ℕ) : ZMod b) =
      ((a₂ + x₂ + t - c : ℕ) : ZMod b) := by
    rw [Nat.cast_sub fit₁', Nat.cast_sub fit₂']
    simp only [Nat.cast_add] at same ⊢
    rw [same]
  have sameD := congrArg (ZMod.castHom S.dvd (ZMod d)) sameRow
  simp only [map_natCast] at sameD
  have grid₂ : ((a₂ + x₂ + T : ℕ) : ZMod b) = c := by
    rw [Nat.cast_add, ← same, ← Nat.cast_add]
    exact grid
  have rowpriv₂ : ((a₂ + x₂ + t - c : ℕ) : ZMod d) ≠ 0 := by rwa [← sameD]
  have one := long_grid_actual_contact h S growth I₀ pos₀ wide₀ left right M₁ pos₁ wide₁ Tc t0 tb
    fit₁ row₁ col₁ wy₁ grid rowpriv tphase deep₁ two
  have two' := long_grid_actual_contact h S growth I₀ pos₀ wide₀ left right M₂ pos₂ wide₂ Tc t0 tb
    fit₂ row₂ col₂ wy₂ grid₂ rowpriv₂ tphase deep₂ two
  have fixed₁ := long_grid_board_fixed h S growth M₁ pos₁ wide₁ Tc tb
  have fixed₂ := long_grid_board_fixed h S growth M₂ pos₂ wide₂ Tc tb
  have tphaseb : (t : ZMod b) ≠ c := by
    intro eq
    apply tphase
    have cast := congrArg (ZMod.castHom S.dvd (ZMod d)) eq
    simpa only [map_natCast] using cast
  have k₁ := long_grid_K_arm h S growth M₁ pos₁ wide₁ t0 tb tphaseb
  have k₂ := long_grid_K_arm h S growth M₂ pos₂ wide₂ t0 tb tphaseb
  dsimp only at one two' fixed₁ fixed₂ k₁ k₂ ⊢
  rw [k₁] at one
  rw [k₂] at two'
  rw [k₁, k₂]
  linear_combination one - two' - (-Fu 0 ((t : ZMod b) - c)) * fixed₁ +
    (-Fu 0 ((t : ZMod b) - c)) * fixed₂

end SkewExistenceAyb.Offsets
