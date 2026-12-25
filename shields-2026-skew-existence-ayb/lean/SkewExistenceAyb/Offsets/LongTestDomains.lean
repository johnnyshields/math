/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongProfileLetters
import SkewExistenceAyb.FullDiagonal.Smallest

/-!
# Actual deepest domains for high tests

Strict derivative sites descend through actual matched long children. The root remains a
possible domain, and cut contacts are not converted into strict-interior tests.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {F G : Diagram} {N b c d : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

/-- An actual path from the root through matched proper positive long items. -/
inductive LongTestPath (h : Coequal F G N) (b c d : ℕ) (Fu : ℕ → ZMod b → HField) :
    ℕ → ℕ → Diagram → Diagram → Prop
  | root : LongTestPath h b c d Fu 0 N F G
  | child {a l D D' p w E E'} : LongTestPath h b c d Fu a l D D' →
      (P : Coequal D D' l) → ShorterLists P 0 b c d Fu →
      (I : ItemOf D p w E) → IsPositiveItem (wordX D) (wordY D) p (p + w) →
      b + c < w → Matched (D := E) (D' := E') P.turn p w →
      LongTestPath h b c d Fu (a + p) w E (rotate E')

/-- A physical domain on the root word, with inherited profiles, normalized units,
canonical inside readings and actual crossing cuts. -/
structure LongTestDomain (h : Coequal F G N) (b c d : ℕ) (Fu : ℕ → ZMod b → HField)
    (a l : ℕ) (D D' : Diagram) where
  path : LongTestPath h b c d Fu a l D D'
  pair : Coequal D D' l
  lists : ShorterLists pair 0 b c d Fu
  room : 2 * b + c ≤ l
  offset : b ∣ a
  fit : a + l ≤ N
  weights : ∀ m < b, coeff m (wS pair.left)⁻¹ = coeff m (wS h.left)⁻¹
  units : ∀ m < b, uA pair.left m = uA h.left m
  turnedUnits : ∀ m < b, uA (isConnectedSkew_rotate pair.left) m =
    uA (isConnectedSkew_rotate h.left) m
  inside : ∀ x j, x < j → j ≤ l →
    domEntry (b + c) F h.left (a + x) (a + j) = domEntry (b + c) D pair.left x j
  cross : ∀ x j, x < j → j ≤ N → (x < a ∧ a < j) ∨ (x < a + l ∧ a + l < j) →
    domEntry (b + c) F h.left x j = 0

omit [NeZero b] [NeZero d] in
/-- The root is an actual derivative domain. -/
theorem LongTestDomain.root (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (room : 2 * b + c ≤ N) : LongTestDomain h b c d Fu 0 N F G where
  path := .root
  pair := h
  lists := S
  room := room
  offset := dvd_zero _
  fit := by omega
  weights _ _ := rfl
  units _ _ := rfl
  turnedUnits _ _ := rfl
  inside x j _ _ := by simp only [Nat.zero_add]
  cross x j _ _ contact := by omega

/-- An actual wide child inherits the physical lists and both units. Its inside reading
and its two crossing zeros are derived from the parent's real cuts. -/
theorem LongTestDomain.child {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') (growth : OffsetGrowth Fu 0 d b)
    {p w : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w) :
    ∃ E E', LongTestDomain h b c d Fu (a + p) w E E' := by
  let I := itemWord_spec H.pair.left pos proper
  obtain ⟨dp, lc, room, ν, μ⟩ := long_item_alignment H.pair H.lists growth I pos wide
  have reach : H.pair.turn.ReachLE c := fun i j _ _ ij => H.lists.reach i j (by omega)
  obtain ⟨E', M, -⟩ := H.pair.turn.reach_match_item reach I pos (by omega)
  have child := long_domain_lists H.pair H.lists M room lc ν μ
  have units := commonUnits_item (g := b) (n := b) I H.pair.left ν μ le_rfl
  have inside : ∀ x j, x < j → j ≤ w →
      domEntry (b + c) F h.left (a + p + x) (a + p + j) =
        domEntry (b + c) (itemWord H.pair.left pos proper) M.coequal.turn.left x j := by
    intro x j xj jw
    have W : Wide D (b + c) (p + x) (p + j) p w :=
      ⟨pos, proper, wide, by omega, by omega⟩
    let J := itemWord_spec H.pair.left W.1 W.2.1
    rw [show a + p + x = a + (p + x) by omega,
      show a + p + j = a + (p + j) by omega,
      H.inside (p + x) (p + j) (by omega) (by have := H.pair.span_left ▸ proper; omega),
      domEntry_item H.pair.left (by omega) W,
      show p + x - p = x by omega, show p + j - p = j by omega,
      domEntry_congr J.connected I.connected J.span_eq I.span_eq (fun k hk => ?_) xj]
    exact ⟨(J.wordX_eq k hk).trans (I.wordX_eq k hk).symm,
      (J.wordY_eq k hk).trans (I.wordY_eq k hk).symm⟩
  refine ⟨_, rotate E', {
    path := LongTestPath.child H.path H.pair H.lists I pos wide M
    pair := M.coequal.turn
    lists := child
    room := room
    offset := Nat.dvd_add H.offset dp
    fit := by have := H.fit; have := H.pair.span_left ▸ proper; omega
    weights := fun m hm => (coeff_wS_inv_item I H.pair.left ν μ m hm).trans (H.weights m hm)
    units := fun m hm => (units.left m hm).symm.trans (H.units m hm)
    turnedUnits := fun m hm => (units.right m hm).symm.trans (H.turnedUnits m hm)
    inside := inside
    cross := ?_ }⟩
  intro x j xj jN crossing
  by_cases before : x < a ∧ a < j
  · exact H.cross x j xj jN (Or.inl before)
  by_cases after : x < a + l ∧ a + l < j
  · exact H.cross x j xj jN (Or.inr after)
  obtain ⟨x', rfl⟩ : ∃ x', x = a + x' := ⟨x - a, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = a + j' := ⟨j - a, by omega⟩
  have jl : j' ≤ l := by
    have := H.fit
    have := H.pair.span_left ▸ proper
    omega
  rw [H.inside x' j' (by omega) jl]
  rcases crossing with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact domEntry_cut H.pair.left I.cut_left (by omega) (by omega)
      (by rw [H.pair.span_left]; exact jl)
  · exact domEntry_cut H.pair.left I.cut_right (by omega) (by omega)
      (by rw [H.pair.span_left]; exact jl)

/-- Every two genuinely interior physical sites have an actual deepest long derivative
domain. Width-`b+c` leaves are not domains, and any child boundary contact remains in its
true parent because both sites must be strictly interior to descend. -/
theorem exists_long_test_domain (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (room : 2 * b + c ≤ N)
    {I J : ℕ} (I0 : 0 < I) (IN : I < N) (J0 : 0 < J) (JN : J < N) :
    ∃ a l D D', LongTestDomain h b c d Fu a l D D' ∧
      (a < I ∧ I < a + l) ∧ (a < J ∧ J < a + l) ∧
        Smallest D (b + c) l (I - a) (J - a) := by
  have key : ∀ l a D D', LongTestDomain h b c d Fu a l D D' →
      a < I → I < a + l → a < J → J < a + l →
      ∃ a l D D', LongTestDomain h b c d Fu a l D D' ∧
        (a < I ∧ I < a + l) ∧ (a < J ∧ J < a + l) ∧
          Smallest D (b + c) l (I - a) (J - a) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro a D D' H i1 i2 j1 j2
      by_cases small : Smallest D (b + c) l (I - a) (J - a)
      · exact ⟨a, l, D, D', H, ⟨i1, i2⟩, ⟨j1, j2⟩, small⟩
      unfold Smallest at small
      push Not at small
      obtain ⟨p, w, pos, proper, wide, iinside, jinside⟩ := small
      obtain ⟨E, E', K⟩ := H.child growth pos (by rw [H.pair.span_left]; exact proper) wide
      have one := pos.one_le
      exact ih w (by omega) (a + p) E E' K (by omega) (by omega) (by omega) (by omega)
  exact key N 0 F G (LongTestDomain.root h S room) I0 (by omega) J0 (by omega)

/-- The actual long-interval placement supplies the root room needed for deepest-domain
selection; no additional size hypothesis is inserted. -/
theorem exists_long_test_domain_of_placement (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    (place : LongInterval F N b c d) {I J : ℕ}
    (I0 : 0 < I) (IN : I < N) (J0 : 0 < J) (JN : J < N) :
    ∃ a l D D', LongTestDomain h b c d Fu a l D D' ∧
      (a < I ∧ I < a + l) ∧ (a < J ∧ J < a + l) ∧
        Smallest D (b + c) l (I - a) (J - a) := by
  obtain ⟨a, l, _, _, _, left, right, width⟩ := place
  have long : 2 * b + c ≤ l := width.elim (fun w => by omega) (fun w => w.2.1)
  exact exists_long_test_domain h S growth (by omega) I0 IN J0 JN

omit [NeZero b] [NeZero d] in
/-- Every constructed domain is either the actual root or a proper descendant with
positive physical offset and a terminal strictly inside the original word. -/
theorem LongTestPath.root_or_proper {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (P : LongTestPath h b c d Fu a l D D') :
    (a = 0 ∧ l = N ∧ D = F ∧ D' = G) ∨ (0 < a ∧ a + l < N) := by
  induction P with
  | root => exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  | @child a l D D' p w E E' parent pair lists I pos wide M ih =>
    have parentFit : a + l ≤ N := by
      rcases ih with ⟨rfl, rfl, _, _⟩ | ⟨_, lt⟩
      · omega
      · omega
    have proper : p + w < l := pair.span_left ▸ I.lt_span
    have one := pos.one_le
    exact Or.inr ⟨by omega, by omega⟩

/-- Strict physical tests admit local integer starts without assuming that the start lies
inside the selected domain. The two tested sites themselves are positive and strictly fit. -/
theorem exists_long_test_coordinates (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (place : LongInterval F N b c d)
    {x T t : ℕ} (fit : c ≤ x + t)
    (I0 : 0 < x + t - c) (IN : x + t - c < N)
    (J0 : 0 < x + T) (JN : x + T < N) :
    ∃ a l D D', LongTestDomain h b c d Fu a l D D' ∧ ∃ z : ℤ,
      z = (x : ℤ) - a ∧
      0 < x + t - c - a ∧ x + t - c - a < l ∧
      0 < x + T - a ∧ x + T - a < l ∧
      (((x + t - c - a : ℕ) : ℤ) = z + t - c) ∧
      (((x + T - a : ℕ) : ℤ) = z + T) ∧
      ((z : ℤ) : ZMod b) = x ∧
      Smallest D (b + c) l (x + t - c - a) (x + T - a) := by
  obtain ⟨a, l, D, D', H, i, j, smallest⟩ :=
    exists_long_test_domain_of_placement h S growth place I0 IN J0 JN
  refine ⟨a, l, D, D', H, (x : ℤ) - a, rfl, by omega, by omega, by omega, by omega,
    ?_, ?_, ?_, smallest⟩
  · omega
  · omega
  · have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 H.offset
    push_cast
    rw [az, sub_zero]

/-- Two congruent physical starts admit independently selected actual deepest test
domains. Their local starts remain congruent, even when a local start is negative. -/
theorem exists_long_test_pair (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (place : LongInterval F N b c d)
    {x₁ x₂ T t : ℕ} (fit₁ : c ≤ x₁ + t) (fit₂ : c ≤ x₂ + t)
    (I₁0 : 0 < x₁ + t - c) (I₁N : x₁ + t - c < N)
    (J₁0 : 0 < x₁ + T) (J₁N : x₁ + T < N)
    (I₂0 : 0 < x₂ + t - c) (I₂N : x₂ + t - c < N)
    (J₂0 : 0 < x₂ + T) (J₂N : x₂ + T < N)
    (same : (x₁ : ZMod b) = x₂) :
    ∃ a₁ l₁ D₁ D₁' a₂ l₂ D₂ D₂',
      LongTestDomain h b c d Fu a₁ l₁ D₁ D₁' ∧
      LongTestDomain h b c d Fu a₂ l₂ D₂ D₂' ∧
      ∃ z₁ z₂ : ℤ,
        z₁ = (x₁ : ℤ) - a₁ ∧ z₂ = (x₂ : ℤ) - a₂ ∧
        ((z₁ : ℤ) : ZMod b) = z₂ ∧
        0 < x₁ + t - c - a₁ ∧ x₁ + t - c - a₁ < l₁ ∧
        0 < x₁ + T - a₁ ∧ x₁ + T - a₁ < l₁ ∧
        0 < x₂ + t - c - a₂ ∧ x₂ + t - c - a₂ < l₂ ∧
        0 < x₂ + T - a₂ ∧ x₂ + T - a₂ < l₂ ∧
        (((x₁ + t - c - a₁ : ℕ) : ℤ) = z₁ + t - c) ∧
        (((x₁ + T - a₁ : ℕ) : ℤ) = z₁ + T) ∧
        (((x₂ + t - c - a₂ : ℕ) : ℤ) = z₂ + t - c) ∧
        (((x₂ + T - a₂ : ℕ) : ℤ) = z₂ + T) ∧
        Smallest D₁ (b + c) l₁ (x₁ + t - c - a₁) (x₁ + T - a₁) ∧
        Smallest D₂ (b + c) l₂ (x₂ + t - c - a₂) (x₂ + T - a₂) := by
  obtain ⟨a₁, l₁, D₁, D₁', H₁, z₁, z₁eq, i₁0, i₁l, j₁0, j₁l, ei₁, ej₁, cz₁, sm₁⟩ :=
    exists_long_test_coordinates h S growth place fit₁ I₁0 I₁N J₁0 J₁N
  obtain ⟨a₂, l₂, D₂, D₂', H₂, z₂, z₂eq, i₂0, i₂l, j₂0, j₂l, ei₂, ej₂, cz₂, sm₂⟩ :=
    exists_long_test_coordinates h S growth place fit₂ I₂0 I₂N J₂0 J₂N
  exact ⟨a₁, l₁, D₁, D₁', a₂, l₂, D₂, D₂', H₁, H₂, z₁, z₂, z₁eq, z₂eq,
    cz₁.trans (same.trans cz₂.symm), i₁0, i₁l, j₁0, j₁l, i₂0, i₂l, j₂0, j₂l,
    ei₁, ej₁, ei₂, ej₂, sm₁, sm₂⟩

omit [NeZero b] [NeZero d] in
/-- A wide child that weakly contains both tested sites of a deepest domain must touch
one of its true endpoints. Such a contact is not replaced by a strict-interior descent. -/
theorem LongTestDomain.weak_cover_contact {h : Coequal F G N}
    {a l I J p w : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D')
    (small : Smallest D (b + c) l I J)
    (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w)
    (coverI : p ≤ I ∧ I ≤ p + w) (coverJ : p ≤ J ∧ J ≤ p + w) :
    I = p ∨ I = p + w ∨ J = p ∨ J = p + w := by
  have notboth := small p w pos (by rw [← H.pair.span_left]; exact proper) wide
  omega

omit [NeZero b] [NeZero d] in
/-- For a nonpositive shift `t-c`, a strict tested row forces the physical start inside
the selected domain. No analogous natural-start assertion is made for positive shifts. -/
theorem long_test_nonpositive_shift {a l x T t : ℕ} (tc : t ≤ c)
    (fit : c ≤ x + t) (row : a < x + t - c ∧ x + t - c < a + l)
    (col : a < x + T ∧ x + T < a + l) :
    a < x ∧ 0 < x - a ∧ x - a < l ∧ c ≤ x - a + t ∧
      x + t - c - a = x - a + t - c ∧ x + T - a = x - a + T := by
  omega

omit [NeZero b] [NeZero d] in
/-- Two independently selected domains share the actual low units and inverse paired
weights, including when either is the root or is nested at arbitrary depth. -/
theorem LongTestDomain.shared_units {h : Coequal F G N}
    {a₁ l₁ a₂ l₂ : ℕ} {D₁ D₁' D₂ D₂' : Diagram}
    (H₁ : LongTestDomain h b c d Fu a₁ l₁ D₁ D₁')
    (H₂ : LongTestDomain h b c d Fu a₂ l₂ D₂ D₂') :
    ∀ m < b,
      coeff m (wS H₁.pair.left)⁻¹ = coeff m (wS H₂.pair.left)⁻¹ ∧
      uA H₁.pair.left m = uA H₂.pair.left m ∧
      uA (isConnectedSkew_rotate H₁.pair.left) m =
        uA (isConnectedSkew_rotate H₂.pair.left) m := by
  intro m mb
  exact ⟨(H₁.weights m mb).trans (H₂.weights m mb).symm,
    (H₁.units m mb).trans (H₂.units m mb).symm,
    (H₁.turnedUnits m mb).trans (H₂.turnedUnits m mb).symm⟩

/-- Two actual selected domains have equal fitted high ordered derivatives. This works
for arbitrary nesting depth and also when either domain is the original root. -/
theorem LongTestDomain.derivatives_equal {h : Coequal F G N}
    {a₁ l₁ a₂ l₂ T t i₁ i₂ : ℕ} {D₁ D₁' D₂ D₂' : Diagram}
    (H₁ : LongTestDomain h b c d Fu a₁ l₁ D₁ D₁')
    (H₂ : LongTestDomain h b c d Fu a₂ l₂ D₂ D₂')
    (growth : OffsetGrowth Fu 0 d b)
    (Tc : c < T) (Tt : T ≤ t) (tb : t ≤ b)
    (i₁0 : 0 < i₁) (i₂0 : 0 < i₂) (same : (i₁ : ZMod b) = i₂)
    (off : t = T → (i₁ : ZMod b) ≠ 0)
    (fi₁ : t - T ≤ i₁ + c) (fi₂ : t - T ≤ i₂ + c)
    (in₁ : i₁ + c < l₁ + (t - T)) (in₂ : i₂ + c < l₂ + (t - T))
    (i₁l : i₁ ≤ l₁) (i₂l : i₂ ≤ l₂) :
    let B₁ := H₁.pair.turn.board (0 + c) H₁.lists.reach
    let B₂ := H₂.pair.turn.board (0 + c) H₂.lists.reach
    B₁.deriv i₁ (l₁ + (t - T) - (0 + c) - i₁) (l₁ - t) =
      B₂.deriv i₂ (l₂ + (t - T) - (0 + c) - i₂) (l₂ - t) := by
  let v := t - T
  have vb : v < b := by dsimp [v]; omega
  have good : v = 0 → (i₁ : ZMod b) ≠ 0 := fun e => off (by dsimp [v] at e; omega)
  have val₁ : ent H₁.pair.turn.xM i₁ (l₁ + v - (0 + c) - i₁) = Fu v i₁ :=
    H₁.lists.lists v vb i₁ i₁0 (by omega) (by omega)
      (fun v0 di => good v0 ((ZMod.natCast_eq_zero_iff _ _).2 di)) i₁l
  have val₂ : ent H₂.pair.turn.xM i₂ (l₂ + v - (0 + c) - i₂) = Fu v i₁ := by
    rw [same]
    exact H₂.lists.lists v vb i₂ i₂0 (by omega) (by omega)
      (fun v0 di => good v0 (same.trans ((ZMod.natCast_eq_zero_iff _ _).2 di))) i₂l
  let L := b + c + v + 1
  have cutoff₁ : L ≤ l₁ := by dsimp [L, v]; have := H₁.room; omega
  have cutoff₂ : L ≤ l₂ := by dsimp [L, v]; have := H₂.room; omega
  change (H₁.pair.turn.board (0 + c) H₁.lists.reach).deriv
      i₁ (l₁ + v - (0 + c) - i₁) (l₁ - t) =
    (H₂.pair.turn.board (0 + c) H₂.lists.reach).deriv
      i₂ (l₂ + v - (0 + c) - i₂) (l₂ - t)
  refine deriv_eq_deriv H₁.pair.turn H₂.pair.turn H₁.lists.reach H₂.lists.reach
    (by have := H₁.room; omega) (by have := H₂.room; omega)
    cutoff₁ cutoff₂ (val₁.trans val₂.symm) ?_ ?_
  · intro n hn
    rw [val₁]
    have np : 0 < n := by dsimp [L] at hn; omega
    apply long_profile_letters H₁.pair H₁.lists growth H₁.room vb (i₁ : ZMod b) good n.toPNat'
    rw [Nat.toPNat'_coe, ite_eq_left np]
    dsimp [L] at hn
    omega
  · intro m hm
    exact (H₁.shared_units H₂ m (by dsimp [L, v] at hm; omega)).1

/-- The actual derivatives on two independently selected strict domains agree at every
high reach. Negative grade uses the physical reach zeros; nonnegative grade uses the
shared inherited lists and weights. Local starts may be negative. -/
theorem LongTestDomain.test_derivatives_equal {h : Coequal F G N}
    {a₁ l₁ a₂ l₂ T t I₁ J₁ I₂ J₂ : ℕ} {z₁ z₂ : ℤ} {D₁ D₁' D₂ D₂' : Diagram}
    (H₁ : LongTestDomain h b c d Fu a₁ l₁ D₁ D₁')
    (H₂ : LongTestDomain h b c d Fu a₂ l₂ D₂ D₂')
    (growth : OffsetGrowth Fu 0 d b)
    (Tc : c < T) (tb : t ≤ b)
    (I₁0 : 0 < I₁) (I₁l : I₁ < l₁) (J₁0 : 0 < J₁) (J₁l : J₁ < l₁)
    (I₂0 : 0 < I₂) (I₂l : I₂ < l₂) (J₂0 : 0 < J₂) (J₂l : J₂ < l₂)
    (ei₁ : (I₁ : ℤ) = z₁ + t - c) (ej₁ : (J₁ : ℤ) = z₁ + T)
    (ei₂ : (I₂ : ℤ) = z₂ + t - c) (ej₂ : (J₂ : ℤ) = z₂ + T)
    (same : (I₁ : ZMod b) = I₂) (off : t = T → (I₁ : ZMod b) ≠ 0) :
    let B₁ := H₁.pair.turn.board (0 + c) H₁.lists.reach
    let B₂ := H₂.pair.turn.board (0 + c) H₂.lists.reach
    B₁.deriv I₁ (l₁ - J₁) (l₁ - t) = B₂.deriv I₂ (l₂ - J₂) (l₂ - t) := by
  let B₁ := H₁.pair.turn.board (0 + c) H₁.lists.reach
  let B₂ := H₂.pair.turn.board (0 + c) H₂.lists.reach
  change B₁.deriv I₁ (l₁ - J₁) (l₁ - t) = B₂.deriv I₂ (l₂ - J₂) (l₂ - t)
  by_cases tT : t < T
  · have z₁ : ent H₁.pair.turn.xM I₁ (l₁ - J₁) = 0 := H₁.lists.reach _ _ (by omega)
    have z₂ : ent H₂.pair.turn.xM I₂ (l₂ - J₂) = 0 := H₂.lists.reach _ _ (by omega)
    rw [H₁.pair.turn.board_deriv_zero H₁.lists.reach z₁,
      H₂.pair.turn.board_deriv_zero H₂.lists.reach z₂]
  have deriv := H₁.derivatives_equal H₂ growth Tc (by omega) tb I₁0 I₂0 same off
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at deriv
  have j₁ : l₁ + (t - T) - (0 + c) - I₁ = l₁ - J₁ := by omega
  have j₂ : l₂ + (t - T) - (0 + c) - I₂ = l₂ - J₂ := by omega
  rw [j₁, j₂] at deriv
  exact deriv

omit [NeZero b] [NeZero d] in
/-- The actual quadratic terms of the ordered tests vanish at strict high reach, for
any two selected domains and either sign of the local starts. -/
theorem LongTestDomain.test_quadratics_zero {h : Coequal F G N}
    {a₁ l₁ a₂ l₂ T t I₁ J₁ I₂ J₂ : ℕ} {z₁ z₂ : ℤ} {D₁ D₁' D₂ D₂' : Diagram}
    (H₁ : LongTestDomain h b c d Fu a₁ l₁ D₁ D₁')
    (H₂ : LongTestDomain h b c d Fu a₂ l₂ D₂ D₂')
    (Tc : c < T) (tb : t ≤ b)
    (J₁l : J₁ < l₁) (J₂l : J₂ < l₂)
    (ei₁ : (I₁ : ℤ) = z₁ + t - c) (ej₁ : (J₁ : ℤ) = z₁ + T)
    (ei₂ : (I₂ : ℤ) = z₂ + t - c) (ej₂ : (J₂ : ℤ) = z₂ + T) :
    let B₁ := H₁.pair.turn.board (0 + c) H₁.lists.reach
    let B₂ := H₂.pair.turn.board (0 + c) H₂.lists.reach
    quadPart B₁.X I₁ (l₁ - J₁) (l₁ - t) = 0 ∧
      quadPart B₂.X I₂ (l₂ - J₂) (l₂ - t) = 0 := by
  let B₁ := H₁.pair.turn.board (0 + c) H₁.lists.reach
  let B₂ := H₂.pair.turn.board (0 + c) H₂.lists.reach
  change quadPart B₁.X I₁ (l₁ - J₁) (l₁ - t) = 0 ∧
    quadPart B₂.X I₂ (l₂ - J₂) (l₂ - t) = 0
  constructor
  · apply B₁.quadPart_eq_zero
    change I₁ + (l₁ - J₁) + (l₁ - t) + 2 * (0 + c) < 2 * l₁
    have := H₁.room
    omega
  · apply B₂.quadPart_eq_zero
    change I₂ + (l₂ - J₂) + (l₂ - t) + 2 * (0 + c) < 2 * l₂
    have := H₂.room
    omega

/-- The two actual strict-domain ordered tests have equal complete arm sums. This is
the physical ordered-equation input before identifying any individual moving arm with a
canonical entry; the cutoff is chosen internally. -/
theorem LongTestDomain.test_ordered_equal {h : Coequal F G N}
    {a₁ l₁ a₂ l₂ T t I₁ J₁ I₂ J₂ : ℕ} {z₁ z₂ : ℤ} {D₁ D₁' D₂ D₂' : Diagram}
    (H₁ : LongTestDomain h b c d Fu a₁ l₁ D₁ D₁')
    (H₂ : LongTestDomain h b c d Fu a₂ l₂ D₂ D₂')
    (growth : OffsetGrowth Fu 0 d b)
    (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b)
    (I₁0 : 0 < I₁) (I₁l : I₁ < l₁) (J₁0 : 0 < J₁) (J₁l : J₁ < l₁)
    (I₂0 : 0 < I₂) (I₂l : I₂ < l₂) (J₂0 : 0 < J₂) (J₂l : J₂ < l₂)
    (ei₁ : (I₁ : ℤ) = z₁ + t - c) (ej₁ : (J₁ : ℤ) = z₁ + T)
    (ei₂ : (I₂ : ℤ) = z₂ + t - c) (ej₂ : (J₂ : ℤ) = z₂ + T)
    (same : ((z₁ : ℤ) : ZMod b) = z₂) (off : t = T → (I₁ : ZMod b) ≠ 0) :
    let U := c + max l₁ l₂ + 1
    let B₁ := H₁.pair.turn.board (0 + c) H₁.lists.reach
    let B₂ := H₂.pair.turn.board (0 + c) H₂.lists.reach
    ∑ u ∈ Finset.range U, B₁.arms z₁ T t I₁ J₁ u =
      ∑ u ∈ Finset.range U, B₂.arms z₂ T t I₂ J₂ u := by
  let U := c + max l₁ l₂ + 1
  let B₁ := H₁.pair.turn.board (0 + c) H₁.lists.reach
  let B₂ := H₂.pair.turn.board (0 + c) H₂.lists.reach
  have sameI : (I₁ : ZMod b) = I₂ := by
    have e₁ := congrArg (Int.cast : ℤ → ZMod b) ei₁
    have e₂ := congrArg (Int.cast : ℤ → ZMod b) ei₂
    push_cast at e₁ e₂
    linear_combination e₁ - e₂ + same
  have deriv := H₁.test_derivatives_equal H₂ growth Tc tb I₁0 I₁l J₁0 J₁l
    I₂0 I₂l J₂0 J₂l ei₁ ej₁ ei₂ ej₂ sameI off
  have quad := H₁.test_quadratics_zero H₂ Tc tb J₁l J₂l ei₁ ej₁ ei₂ ej₂
  have row₁ : (I₁ : ℤ) = z₁ + t - B₁.e := by
    change (I₁ : ℤ) = z₁ + t - (0 + c : ℕ)
    simpa only [Nat.zero_add] using ei₁
  have row₂ : (I₂ : ℤ) = z₂ + t - B₂.e := by
    change (I₂ : ℤ) = z₂ + t - (0 + c : ℕ)
    simpa only [Nat.zero_add] using ei₂
  have uf₁ : B₁.e + B₁.l < U := by change 0 + c + l₁ < U; dsimp [U]; omega
  have uf₂ : B₂.e + B₂.l < U := by change 0 + c + l₂ < U; dsimp [U]; omega
  have len₁ : B₁.l = l₁ := rfl
  have len₂ : B₂.l = l₂ := rfl
  have o₁ := B₁.ordered_arms (x := z₁) (T := T) (t := t) (I := I₁) (J := J₁) (U := U)
    row₁ ej₁ (by rw [len₁]; omega) (by rw [len₁]; omega) t0
    (by rw [len₁]; have := H₁.room; omega) uf₁
  have o₂ := B₂.ordered_arms (x := z₂) (T := T) (t := t) (I := I₂) (J := J₂) (U := U)
    row₂ ej₂ (by rw [len₂]; omega) (by rw [len₂]; omega) t0
    (by rw [len₂]; have := H₂.room; omega) uf₂
  rw [len₁] at o₁
  rw [len₂] at o₂
  dsimp only at deriv quad
  change B₁.deriv _ _ _ = B₂.deriv _ _ _ at deriv
  change quadPart B₁.X _ _ _ = 0 ∧ quadPart B₂.X _ _ _ = 0 at quad
  rw [quad.1, add_zero] at o₁
  rw [quad.2, add_zero] at o₂
  exact o₁.symm.trans (deriv.trans o₂)

/-- Strict congruent physical tests produce two actual deepest domains and the complete
paired ordered-equation input, even when their local starts are negative. -/
theorem exists_long_test_ordered_pair (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    (place : LongInterval F N b c d) {x₁ x₂ T t : ℕ}
    (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b)
    (fit₁ : c ≤ x₁ + t) (fit₂ : c ≤ x₂ + t)
    (I₁0 : 0 < x₁ + t - c) (I₁N : x₁ + t - c < N)
    (J₁0 : 0 < x₁ + T) (J₁N : x₁ + T < N)
    (I₂0 : 0 < x₂ + t - c) (I₂N : x₂ + t - c < N)
    (J₂0 : 0 < x₂ + T) (J₂N : x₂ + T < N)
    (same : (x₁ : ZMod b) = x₂)
    (off : t = T → ((x₁ + t - c : ℕ) : ZMod b) ≠ 0) :
    ∃ a₁ l₁ D₁ D₁' a₂ l₂ D₂ D₂',
      ∃ H₁ : LongTestDomain h b c d Fu a₁ l₁ D₁ D₁',
      ∃ H₂ : LongTestDomain h b c d Fu a₂ l₂ D₂ D₂',
      ∃ z₁ z₂ : ℤ,
        z₁ = (x₁ : ℤ) - a₁ ∧ z₂ = (x₂ : ℤ) - a₂ ∧
        ((z₁ : ℤ) : ZMod b) = z₂ ∧
        0 < x₁ + t - c - a₁ ∧ x₁ + t - c - a₁ < l₁ ∧
        0 < x₁ + T - a₁ ∧ x₁ + T - a₁ < l₁ ∧
        0 < x₂ + t - c - a₂ ∧ x₂ + t - c - a₂ < l₂ ∧
        0 < x₂ + T - a₂ ∧ x₂ + T - a₂ < l₂ ∧
        Smallest D₁ (b + c) l₁ (x₁ + t - c - a₁) (x₁ + T - a₁) ∧
        Smallest D₂ (b + c) l₂ (x₂ + t - c - a₂) (x₂ + T - a₂) ∧
        let U := c + max l₁ l₂ + 1
        let B₁ := H₁.pair.turn.board (0 + c) H₁.lists.reach
        let B₂ := H₂.pair.turn.board (0 + c) H₂.lists.reach
        (∑ u ∈ Finset.range U,
          B₁.arms z₁ T t (x₁ + t - c - a₁) (x₁ + T - a₁) u) =
        ∑ u ∈ Finset.range U, B₂.arms z₂ T t (x₂ + t - c - a₂) (x₂ + T - a₂) u := by
  obtain ⟨a₁, l₁, D₁, D₁', a₂, l₂, D₂, D₂', H₁, H₂, z₁, z₂, z₁eq, z₂eq,
    zsame, i₁0, i₁l, j₁0, j₁l, i₂0, i₂l, j₂0, j₂l, ei₁, ej₁, ei₂, ej₂, sm₁, sm₂⟩ :=
    exists_long_test_pair h S growth place fit₁ fit₂ I₁0 I₁N J₁0 J₁N I₂0 I₂N J₂0 J₂N same
  have localoff : t = T → ((x₁ + t - c - a₁ : ℕ) : ZMod b) ≠ 0 := by
    intro tT zero
    apply off tT
    have ale : a₁ ≤ x₁ + t - c := by omega
    have az : (a₁ : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 H₁.offset
    rw [Nat.cast_sub ale, az, sub_zero] at zero
    exact zero
  have eq := H₁.test_ordered_equal H₂ growth Tc t0 tb i₁0 i₁l j₁0 j₁l
    i₂0 i₂l j₂0 j₂l ei₁ ej₁ ei₂ ej₂ zsame localoff
  exact ⟨a₁, l₁, D₁, D₁', a₂, l₂, D₂, D₂', H₁, H₂, z₁, z₂, z₁eq, z₂eq, zsame,
    i₁0, i₁l, j₁0, j₁l, i₂0, i₂l, j₂0, j₂l, sm₁, sm₂, eq⟩

omit [NeZero b] [NeZero d] in
/-- A local strict-domain condition has exactly the shape required by the checked
moving-arm comparison, with the original local row and column unchanged. -/
theorem LongTestDomain.deepest {h : Coequal F G N}
    {a l I J : ℕ} {D D' : Diagram} (H : LongTestDomain h b c d Fu a l D D')
    (small : Smallest D (b + c) l I J) :
    ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w →
      ¬ (p < I ∧ I < p + w ∧ p < J ∧ J < p + w) := by
  intro p w pos proper wide inside
  exact small p w pos (by rw [← H.pair.span_left]; exact proper) wide
    ⟨⟨inside.1, inside.2.1⟩, inside.2.2.1, inside.2.2.2⟩

omit [NeZero b] [NeZero d] in
/-- A concrete obstruction to one common deepest domain for two lifts: if one tested row
and the shared column lie strictly inside a wide child but the other tested row is outside
that child, the parent is not deepest for the first lift and that child is not a strict
domain for the second. No unproved relocation is used to identify the two tests. -/
theorem LongTestDomain.split_lifts {h : Coequal F G N}
    {a l I₁ I₂ J p w : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D')
    (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w)
    (first : p < I₁ ∧ I₁ < p + w) (col : p < J ∧ J < p + w)
    (second : I₂ ≤ p ∨ p + w ≤ I₂) :
    ¬ Smallest D (b + c) l I₁ J ∧ ¬ (p < I₂ ∧ I₂ < p + w) := by
  constructor
  · intro small
    exact small p w pos (by rw [← H.pair.span_left]; exact proper) wide ⟨first, col⟩
  · omega

omit [NeZero b] [NeZero d] in
/-- Root-boundary sites are explicitly classified rather than included in strict selection. -/
theorem long_test_root_boundary {I J : ℕ} (Ile : I ≤ N) (Jle : J ≤ N) :
    (I = 0 ∨ I = N ∨ J = 0 ∨ J = N) ∨ (0 < I ∧ I < N ∧ 0 < J ∧ J < N) := by
  omega

omit [NeZero b] [NeZero d] in
/-- Crossing an actual domain cut is a canonical zero, but this says nothing about an
entry at the cut itself. -/
theorem long_test_cut_crossing {h : Coequal F G N} {a l : ℕ} {D D' : Diagram}
    (H : LongTestDomain h b c d Fu a l D D') {x j : ℕ}
    (xj : x < j) (jN : j ≤ N)
    (crossing : (x < a ∧ a < j) ∨ (x < a + l ∧ a + l < j)) :
    domEntry (b + c) F h.left x j = 0 :=
  H.cross x j xj jN crossing

end SkewExistenceAyb.Offsets
