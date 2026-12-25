/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongPlacement
import SkewExistenceAyb.Offsets.RetainedDiagonal
import SkewExistenceAyb.Offsets.Strips
import SkewExistenceAyb.Slab.FirstStrip
import SkewExistenceAyb.CutDomains.DiagonalStrip

/-!
# The first and last strips of a long placement

The first-strip comparison of `lem:two-offsets` uses the common low units of the word and
of the designated long item. The pieces opened in the strip match through their actual
closings by `lem:first-coefficient`; the final strip is the genuine turned comparison.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F G D : Diagram} {N b c d a l : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

/-- A proper item opening before `b` in the word has width at most `b+c`.
At `d=b` even width `b` is impossible in this strip. -/
theorem long_initial_piece_bound (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) {x j : ℕ}
    (pos : IsPositiveItem (wordX F) (wordY F) x j) (proper : j < N) (xb : x < b) :
    j - x ≤ b + c ∧ (d = b → j - x < b) := by
  obtain ⟨E, J⟩ := exists_itemOf h.left pos (h.span_left ▸ proper)
  have hp : IsPositiveItem (wordX F) (wordY F) x (x + (j - x)) := by
    rwa [Nat.add_sub_cancel' pos.lt.le]
  refine ⟨?_, ?_⟩
  · by_contra! bad
    have ax := (long_item_alignment h S growth J hp bad).1
    exact (not_le_of_gt xb) (Nat.le_of_dvd pos.one_le ax)
  · intro eq
    by_contra! bad
    obtain ⟨-, -, B, lead⟩ := long_item_measurements h S
    have ax := (lead.proper_alignment J hp (by omega)).1
    rw [eq] at ax
    exact (not_le_of_gt xb) (Nat.le_of_dvd pos.one_le ax)

omit [NeZero b] in
/-- Both directions of the first-strip piece correspondence, with actual closings and
physical shifted letters, not just low potentials. -/
theorem long_opening_pieces (h : Coequal F G N) (I : ItemOf F a l D) (bl : b ≤ l)
    (ν : ∀ t, 0 < t → t < b → coeff t (I.nu h.left) = 0)
    (μ : ∀ t, 0 < t → t < b → coeff t (I.mu h.left) = 0)
    {x j : ℕ} (xb : x < b) :
    (IsPositiveItem (wordX F) (wordY F) x j →
      IsPositiveItem (wordX D) (wordY D) x j ∧ j < l ∧
      ∀ i ≤ j, wordX F (a + i) = wordX F i ∧ wordY F (a + i) = wordY F i) ∧
    (IsPositiveItem (wordX D) (wordY D) x j → j < l →
      IsPositiveItem (wordX F) (wordY F) x j ∧
      ∀ i ≤ j, wordX F (a + i) = wordX F i ∧ wordY F (a + i) = wordY F i) := by
  have inword := h.span_left ▸ I.lt_span
  have U := commonUnits_item (g := b) (n := b) I h.left ν μ le_rfl
  have J := Slab.items_of_strip (e := j) h.left h.span_left I.connected I.span_eq (by omega) bl
    (fun i hi => (U.left i hi).symm) xb
  constructor
  · intro p
    obtain ⟨p', jl, eq⟩ := J.1 p
    exact ⟨p', jl, fun i ij => ⟨(I.wordX_eq i (by omega)).symm.trans (eq i ij).1,
      (I.wordY_eq i (by omega)).symm.trans (eq i ij).2⟩⟩
  · intro p jl
    obtain ⟨p', eq⟩ := J.2 p jl
    exact ⟨p', fun i ij => ⟨(I.wordX_eq i (by omega)).symm.trans (eq i ij).1,
      (I.wordY_eq i (by omega)).symm.trans (eq i ij).2⟩⟩

omit [NeZero b] in
/-- The corresponding last-strip statement: every piece, viewed from its actual opening
in the turned word, agrees through its true closing with the copy shifted by the right margin. -/
theorem long_closing_pieces (h : Coequal F G N) (I : ItemOf F a l D) (bl : b ≤ l)
    (ν : ∀ t, 0 < t → t < b → coeff t (I.nu h.left) = 0)
    (μ : ∀ t, 0 < t → t < b → coeff t (I.mu h.left) = 0)
    {x j : ℕ} (xb : x < b) :
    let R := N - (a + l)
    (IsPositiveItem (wordX (rotate F)) (wordY (rotate F)) x j →
      IsPositiveItem (wordX (rotate D)) (wordY (rotate D)) x j ∧ j < l ∧
      ∀ i ≤ j, wordX (rotate F) (R + i) = wordX (rotate F) i ∧
        wordY (rotate F) (R + i) = wordY (rotate F) i) ∧
    (IsPositiveItem (wordX (rotate D)) (wordY (rotate D)) x j → j < l →
      IsPositiveItem (wordX (rotate F)) (wordY (rotate F)) x j ∧
      ∀ i ≤ j, wordX (rotate F) (R + i) = wordX (rotate F) i ∧
        wordY (rotate F) (R + i) = wordY (rotate F) i) := by
  refine long_opening_pieces h.rot (I.turn h.left h.span_left) bl μ ?_ xb
  intro t t0 tb
  change coeff t (uS (isConnectedSkew_rotate (isConnectedSkew_rotate I.connected)) *
    (uS (isConnectedSkew_rotate (isConnectedSkew_rotate h.left)))⁻¹) = 0
  rw [rotate_rotate_uS, rotate_rotate_uS]
  exact ν t t0 tb

/-- A translated first-strip entry agrees with the original entry up to and including the
actual closing. All positive reaches are covered at the first period; in proper growth the
initial pass uses `c<T`. -/
theorem long_opening_entry (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I : ItemOf F a l D) (bl : b ≤ l)
    (ν : ∀ t, 0 < t → t < b → coeff t (I.nu h.left) = 0)
    (μ : ∀ t, 0 < t → t < b → coeff t (I.mu h.left) = 0)
    {x T : ℕ} (x0 : 0 < x) (xb : x < b) (T0 : 0 < T) (test : c < T ∨ d = b)
    (fit : a + x + T ≤ N) :
    entryAt h.left h.span_left T x = entryAt h.left h.span_left T (a + x) := by
  have inword := h.span_left ▸ I.lt_span
  have U := commonUnits_item (g := b) (n := b) I h.left ν μ le_rfl
  have u := fun k hk => (U.left k hk).symm
  have ur := fun k hk => (U.right k hk).symm
  have bound : ∀ {i j}, IsPositiveItem (wordX D) (wordY D) i j → i < b → j < l →
      j - i ≤ b + c ∧ (d = b → j - i < b) := by
    intro i j p ib jl
    have root := (long_opening_pieces h I bl ν μ ib).2 p jl
    exact long_initial_piece_bound h S growth root.1 (by omega) ib
  rw [entryAt_eq h.left h.span_left (by omega), entryAt_eq h.left h.span_left fit]
  rcases test with Tc | db
  · exact Slab.first_strip_copy_all h.left h.span_left I bl u ur
      (fun i j p ib jl => (bound p ib jl).1) x0 xb T0 (by omega) fit
  · exact Slab.first_strip_copy_all h.left h.span_left I bl u ur
      (fun i j p ib jl => (Nat.le_sub_one_of_lt ((bound p ib jl).2 db))) x0 xb T0 (by omega) fit

/-- The translated entry of the final strip, at the right margin of the long item.
Both ends in this comparison are real positions of the original word. -/
theorem long_closing_entry (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I : ItemOf F a l D) (bl : b ≤ l)
    (ν : ∀ t, 0 < t → t < b → coeff t (I.nu h.left) = 0)
    (μ : ∀ t, 0 < t → t < b → coeff t (I.mu h.left) = 0)
    {x T : ℕ} (T0 : 0 < T) (test : c < T ∨ d = b) (fit : x + T < N)
    (strip : N < x + T + b) (room : N - (a + l) ≤ x) :
    entryAt h.left h.span_left T x = entryAt h.left h.span_left T (x - (N - (a + l))) := by
  let R := N - (a + l)
  let y := N - (x + T)
  have eq := long_opening_entry h.rot (shorter_lists_rot h S) (offsetGrowth_neg growth)
    (I.turn h.left h.span_left) bl μ (by
      intro t t0 tb
      change coeff t (uS (isConnectedSkew_rotate (isConnectedSkew_rotate I.connected)) *
        (uS (isConnectedSkew_rotate (isConnectedSkew_rotate h.left)))⁻¹) = 0
      rw [rotate_rotate_uS, rotate_rotate_uS]
      exact ν t t0 tb) (x := y) (by dsimp [y]; omega) (by dsimp [y]; omega) T0 test
      (by dsimp [y, R] at *; omega)
  rw [entryAt_turn h.left h.span_left h.rot.left h.rot.span_left (by dsimp [y]; omega),
      entryAt_turn h.left h.span_left h.rot.left h.rot.span_left (by dsimp [y]; omega),
      show N - y - T = x by dsimp [y]; omega,
      show N - (N - (a + l) + y) - T = x - R by dsimp [y, R] at *; omega] at eq
  exact eq

/-- In the calibrated near strip, the ambient kernel equals the intrinsic one. The proof
uses the width bound only on the first pieces, so other wide items in the domain are allowed. -/
theorem long_opening_intrinsic (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I : ItemOf F a l D) (bl : b ≤ l)
    (ν : ∀ t, 0 < t → t < b → coeff t (I.nu h.left) = 0)
    (μ : ∀ t, 0 < t → t < b → coeff t (I.mu h.left) = 0)
    {x T : ℕ} (x0 : 0 < x) (xb : x < b) (test : c < T ∨ d = b) (fit : x + T < l) :
    entryAt h.left h.span_left T (a + x) = entryAt I.connected I.span_eq T x := by
  let y := l - (x + T)
  have itemFit := h.span_left ▸ I.lt_span
  have bnd : ∀ q, x + T + b ≤ q → q ≤ l → ent (cM I.connected I.span_eq) x (l - q) = 0 := by
    intro q qx ql
    rcases ql.eq_or_lt with rfl | ql
    · simpa only [Nat.sub_self] using ent_cM_col_zero I.connected I.span_eq x
    by_contra nz
    obtain ⟨i, j, ix, qj, pos, jl⟩ :=
      exists_item_of_cM_ne_zero I.connected I.span_eq x0 (by omega : x < q) ql nz
    have jl' := I.span_eq ▸ jl
    have ib : i < b := by omega
    have cp := long_opening_pieces h I bl ν μ (x := i) (j := j) ib
    have w := long_initial_piece_bound h S growth (cp.2 pos jl').1 (by omega) ib
    exact test.elim (fun e => by omega) (fun e => by have := w.2 e; omega)
  have eq := I.local_block h.left h.span_left (x := x) (y := y) (by omega) (by dsimp [y]; omega)
  rw [entryAt_eq h.left h.span_left (by omega), entryAt_eq I.connected I.span_eq fit.le,
    show a + x + T = a + l - y by dsimp [y]; omega, eq,
    sum_eq_single_of_mem x (self_mem_range_succ _), sum_eq_single_of_mem y (self_mem_range_succ _)]
  · rw [Nat.sub_self, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu I h.left).1,
      (constantCoeff_nu I h.left).2, one_mul, one_mul, ite_eq_right (fun p => x0.ne' p.1), sub_zero]
  · intro q hq qy
    have qy' := mem_range.mp hq
    rw [ite_eq_right (fun p => x0.ne' p.1), sub_zero]
    by_cases dqb : y - q < b
    · rw [μ _ (by omega) dqb, mul_zero, zero_mul]
    · have e := bnd (l - q) (by dsimp [y] at *; omega) (by omega)
      rw [show l - (l - q) = q by dsimp [y] at qy'; omega] at e
      rw [e, mul_zero]
  · intro p hp px
    have pl := mem_range.mp hp
    exact sum_eq_zero fun q _ => by rw [ν _ (by omega) (by omega), zero_mul, zero_mul]

/-- The diagonal opening strip at the least period is included, even at a cut of the word. -/
theorem long_opening_diagonal (h : Coequal F G N) (S : ShorterLists h 0 b c b Fu)
    (I : ItemOf F a l D) (bl : b < l)
    (ν : ∀ t, 0 < t → t < b → coeff t (I.nu h.left) = 0)
    (μ : ∀ t, 0 < t → t < b → coeff t (I.mu h.left) = 0)
    {x : ℕ} (x0 : 0 < x) (xb : x < b) :
    entryAt h.left h.span_left 0 x = entryAt h.left h.span_left 0 (a + x) := by
  have itemFit := h.span_left ▸ I.lt_span
  have U := commonUnits_item (g := b) (n := b) I h.left ν μ le_rfl
  have loc := long_opening_intrinsic h S OffsetGrowth.base I bl.le ν μ x0 xb (Or.inr rfl)
    (T := 0) (by omega)
  have diag := CutDomains.diag_of_units h.left I.connected h.span_left I.span_eq (by omega) bl
    (fun t ht => (U.left t ht).symm) (fun t ht => (U.right t ht).symm)
    (fun i w ip fit ib => by
      have e := (long_initial_piece_bound h S OffsetGrowth.base ip fit ib).2 rfl
      simpa only [Nat.add_sub_cancel_left] using e) xb
  rw [entryAt_eq h.left h.span_left (by omega), entryAt_eq I.connected I.span_eq (by omega),
    Nat.add_zero, Nat.add_zero] at loc
  rw [entryAt_eq h.left h.span_left (by omega), entryAt_eq h.left h.span_left (by omega),
    Nat.add_zero, Nat.add_zero, loc]
  exact diag.symm

/-- The long opening relocation is an equality of **deepest-domain** entries, not just
an equality on the ambient matrix. In the translated strip no wider child contains the interval. -/
theorem long_opening_domain_entry (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I : ItemOf F a l D)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (long : b + c < l)
    {x T : ℕ} (x0 : 0 < x) (xb : x < b) (T0 : 0 < T) (test : c < T ∨ d = b)
    (fit : x + T < l) :
    domEntry (b + c) F h.left x (x + T) = domEntry (b + c) F h.left (a + x) (a + x + T) := by
  obtain ⟨-, -, bl, ν, μ⟩ := long_item_alignment h S growth I pos long
  have nbl : b ≤ l := by omega
  have hfit : a + l < N := h.span_left ▸ I.lt_span
  have top : ∀ p w, ¬Wide F (b + c) x (x + T) p w := by
    intro p w hW
    have width := (long_initial_piece_bound h S growth hW.1 (h.span_left ▸ hW.2.1)
      (lt_of_le_of_lt hW.2.2.2.1 xb)).1
    exact (not_le_of_gt hW.2.2.1) (by simpa only [Nat.add_sub_cancel_left] using width)
  have inside : ∀ p w, ¬Wide D (b + c) x (x + T) p w := by
    intro p w hW
    have p' := (long_opening_pieces h I nbl ν μ
      (lt_of_le_of_lt hW.2.2.2.1 xb)).2 hW.1 (I.span_eq ▸ hW.2.1)
    have bound := (long_initial_piece_bound h S growth p'.1 (by
      have q := I.span_eq ▸ hW.2.1
      omega) (lt_of_le_of_lt hW.2.2.2.1 xb)).1
    exact (not_le_of_gt hW.2.2.1) (by simpa only [Nat.add_sub_cancel_left] using bound)
  have wide : Wide F (b + c) (a + x) (a + x + T) a l :=
    ⟨pos, I.lt_span, long, by omega, by omega⟩
  have J := itemWord_spec h.left wide.1 wide.2.1
  rw [domEntry_root h.left h.span_left top, domEntry_item h.left (by omega) wide,
    show a + x - a = x by omega, show a + x + T - a = x + T by omega,
    domEntry_congr J.connected I.connected J.span_eq I.span_eq (fun k hk => ?_) (by omega),
    domEntry_root I.connected I.span_eq inside]
  swap
  · exact ⟨(J.wordX_eq k hk).trans (I.wordX_eq k hk).symm,
      (J.wordY_eq k hk).trans (I.wordY_eq k hk).symm⟩
  have eq₁ := long_opening_entry h S growth I nbl ν μ x0 xb T0 test (by omega)
  have eq₂ := long_opening_intrinsic h S growth I nbl ν μ x0 xb test fit
  have eq := eq₁.trans eq₂
  rwa [entryAt_eq h.left h.span_left (by omega), entryAt_eq I.connected I.span_eq fit.le] at eq

/-- A right-strip relocation also compares the entries in the two actual deepest domains. -/
theorem long_closing_domain_entry (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I : ItemOf F a l D)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (long : b + c < l)
    {x T : ℕ} (T0 : 0 < T) (test : c < T ∨ d = b)
    (inside : x + T < N) (strip : N < x + T + b)
    (fit : N - x < l) (margin : N - (a + l) ≤ x) :
    domEntry (b + c) F h.left x (x + T) =
      domEntry (b + c) F h.left (x - (N - (a + l))) (x - (N - (a + l)) + T) := by
  let R := N - (a + l)
  let y := N - (x + T)
  have ww : Wide F (b + c) a (a + l) a l := ⟨pos, I.lt_span, long, le_rfl, le_rfl⟩
  have eq := long_opening_domain_entry h.rot (shorter_lists_rot h S) (offsetGrowth_neg growth)
    (I.turn h.left h.span_left) ((ww.turn h.left h.span_left).1) long (x := y)
    (by dsimp [y]; omega) (by dsimp [y]; omega) T0 test (by dsimp [y]; omega)
  have e₁ : y + T = N - x := by dsimp [y]; omega
  have e₂ : R + y = N - (x - R + T) := by dsimp [y]; omega
  have e₃ : R + y + T = N - (x - R) := by dsimp [y]; omega
  rw [e₁, show (N - (a + l)) + y + T = R + y + T from rfl, e₃,
    show (N - (a + l)) + y = R + y from rfl, e₂,
    domEntry_rotate h.left h.span_left (by omega : x < x + T) (by omega),
    domEntry_rotate h.left h.span_left (by omega : x - R < x - R + T) (by omega)] at eq
  exact eq

/-- The opening fixed arm can be read in the long domain or the root: its support lies in
the copied strip, including the diagonal when the least step is used. -/
theorem long_fixed_open (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I : ItemOf F a l D) (bl : b < l)
    (ν : ∀ t, 0 < t → t < b → coeff t (I.nu h.left) = 0)
    (μ : ∀ t, 0 < t → t < b → coeff t (I.mu h.left) = 0)
    {t U : ℕ} (tb : t ≤ b) (Ut : U ≤ t) (diag : U = 0 → t < b)
    (test : c < U ∨ d = b) :
    entryAt h.left h.span_left U (t - U) = entryAt I.connected I.span_eq U (t - U) := by
  let x := t - U
  have il := h.span_left ▸ I.lt_span
  have xt : x + U = t := by dsimp [x]; omega
  have xb : x < b := by
    dsimp [x]
    by_cases U0 : U = 0
    · have := diag U0
      omega
    · omega
  by_cases x0 : x = 0
  · change entryAt h.left h.span_left U x = entryAt I.connected I.span_eq U x
    rw [x0, entryAt_eq h.left h.span_left (by omega), entryAt_eq I.connected I.span_eq (by omega),
      ent_cM_row_zero, ent_cM_row_zero]
  have inside := long_opening_intrinsic h S growth I bl.le ν μ (Nat.pos_of_ne_zero x0) xb test
    (by omega : x + U < l)
  by_cases U0 : U = 0
  · have db : d = b := test.resolve_left (by omega)
    subst d
    subst U
    exact (long_opening_diagonal h S I bl ν μ (Nat.pos_of_ne_zero x0) xb).trans inside
  · exact (long_opening_entry h S growth I bl.le ν μ (Nat.pos_of_ne_zero x0) xb
      (Nat.pos_of_ne_zero U0) test (by omega)).trans inside

/-- The closing fixed arm uses the same root and intrinsic entries, by turning the two
actual words rather than reflecting a cropped square. -/
theorem long_fixed_close (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I : ItemOf F a l D) (bl : b < l)
    (ν : ∀ t, 0 < t → t < b → coeff t (I.nu h.left) = 0)
    (μ : ∀ t, 0 < t → t < b → coeff t (I.mu h.left) = 0)
    {t U : ℕ} (tb : t ≤ b) (Ut : U ≤ t) (diag : U = 0 → t < b)
    (test : c < U ∨ d = b) :
    entryAt h.left h.span_left U (N - t) = entryAt I.connected I.span_eq U (l - t) := by
  have il := h.span_left ▸ I.lt_span
  have e := long_fixed_open h.rot (shorter_lists_rot h S) (offsetGrowth_neg growth)
    (I.turn h.left h.span_left) bl μ (by
      intro k k0 kb
      change coeff k (uS (isConnectedSkew_rotate (isConnectedSkew_rotate I.connected)) *
        (uS (isConnectedSkew_rotate (isConnectedSkew_rotate h.left)))⁻¹) = 0
      rw [rotate_rotate_uS, rotate_rotate_uS]
      exact ν k k0 kb) tb Ut diag test
  rw [entryAt_turn h.left h.span_left h.rot.left h.rot.span_left (by omega),
    entryAt_turn I.connected I.span_eq (isConnectedSkew_rotate I.connected)
      (span_rotate.trans I.span_eq) (by omega),
    show N - (t - U) - U = N - t by omega,
    show l - (t - U) - U = l - t by omega] at e
  exact e

/-- In the long wing, canonical high entries relocate into the central window.
An actual end axis remains zero, and a padded interval is moved across the actual end cut. -/
theorem long_domain_relocation (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (I : ItemOf F a l D)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (long : b + c < l)
    (left : 2 * b ≤ a) (right : a + l + 2 * b ≤ N) :
    PairReloc N b c (fun T x => domEntry (b + c) F h.left x (x + T)) := by
  intro T Tc short x xn
  let R := N - (a + l)
  have Rbig : 2 * b ≤ R := by dsimp [R]; omega
  have c0 := S.width
  obtain ⟨da, lc, bl, -, -⟩ := long_item_alignment h S growth I pos long
  have phase : (N : ZMod b) = c := (long_item_measurements h S).1
  have a0 := (ZMod.natCast_eq_zero_iff _ _).2 da
  have R0 : (R : ZMod b) = 0 := by
    dsimp [R]
    rw [Nat.cast_sub (by omega), Nat.cast_add, a0, zero_add, lc, phase, sub_self]
  have axis : ∀ x, N ≤ x + T → domEntry (b + c) F h.left x (x + T) = 0 := by
    intro x xe
    rw [domEntry_root h.left h.span_left (fun p w W => by
      have pe := h.span_left ▸ W.2.1
      have := W.2.2.2.2
      omega), Nat.sub_eq_zero_of_le xe]
    exact ent_cM_col_zero h.left h.span_left _
  have T0 : 0 < T := by omega
  rcases Nat.eq_zero_or_pos x with rfl | xp
  · let z := a + l - c
    have zT : z + T ≤ N := by dsimp [z]; omega
    have zero : domEntry (b + c) F h.left z (z + T) = 0 := by
      rw [domEntry_root h.left h.span_left (fun p w W => by
        have a1 := W.2.2.2.1
        have a2 := W.2.2.2.2
        have p' := W.1.above (a + l) (by dsimp [z] at a1; omega) (by dsimp [z] at a2; omega)
        change 1 < heightB F (a + l) at p'
        rw [I.cut_right.2] at p'
        omega)]
      exact cM_eq_zero_of_cut h.left h.span_left I.cut_right
        (by dsimp [z]; omega) (by dsimp [z]; omega) zT
    refine ⟨z, ⟨by dsimp [z]; omega, by dsimp [z]; omega⟩, ?_, ?_⟩
    · dsimp [z]
      rw [Nat.cast_sub (by omega), Nat.cast_add, a0, zero_add, lc, sub_self, Nat.cast_zero]
    · change domEntry (b + c) F h.left z (z + T) = domEntry (b + c) F h.left 0 (0 + T)
      rw [zero, Nat.zero_add, domEntry_root h.left h.span_left (fun p w W => by
        have := W.1.one_le
        have := W.2.2.2.1
        omega)]
      exact (ent_cM_row_zero h.left h.span_left _).symm
  by_cases xb : x < b
  · refine ⟨a + x, ⟨by omega, by omega⟩, by rw [Nat.cast_add, a0, zero_add], ?_⟩
    exact (long_opening_domain_entry h S growth I pos long xp xb T0 (Or.inl Tc) (by omega)).symm
  by_cases center : x + T + b ≤ N
  · exact ⟨x, ⟨by omega, center⟩, rfl, rfl⟩
  have Rx : R ≤ x := by dsimp [R] at *; omega
  have eq : ((x - R : ℕ) : ZMod b) = x := by rw [Nat.cast_sub Rx, R0, sub_zero]
  have wfit : InWindow N b T (x - R) := ⟨by dsimp [R] at *; omega, by omega⟩
  refine ⟨x - R, wfit, eq, ?_⟩
  by_cases in_ : x + T < N
  · exact (long_closing_domain_entry h S growth I pos long T0 (Or.inl Tc) in_ (by omega)
      (by dsimp [R] at *; omega) Rx).symm
  have old := axis x (by omega)
  change domEntry (b + c) F h.left (x - R) (x - R + T) = domEntry (b + c) F h.left x (x + T)
  rw [old]
  by_cases final : x + T = N
  · have rel : x - R + T = a + l := by dsimp [R] at *; omega
    have hW : Wide F (b + c) (x - R) (x - R + T) a l :=
      ⟨pos, I.lt_span, long, by dsimp [R] at *; omega, by rw [rel]⟩
    let J := itemWord_spec h.left hW.1 hW.2.1
    rw [domEntry_item h.left (by omega) hW]
    conv_lhs => arg 5; rw [rel, Nat.add_sub_cancel_left]
    rw [domEntry_root J.connected J.span_eq (fun p w W => by
        have pe := J.span_eq ▸ W.2.1
        have := W.2.2.2.2
        omega), Nat.sub_self]
    exact ent_cM_col_zero J.connected J.span_eq _
  · have wfit' := wfit.2
    have hcross : a + l < x - R + T := by dsimp [R] at *; omega
    rw [domEntry_root h.left h.span_left (fun p w W => by
      have a1 := W.2.2.2.1
      have a2 := W.2.2.2.2
      have p' := W.1.above (a + l) (by dsimp [R] at *; omega) (by omega)
      change 1 < heightB F (a + l) at p'
      rw [I.cut_right.2] at p'
      omega)]
    exact cM_eq_zero_of_cut h.left h.span_left I.cut_right
      (by dsimp [R] at *; omega) hcross (by omega)

/-- The fixed reference before the opening strip is a crossing of a true cut. The witness
belongs to the root domain, even when the shortened placement is read in a long item. -/
theorem long_domain_zero_reference (h : Coequal F G N) (I : ItemOf F a l D)
    (ba : b ≤ a) (ab : b ∣ a) (tail : a + c ≤ N) :
    PairZero N b c (fun T x => domEntry (b + c) F h.left x (x + T)) := by
  intro T t t0 tb tT
  let r := ((t : ZMod b) - T).val
  let z := a - b + r
  have rb : r < b := ZMod.val_lt _
  have rz : (r : ZMod b) = (t : ZMod b) - T := ZMod.natCast_zmod_val _
  have grid : ((a - b : ℕ) : ZMod b) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_sub ab dvd_rfl)
  have cross : b ≤ r + T := by
    have eq : ((r + T - t : ℕ) : ZMod b) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, rz]
      ring
    have := Nat.le_of_dvd (by omega : 0 < r + T - t) ((ZMod.natCast_eq_zero_iff _ _).1 eq)
    omega
  have zcut : z ≤ a - 1 := by dsimp [z]; omega
  have jcut : a - 1 < z + T := by dsimp [z]; omega
  refine ⟨z, by dsimp [z]; omega, by dsimp [z]; rw [Nat.cast_add, grid, zero_add, rz], ?_⟩
  change domEntry (b + c) F h.left z (z + T) = 0
  rw [domEntry_root h.left h.span_left (fun p w W => by
    have pz := W.2.2.2.1
    have wj := W.2.2.2.2
    have upper := W.1.above (a - 1) (by omega) (by omega)
    change 1 < heightB F (a - 1) at upper
    rw [I.cut_left.2] at upper
    omega)]
  by_cases end_ : z + T ≤ N
  · exact cM_eq_zero_of_cut h.left h.span_left I.cut_left zcut jcut end_
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    exact ent_cM_col_zero h.left h.span_left _

omit [NeZero b] in
/-- The canonical domain convention removes all larger strict reaches. This is a statement
about `domEntry`, not an assertion that the raw matrix of the root has no large entries. -/
theorem long_canonical_large (hA : IsConnectedSkew F) (hN : span F = N) {T x : ℕ}
    (big : b + c < T) : domEntry (b + c) F hA x (x + T) = 0 := by
  by_cases fit : x + T ≤ N
  · exact domEntry_large hA (by rwa [hN]) (by omega)
  · rw [domEntry_root hA hN (fun p w W => by
      have plen := hN ▸ W.2.1
      have := W.2.2.2.2
      omega), Nat.sub_eq_zero_of_le (by omega)]
    exact ent_cM_col_zero hA hN _

end SkewExistenceAyb.Offsets
