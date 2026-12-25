/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.Twin

/-!
# The cuts after and before the heads in every domain

* `dclear_cut`: a domain has a cut at a column `i b + c` which no item of width at least `b + c`
  reaches, given the opening zeros.
* `open_zero`: the opening zeros, from the free closings of the turned domain.
* `Twin.cut_after`, `Twin.cut_before`: a domain has a cut after the head `i`, resp. before it,
    unless
  an item of width at least `b + c` passes through that position.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes

variable {F G D D' E E' : Diagram} {N b c A C len o : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
  {k : Coequal D D' len} {kr : ∀ i j, i + j + 0 < len → SkewExistenceAyb.ent k.xM i j = 0}
  {kT : Coequal E E' len} {krT : ∀ i j, i + j + 0 < len → SkewExistenceAyb.ent kT.xM i j = 0}

/-- An item of width at least `b` of a domain starts on the grid and has length `c` mod `b`. -/
theorem domain_aligned (L : LowerFacts (k.board 0 kr) b c B) (cb : c < b)
    (least : ∀ p, Periodic B p → p = 0) {a w : ℕ}
    (pos : IsPositiveItem (wordX D) (wordY D) a (a + w)) (aw : a + w < len) (long : b ≤ w) :
    b ∣ a ∧ (w : ZMod b) = c := by
  obtain ⟨E, hE⟩ := exists_itemWord k.left pos (by rw [k.span_left]; exact aw)
  exact wide_alignment L cb least hE pos long

/-- **A cut at a column** `i b + c` reached by no item of width at least `b + c`, `c = 0`
included, given the opening zeros. -/
theorem dclear_cut (H : CutHeading h hreach b c A C B) (S : Sub h hreach b c B k kr o)
    {i : ℕ} (fit : i * b + c + b ≤ len) (clear : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a +
        w) → a + w < len → b + c ≤ w →
      ¬(a ≤ i * b + c ∧ i * b + c ≤ a + w))
    (openZero : ∀ T, c < T → T < b → 0 < i →
      (k.board 0 kr).ent (i * b : ℕ) (i * b + T : ℕ) = 0) :
    heightB D (i * b + c) = 1 := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have lc : (len : ZMod b) = c := S.facts.span
  have l : (k.board 0 kr).l = len := rfl
  have Jz : ((i * b + c : ℕ) : ZMod b) = c := by
    rw [Nat.cast_add, Nat.cast_mul, self, mul_zero, zero_add]
  have free : Free D len b c (i * b + c) := fun a w pos aw long q =>
    clear a w pos aw long ⟨q.1.le, q.2⟩
  refine cut_of_zero k.left k.span_left (show i * b + c < len by omega) fun x j xi ij jN => ?_
  have e : kap k.left k.span_left x j = (k.board 0 kr).ent x j := by
    change _ = cint (SkewExistenceAyb.ent (cM k.left k.span_left)) x ((len : ℤ) - j)
    rw [kap, cint, ite_eq_left (by omega), show ((x : ℤ)).toNat = x by omega,
      show ((len : ℤ) - j).toNat = len - j by omega]
  rw [e]
  rcases Nat.eq_zero_or_pos x with x0 | x0
  · subst x0
    rw [board_nat jN]
    exact ent_cM_row_zero k.left k.span_left _
  rcases jN.lt_or_eq with jN' | jN'
  swap
  · rw [board_nat jN, jN', Nat.sub_self]
    exact ent_cM_col_zero k.left k.span_left _
  -- no wide item contains an interval across the free column
  have raw : (k.board 0 kr).ent x j = cv k b c x j := by
    refine dboard_eq_cv (by omega) fun p q ep eq pq qN => ?_
    refine draw_none pq qN fun a l pos alN long ap qa => ?_
    obtain ⟨E, hE⟩ := exists_itemWord k.left pos (by rw [k.span_left]; exact alN)
    obtain ⟨d, -⟩ := wide_alignment S.facts cb H.least hE pos (by omega)
    exact clear a l pos alN long.le ⟨by omega, by omega⟩
  rw [raw]
  obtain ⟨T, rfl⟩ : ∃ T, j = x + T := ⟨j - x, by omega⟩
  have T0 : 0 < T := by omega
  rcases lt_or_ge T b with Tb | Tb
  swap
  · by_cases priv : (x : ZMod b) ≠ 0 ∨ (x : ZMod b) + T ≠ c
    · exact dcv_large S H Tb (by omega) priv
    obtain ⟨x1, x2⟩ := not_or.1 priv
    rw [ne_eq, not_not] at x1 x2
    -- an interval from the grid to a closing column, across the free one: only an item of width
    -- at least `b + c` could cover it
    rw [← raw, board_nat jN]
    by_contra nz
    obtain ⟨a, e', ax, je, pos, eN⟩ :=
      exists_item_of_cM_ne_zero k.left k.span_left (u := x) (v := x + T) x0 (by omega) jN' nz
    have ae := pos.lt
    obtain ⟨w, rfl⟩ : ∃ w, e' = a + w := ⟨e' - a, by omega⟩
    rw [k.span_left] at eN
    have short : w < b + c := by
      by_contra n
      exact clear a w pos eN (by omega) ⟨by omega, by omega⟩
    have Tz : (T : ZMod b) = c := by
      have := x2
      have jz : ((x + T : ℕ) : ZMod b) = c := by rwa [Nat.cast_add]
      rwa [Nat.cast_add, x1, zero_add] at jz
    have m : T % b = c % b := (ZMod.natCast_eq_natCast_iff _ _ _).1 Tz
    rw [Nat.mod_eq_of_lt cb, Nat.mod_eq_sub_mod Tb, Nat.mod_eq_of_lt (by omega)] at m
    omega
  by_cases x1 : (x : ZMod b) = 0
  · obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff x b).1 x1
    have ex : x = m * b := by rw [mul_comm]; omega
    have mi : m = i := by
      have h1 : m * b < (i + 1) * b := by rw [Nat.add_mul, one_mul]; omega
      have h2 : i * b < (m + 1) * b := by rw [Nat.add_mul, one_mul]; omega
      have a := Nat.lt_of_mul_lt_mul_right h1
      have c' := Nat.lt_of_mul_lt_mul_right h2
      omega
    subst mi
    have m0 : 0 < m := Nat.pos_of_ne_zero fun z => by rw [z, zero_mul] at ex; omega
    rw [← raw, ex]
    exact openZero T (by omega) Tb m0
  have x2 : (x : ZMod b) + T ≠ c := by
    intro q
    have jz : ((x + T : ℕ) : ZMod b) = c := by rwa [Nat.cast_add]
    have jc : c ≤ x + T := by omega
    obtain ⟨m, hm⟩ : b ∣ x + T - c := by
      refine (ZMod.natCast_eq_zero_iff _ b).1 ?_
      rw [Nat.cast_sub jc, jz, sub_self]
    have ej : x + T = m * b + c := by rw [mul_comm]; omega
    have h1 : i * b < m * b := by omega
    have im : i < m := Nat.lt_of_mul_lt_mul_right h1
    have : (i + 1) * b ≤ m * b := Nat.mul_le_mul_right b im
    rw [Nat.add_mul, one_mul] at this
    omega
  exact dcv_cross H S T0 Tb x1 x2 (by omega) (z := i * b + c) xi (by omega) (Or.inr Jz)

/-- **The opening zeros of a domain**, from the free closing of its turn. -/
theorem open_zero {G' P P' : Diagram} {F' : Diagram} {o' : ℕ} {h' : Coequal F' G' N}
    {hreach' : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h'.xM i j = 0} {B' : ZMod b → HField}
    {kP : Coequal P P' len} {krP : ∀ i j, i + j + 0 < len → SkewExistenceAyb.ent kP.xM i j = 0}
    {A' C' : ℕ} (H' : CutHeading h' hreach' b c A' C' B')
    (T : Sub h' hreach' b c B' kP krP o') (L : LowerFacts (k.board 0 kr) b c B)
    (least : ∀ p, Periodic B p → p = 0)
    (letters : ∀ m ≤ len, wordX P m = wordX (SkewGluing.rotate D) m ∧
      wordY P m = wordY (SkewGluing.rotate D) m)
    {i t : ℕ} (i0 : 0 < i) (fit : i * b + c ≤ len) (ct : c < t) (tb : t < b)
    (clear : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c ≤ w →
      ¬(a ≤ i * b + c ∧ i * b + c ≤ a + w)) :
    (k.board 0 kr).ent (i * b : ℕ) (i * b + t : ℕ) = 0 := by
  have cb := H'.cb
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have lc : (len : ZMod b) = c := L.span
  have bib : b ≤ i * b := Nat.le_mul_of_pos_left b i0
  have sD : span D = len := k.span_left
  have srot : span (SkewGluing.rotate D) = len := span_rotate.trans sD
  have sP : span P = len := kP.span_left
  rcases lt_or_ge len (i * b + t) with p | p
  · exact ent_past (by exact_mod_cast p)
  -- the column of the turned domain
  obtain ⟨m, hm⟩ : b ∣ len - (i * b + c) := by
    refine (ZMod.natCast_eq_zero_iff _ b).1 ?_
    rw [Nat.cast_sub fit, lc, Nat.cast_add, Nat.cast_mul, self, mul_zero, zero_add, sub_self]
  have J' : m * b + c = len - i * b := by rw [mul_comm]; omega
  have free : Free P len b c (m * b + c) := by
    intro a w pos aw long q
    have rot : IsPositiveItem (wordX (SkewGluing.rotate D)) (wordY (SkewGluing.rotate D)) a
        (a + w) := item_of_letters letters aw pos
    have W : Wide (SkewGluing.rotate D) (b + c - 1) a (a + w) a w :=
      ⟨rot, by rw [srot]; exact aw, by omega, le_rfl, le_rfl⟩
    have W' := W.turn (isConnectedSkew_rotate k.left) srot
    have pos' := W'.1
    have aw' := W'.2.1
    rw [SkewGluing.rotate_rotate] at pos' aw'
    rw [sD] at aw'
    obtain ⟨d, e⟩ := domain_aligned L cb least pos' aw' (by omega)
    have az : ((len - (a + w) : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d
    have a1 := pos'.one_le
    refine clear (len - (a + w)) w pos' aw' long ⟨by omega, ?_⟩
    -- the end of the item is beyond the head
    have endz : ((len - (a + w) + w : ℕ) : ZMod b) = c := by rw [Nat.cast_add, az, e, zero_add]
    by_contra n
    have gt : i * b < len - (a + w) + w := by omega
    have : ((len - (a + w) + w - i * b : ℕ) : ZMod b) = c := by
      rw [Nat.cast_sub gt.le, endz, Nat.cast_mul, self, mul_zero, sub_zero]
    have q' := (ZMod.natCast_eq_natCast_iff _ c b).1 (this.trans rfl)
    have := Nat.ModEq.eq_of_lt_of_lt q' (by omega) cb
    omega
  have mfit : m * b + c + b ≤ len := by omega
  have closed := dcv_free_closing H' T t (by omega) tb (by omega) m mfit free
  unfold ClosedAt at closed
  rw [cv_neg (show (c : ℤ) - t < 0 by omega)] at closed
  have turned : (kP.board 0 krP).ent (((m * b + c : ℕ) : ℤ) - t) (m * b + c : ℕ)
      = cv kP b c (((m * b + c : ℕ) : ℤ) - t) (m * b + c : ℕ) := by
    refine dboard_eq_cv (by omega) fun p' q' ep eq pq qN => ?_
    refine draw_none pq qN fun a w pos aw long ap qa => ?_
    exact free a w pos aw long.le ⟨by omega, by omega⟩
  rw [closed, show (((m * b + c : ℕ) : ℤ)) - t = ((len - (i * b + t) : ℕ) : ℤ) by omega,
    J', board_nat (by omega), show len - (len - i * b) = i * b by omega] at turned
  rw [board_nat p]
  have words : cM kP.left kP.span_left = cM (isConnectedSkew_rotate k.left) srot :=
    cM_congr kP.left (isConnectedSkew_rotate k.left) kP.span_left srot letters
  rw [words, cM_rotate_ent k.left k.span_left] at turned
  exact turned

/-- **A cut after the head `i`**, unless an item of width at least `b + c` passes through. -/
theorem Twin.cut_after (W : Twin h hreach b c B k kr o kT krT)
    (H : CutHeading h hreach b c A C B) {i : ℕ} (fit : i * b + c + b ≤ len)
    (out : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c ≤ w →
      ¬(a ≤ i * b + c ∧ i * b + c < a + w)) : heightB D (i * b + c) = 1 := by
  by_cases ends : ∃ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) ∧ a + w = i * b + c
  · obtain ⟨a, w, pos, e⟩ := ends
    rw [← e]
    exact pos.ret
  have clear : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c ≤ w →
      ¬(a ≤ i * b + c ∧ i * b + c ≤ a + w) := fun a w pos aw long q => by
    rcases q.2.lt_or_eq with p | p
    · exact out a w pos aw long ⟨q.1, p⟩
    · exact ends ⟨a, w, pos, p.symm⟩
  refine dclear_cut H W.sub fit clear fun t ct tb i0 => ?_
  have L' : ∀ p, Periodic B p → p = 0 := H.least
  exact open_zero H.turned W.turn W.sub.facts L' W.letters i0 (by omega) ct tb clear

/-- **A cut before the head `i`**, `i > 0`, unless an item of width at least `b + c` passes
through. -/
theorem Twin.cut_before (W : Twin h hreach b c B k kr o kT krT)
    (H : CutHeading h hreach b c A C B) {i : ℕ} (i0 : 0 < i) (fit : i * b + c ≤ len)
    (out : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) → a + w < len → b + c ≤ w →
      ¬(a ≤ i * b - 1 ∧ i * b - 1 < a + w)) : heightB D (i * b - 1) = 1 := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have lc : (len : ZMod b) = c := W.sub.facts.span
  have bib : b ≤ i * b := Nat.le_mul_of_pos_left b i0
  have sD : span D = len := k.span_left
  have srot : span (SkewGluing.rotate D) = len := span_rotate.trans sD
  obtain ⟨m, hm⟩ : b ∣ len - (i * b + c) := by
    refine (ZMod.natCast_eq_zero_iff _ b).1 ?_
    rw [Nat.cast_sub fit, lc, Nat.cast_add, Nat.cast_mul, self, mul_zero, zero_add, sub_self]
  have J' : m * b + c = len - i * b := by rw [mul_comm]; omega
  have mfit : m * b + c + b ≤ len := by omega
  have outT : ∀ a w, IsPositiveItem (wordX E) (wordY E) a (a + w) → a + w < len → b + c ≤ w →
      ¬(a ≤ m * b + c ∧ m * b + c < a + w) := by
    intro a w pos aw long q
    have rot : IsPositiveItem (wordX (SkewGluing.rotate D)) (wordY (SkewGluing.rotate D)) a
        (a + w) := item_of_letters W.letters aw pos
    have Wd : Wide (SkewGluing.rotate D) (b + c - 1) a (a + w) a w :=
      ⟨rot, by rw [srot]; exact aw, by omega, le_rfl, le_rfl⟩
    have W' := Wd.turn (isConnectedSkew_rotate k.left) srot
    have pos' := W'.1
    have aw' := W'.2.1
    rw [SkewGluing.rotate_rotate] at pos' aw'
    rw [sD] at aw'
    have a1 := pos'.one_le
    exact out (len - (a + w)) w pos' aw' long ⟨by omega, by omega⟩
  have cut : heightB E (m * b + c) = 1 := by
    by_cases ends : ∃ a w, IsPositiveItem (wordX E) (wordY E) a (a + w) ∧ a + w = m * b + c
    · obtain ⟨a, w, pos, e⟩ := ends
      rw [← e]
      exact pos.ret
    have clear : ∀ a w, IsPositiveItem (wordX E) (wordY E) a (a + w) → a + w < len → b + c ≤ w →
        ¬(a ≤ m * b + c ∧ m * b + c ≤ a + w) := fun a w pos aw long q => by
      rcases q.2.lt_or_eq with p | p
      · exact outT a w pos aw long ⟨q.1, p⟩
      · exact ends ⟨a, w, pos, p.symm⟩
    refine dclear_cut H.turned W.turn mfit clear fun t ct tb m0 => ?_
    have back : ∀ n ≤ len, wordX D n = wordX (SkewGluing.rotate E) n ∧
        wordY D n = wordY (SkewGluing.rotate E) n := fun n nl => by
      have q := rotate_letters kT.left (isConnectedSkew_rotate k.left) kT.span_left srot
        W.letters n nl
      rw [SkewGluing.rotate_rotate] at q
      exact ⟨q.1.symm, q.2.symm⟩
    exact open_zero H W.sub W.turn.facts (fun p hp => H.least p fun z => neg_injective (hp z))
      back m0 (by omega) ct tb clear
  -- turn the cut back
  have same : heightB E (m * b + c) = heightB (SkewGluing.rotate D) (m * b + c) :=
    Cut.heightB_words (n := len) (fun n nl => W.letters n nl) _ (by omega)
  rw [same, Induction.heightB_rotate k.left (by rw [sD]; omega), sD,
    show len - 1 - (m * b + c) = i * b - 1 by omega] at cut
  exact cut

end SkewExistenceAyb.CutDomains
