/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.DiagonalDescent
import SkewExistenceAyb.CutDomains.ClosingColumn

/-!
# The smallest-domain entries at integer positions, and the free columns

The inputs of `eq:free-closing` for items of any width.

* `cv`: the smallest-domain entry at integer positions, zero off the word.
* `cv_cut`, `cv_large`, `cv_up`, `cv_free`: it vanishes across a cut and at large reach, translates
  by `b` below `b`, and vanishes at large reach into a free column.
* `closeTerm_eq`: at a free column the four families of `eq:padded-arms` are those of these
  entries.
* `cv_next`: the closing column next after a free one, when it is not free; at a leaf this is the
  hypothesis `LeafHeads`.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G : Diagram} {N b c A C T e r x y i m hh J : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- The smallest-domain entry of the word at integer positions, zero off the word. -/
noncomputable def cv (h : Coequal F G N) (b c : ℕ) (x y : ℤ) : HField :=
  if 0 ≤ x ∧ x < y ∧ y ≤ N then domEntry (b + c) F h.left x.toNat y.toNat else 0

/-- The column `J` is free: no item of width at least `b + c` has `J` past its opening and up to its
closing. -/
def Free (F : Diagram) (N b c J : ℕ) : Prop :=
  ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c ≤ l →
    ¬(a < J ∧ J ≤ a + l)

/-- The entry at `(n b + c - T, n b + c)` is that at the column `c`. -/
def ClosedAt (h : Coequal F G N) (b c T n : ℕ) : Prop :=
  cv h b c (((n * b + c : ℕ) : ℤ) - T) (n * b + c : ℕ) = cv h b c ((c : ℤ) - T) c

/-- The four families of `eq:padded-arms` at the closing column `J`, with the smallest-domain
entries. -/
noncomputable def closeTermE (h : Coequal F G N) (b c : ℕ) (Bd : Board HField) (T hh J u : ℕ) :
    HField :=
  (Bd.arm u ((J : ℤ) - T + hh).toNat + Bd.arm u (Bd.l - hh)) * cv h b c ((J : ℤ) - T - u) J
    - (Bd.arm u (Bd.l - J) + Bd.arm u (Bd.l - hh))
      * cv h b c ((J : ℤ) - T + hh) ((J : ℤ) + hh + u)
    + Bd.arm u (Bd.l - J) * cv h b c ((hh : ℤ) - T - u) hh
    - Bd.arm u ((J : ℤ) - T + hh).toNat * cv h b c ((Bd.l : ℤ) - hh) ((Bd.l : ℤ) - hh + T + u)

theorem cv_neg {x y : ℤ} (hx : x < 0) : cv h b c x y = 0 :=
  ite_eq_right fun q => absurd q.1 (not_le.2 hx)

theorem cv_past {x y : ℤ} (hy : (N : ℤ) < y) : cv h b c x y = 0 :=
  ite_eq_right fun q => absurd q.2.2 (not_le.2 hy)

theorem cv_nat (xy : x < y) (yN : y ≤ N) :
    cv h b c x y = domEntry (b + c) F h.left x y := by
  unfold cv
  rw [ite_eq_left ⟨Int.natCast_nonneg x, by exact_mod_cast xy, by exact_mod_cast yN⟩,
    Int.toNat_natCast, Int.toNat_natCast]

/-- The entry vanishes across a cut of the word. -/
theorem cv_cut (cut : heightB F e = 1) (xe : x ≤ e) (ey : e < y) (yN : y ≤ N) :
    cv h b c x y = 0 := by
  rw [cv_nat (by omega) yN, domEntry_root h.left h.span_left fun a l w => ?_]
  · exact cM_eq_zero_of_cut h.left h.span_left ⟨by rw [h.span_left]; omega, cut⟩ xe ey yN
  have := w.2.2.2.1
  have := w.2.2.2.2
  have := w.1.above e (by omega) (by omega)
  change 1 < heightB F e at this
  omega

/-- Long entries with a private endpoint vanish. -/
theorem cv_large (H : CutHeading h hreach b c A C B) (br : b ≤ r) (fit : x + r ≤ N)
    (priv : (x : ZMod b) ≠ 0 ∨ (x : ZMod b) + r ≠ c) : cv h b c x (x + r : ℕ) = 0 := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  rw [cv_nat (by omega) fit]
  refine canon_large_zero (h := h) (hreach := hreach) H.facts cb H.two H.least (by omega) fit ?_
  rwa [Nat.cast_add]

/-- Translation of a private interval of reach below `b` inside the word. -/
theorem cv_up (H : CutHeading h hreach b c A C B) (r0 : 0 < r) (rb : r < b) {z : ℕ}
    (z1 : (z : ZMod b) ≠ 0) (z2 : (z : ZMod b) + r ≠ c) (n : ℕ) (fit : z + n * b + r < N) :
    cv h b c z (z + r : ℕ) = cv h b c (z + n * b : ℕ) (z + n * b + r : ℕ) := by
  rw [cv_nat (by omega) (by omega), cv_nat (by omega) (by omega)]
  induction n with
  | zero => rw [zero_mul, add_zero]
  | succ n ih =>
    rw [Nat.succ_mul] at fit ⊢
    have c1 : ((z + n * b : ℕ) : ZMod b) = z := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    have t := translates_zero H r (z + n * b) r0 rb (by rwa [c1]) (by rwa [c1]) (by omega)
    rw [ih (by omega), t, show z + n * b + b = z + (n * b + b) by omega]

/-- No item of width at least `b + c` reaches the column `c`. -/
theorem free_first (H : CutHeading h hreach b c A C B) : Free F N b c c := by
  intro a l pos alN long q
  have cb := H.cb
  obtain ⟨E, hE⟩ := exists_itemWord h.left pos (by rw [h.span_left]; exact alN)
  obtain ⟨d, -⟩ := wide_alignment H.facts cb H.least hE pos (by omega)
  have := pos.one_le
  have := Nat.le_of_dvd (by omega) d
  omega

/-- **A long entry into a free column vanishes.** -/
theorem cv_free (H : CutHeading h hreach b c A C B) (free : Free F N b c (i * b + c)) (br : b ≤ r)
    (fit : i * b + c ≤ N) : cv h b c (((i * b + c : ℕ) : ℤ) - r) (i * b + c : ℕ) = 0 := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  set J := i * b + c with hJ
  rcases lt_or_ge J r with p | p
  · exact cv_neg (by omega)
  obtain ⟨x, hx⟩ : ∃ x, x + r = J := ⟨J - r, by omega⟩
  rw [show (J : ℤ) - r = (x : ℤ) by omega, ← hx]
  have Jz : (J : ZMod b) = c := by
    rw [hJ, Nat.cast_add, Nat.cast_mul, self, mul_zero, zero_add]
  have sum : (x : ZMod b) + r = c := by rw [← Nat.cast_add, hx, Jz]
  by_cases x1 : (x : ZMod b) ≠ 0
  · exact cv_large H br (by omega) (Or.inl x1)
  rw [not_not] at x1
  have none : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c ≤ l →
      a ≤ x → J ≤ a + l → False := fun a l pos alN long ax Ja =>
    free a l pos alN long ⟨by omega, Ja⟩
  rw [cv_nat (by omega) (by omega), domEntry_root h.left h.span_left fun a l w =>
    none a l w.1 (h.span_left ▸ w.2.1) w.2.2.1.le w.2.2.2.1 (by have := w.2.2.2.2; omega)]
  rcases Nat.eq_zero_or_pos x with x0 | x0
  · rw [x0]
    exact ent_cM_row_zero h.left h.span_left _
  rcases fit.lt_or_eq with xN | xN
  swap
  · rw [show N - (x + r) = 0 by omega]
    exact ent_cM_col_zero h.left h.span_left _
  by_contra ne
  obtain ⟨a, e, ax, Je, pos, eN⟩ :=
    exists_item_of_cM_ne_zero h.left h.span_left (u := x) (v := x + r) x0 (by omega) (by omega) ne
  have ae := pos.lt
  obtain ⟨l, rfl⟩ : ∃ l, e = a + l := ⟨e - a, by omega⟩
  rw [h.span_left] at eN
  have short : l < b + c := by
    by_contra n
    exact none a l pos eN (by omega) ax (by omega)
  -- the reach is congruent to `c` and lies in `[b, b + c)`
  have rz : (r : ZMod b) = c := by rwa [x1, zero_add] at sum
  have m : r % b = c % b := (ZMod.natCast_eq_natCast_iff _ _ _).1 rz
  rw [Nat.mod_eq_of_lt cb, Nat.mod_eq_sub_mod br, Nat.mod_eq_of_lt (by omega)] at m
  omega

/-- A private entry of the word is that of the smallest domain if every wide item around it opens
less than `b` before it. -/
theorem raw_near (H : CutHeading h hreach b c A C B) (x1 : (x : ZMod b) ≠ 0) (xy : x < y)
    (yN : y ≤ N)
    (near : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      a ≤ x → y ≤ a + l → x - a < b) :
    (h.board 0 hreach).ent x y = domEntry (b + c) F h.left x y := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  rw [board_nat yN]
  by_cases wide : ∃ al : ℕ × ℕ, Wide F (b + c) x y al.1 al.2
  swap
  · exact (domEntry_root h.left h.span_left fun a l w => wide ⟨(a, l), w⟩).symm
  obtain ⟨⟨a, l⟩, w⟩ := wide
  have alN : a + l < N := h.span_left ▸ w.2.1
  have long : b + c < l := w.2.2.1
  have ax : a ≤ x := w.2.2.2.1
  have ya : y ≤ a + l := w.2.2.2.2
  have close := near a l w.1 alN long ax ya
  have hD := itemWord_spec h.left w.1 w.2.1
  obtain ⟨ha, -, -, ν1, -⟩ := lower_alignment H.facts cb H.two H.least hD w.1 long
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
  have ax' : a < x := lt_of_le_of_ne ax fun q => x1 (by rw [← q, az])
  rcases ya.lt_or_eq with q | q
  · have := kernel_eq_domEntry (h := h) (hreach := hreach) (a := a) (l := l) (x := x - a)
      (j := y - a) H.facts cb H.two H.least w.1 alN long (by omega) (by omega) (by omega) (by omega)
    rwa [show a + (x - a) = x by omega, show a + (y - a) = y by omega] at this
  have rr : h.ReachLE 0 := fun i j _ _ ij => hreach i j (by omega)
  obtain ⟨E, M, -⟩ := h.reach_match_item rr hD w.1 (by omega)
  have col := kernel_closing_column (h := h) M (y := x - a) (by omega)
  have zero : coeff (x - a) (M.left.nu h.left) = 0 := ν1 (x - a) (by omega) close
  rw [zero, zero_mul, neg_zero, show a + (x - a) = x by omega, ← q] at col
  have dz := dom_closing_column (b := b) (c := c) (h := h) w.1 w.2.1 long (y := x - a) (by omega)
  rw [show a + (x - a) = x by omega, ← q] at dz
  rw [col, dz]

/-- An entry around which there is no wide item. -/
private theorem raw_none (_ : x < y) (yN : y ≤ N)
    (none : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      a ≤ x → y ≤ a + l → False) :
    (h.board 0 hreach).ent x y = domEntry (b + c) F h.left x y := by
  rw [board_nat yN]
  exact (domEntry_root h.left h.span_left fun a l w =>
    none a l w.1 (h.span_left ▸ w.2.1) w.2.2.1 w.2.2.2.1 w.2.2.2.2).symm

/-- An entry of the word at integer positions with `x < y` agrees with `cv` if it does at natural
positions. -/
private theorem board_eq_cv {x y : ℤ} (xy : x < y)
    (nat : ∀ p q : ℕ, x = p → y = q → p < q → q ≤ N →
      (h.board 0 hreach).ent p q = domEntry (b + c) F h.left p q) :
    (h.board 0 hreach).ent x y = cv h b c x y := by
  rcases lt_or_ge x 0 with q | q
  · rw [ent_neg q, cv_neg q]
  rcases lt_or_ge (N : ℤ) y with p | p
  · rw [ent_past (show ((h.board 0 hreach).l : ℤ) < y from p), cv_past p]
  obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = x := ⟨x.toNat, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ, (v : ℤ) = y := ⟨y.toNat, by omega⟩
  rw [← hu, ← hv, cv_nat (by omega) (by omega)]
  exact nat u v hu.symm hv.symm (by omega) (by omega)

/-- **At a free column the four families of `eq:padded-arms` are those of the smallest domain.** -/
theorem closeTerm_eq (H : CutHeading h hreach b c A C B) (T0 : 0 < T) (_ : T < b) (h0 : 0 < hh)
    (hb : hh ≤ b) (Jz : (J : ZMod b) = c) (free : Free F N b c J) (_ : J ≤ N)
    (priv : (c : ZMod b) - T + hh ≠ 0) (u : ℕ) :
    closeTerm (h.board 0 hreach) T hh J u = closeTermE h b c (h.board 0 hreach) T hh J u := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have NL : (N : ZMod b) = c := H.facts.span
  have lN : (h.board 0 hreach).l = N := rfl
  have aligned : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      b ∣ a ∧ (l : ZMod b) = c ∧ b ≤ a := by
    intro a l pos alN long
    obtain ⟨E, hE⟩ := exists_itemWord h.left pos (by rw [h.span_left]; exact alN)
    obtain ⟨d, q⟩ := wide_alignment H.facts cb H.least hE pos (by omega)
    have := pos.one_le
    exact ⟨d, q, Nat.le_of_dvd (by omega) d⟩
  have f1 : (h.board 0 hreach).ent ((J : ℤ) - T - u) J = cv h b c ((J : ℤ) - T - u) J := by
    refine board_eq_cv (by omega) fun p q ep eq pq qN => ?_
    refine raw_none pq qN fun a l pos alN long ap qa => ?_
    exact free a l pos alN long.le ⟨by omega, by omega⟩
  have f2 : (h.board 0 hreach).ent ((J : ℤ) - T + hh) ((J : ℤ) + hh + u)
      = cv h b c ((J : ℤ) - T + hh) ((J : ℤ) + hh + u) := by
    refine board_eq_cv (by omega) fun p q ep eq pq qN => ?_
    have pz : (p : ZMod b) = c - T + hh := by
      have e := congrArg (fun z : ℤ => (z : ZMod b)) ep
      simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast] at e
      rw [← e, Jz]
    refine raw_near H (pz.symm ▸ priv) pq qN fun a l pos alN long ap qa => ?_
    have out : ¬(a < J ∧ J ≤ a + l) := free a l pos alN long.le
    have : J ≤ a := by
      by_contra n
      exact out ⟨by omega, by omega⟩
    omega
  have f3 : (h.board 0 hreach).ent ((hh : ℤ) - T - u) hh = cv h b c ((hh : ℤ) - T - u) hh := by
    refine board_eq_cv (by omega) fun p q ep eq pq qN => ?_
    refine raw_none pq qN fun a l pos alN long ap qa => ?_
    obtain ⟨-, -, ba⟩ := aligned a l pos alN long
    omega
  have f4 : (h.board 0 hreach).ent (((h.board 0 hreach).l : ℤ) - hh)
        (((h.board 0 hreach).l : ℤ) - hh + T + u)
      = cv h b c (((h.board 0 hreach).l : ℤ) - hh) (((h.board 0 hreach).l : ℤ) - hh + T + u) := by
    refine board_eq_cv (by omega) fun p q ep eq pq qN => ?_
    refine raw_none pq qN fun a l pos alN long ap qa => ?_
    obtain ⟨d, lc, -⟩ := aligned a l pos alN long
    have rest : b ∣ N - (a + l) := by
      refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
      rw [Nat.cast_sub alN.le, Nat.cast_add, NL, (ZMod.natCast_eq_zero_iff _ _).2 d, lc, zero_add,
        sub_self]
    have := Nat.le_of_dvd (by omega) rest
    omega
  unfold closeTerm closeTermE
  rw [f1, f2, f3, f4]

/-- At a leaf, a positive item of width `b + c`, the entries of its first head of reach
`r ∈ (b - c, c)` are those of the word at the column `c`.  There is no such reach if
`2 c ≤ b + 1`. -/
def LeafHeads (h : Coequal F G N) (b c : ℕ) : Prop :=
  ∀ a r, IsPositiveItem (wordX F) (wordY F) a (a + (b + c)) → a + (b + c) < N → b ∣ a →
    b < r + c → r < c → cv h b c (((a + c : ℕ) : ℤ) - r) (a + c : ℕ) = cv h b c ((c : ℤ) - r) c

theorem leafHeads_of_le (le : 2 * c ≤ b + 1) : LeafHeads h b c := fun _ _ _ _ _ h1 h2 => by
  omega

/-- **The closing column next after a free one**, when it is not free: it is the first closing of an
item, and the interval crosses the cut before the item or lies on its first head. -/
theorem cv_next (H : CutHeading h hreach b c A C B) (leaf : LeafHeads h b c) (rb : r < b)
    (rc : r ≠ c) (br : b < r + c) (fm : Free F N b c (m * b + c))
    (not : ¬Free F N b c ((m + 1) * b + c)) (_ : (m + 1) * b + c + b ≤ N) :
    ClosedAt h b c r (m + 1) := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have c0 : 0 < c := by omega
  unfold Free at not
  push Not at not
  obtain ⟨a, l, pos, alN, long, aJ, Ja⟩ := not
  obtain ⟨E, hE⟩ := exists_itemWord h.left pos (by rw [h.span_left]; exact alN)
  obtain ⟨d, lc⟩ := wide_alignment H.facts cb H.least hE pos (by omega)
  have mb : (m + 1) * b = m * b + b := by rw [Nat.add_mul, one_mul]
  -- the item opens at the grid point before the column
  have ea : a = (m + 1) * b := by
    obtain ⟨q, hq⟩ := d
    have up : q < m + 2 := by
      have : b * q < b * (m + 2) := by
        rw [← hq, show b * (m + 2) = m * b + b + b by ring]
        omega
      exact Nat.lt_of_mul_lt_mul_left this
    have low : m < q := by
      by_contra n
      have qm : b * q ≤ m * b := by
        rw [Nat.mul_comm m b]
        exact Nat.mul_le_mul_left b (by omega)
      refine fm a l pos alN long ⟨by omega, ?_⟩
      omega
    rw [hq, show q = m + 1 by omega, Nat.mul_comm]
  unfold ClosedAt
  rw [← ea]
  rcases lt_or_gt_of_ne rc with q | q
  swap
  · -- across the cut before the item
    have a1 := pos.one_le
    rw [cv_neg (show (c : ℤ) - r < 0 by omega),
      show (((a + c : ℕ)) : ℤ) - r = ((a + c - r : ℕ) : ℤ) by omega]
    exact cv_cut (e := a - 1) pos.cut (by omega) (by omega) (by omega)
  -- on the first head of the item
  rcases long.lt_or_eq with wide | short
  swap
  · subst short
    exact leaf a r pos alN d br q
  have root := Sub.root (hreach := hreach) H.facts H.two
  obtain ⟨E₁, E₁', k, kr, -, -, S⟩ :=
    root.child cb H.least pos alN wide
  rw [Nat.zero_add] at S
  have two := S.two
  have inner : domEntry (b + c) E₁ k.left (c - r) c
      = SkewExistenceAyb.ent (cM k.left k.span_left) (c - r) (l - c) :=
    domEntry_root k.left k.span_left fun a' l' w =>
      not_wide_near_opening (h := k) (hreach := kr) (j := c) S.facts cb H.least (by omega) w
  have outer : domEntry (b + c) F h.left (c - r) c
      = SkewExistenceAyb.ent (cM h.left h.span_left) (c - r) (N - c) :=
    domEntry_root h.left h.span_left fun a' l' w =>
      not_wide_near_opening (h := h) (hreach := hreach) (j := c) H.facts cb H.least (by omega) w
  rw [show (((a + c : ℕ)) : ℤ) - r = ((a + (c - r) : ℕ) : ℤ) by omega,
    show (c : ℤ) - r = ((c - r : ℕ) : ℤ) by omega, cv_nat (by omega) (by omega),
    cv_nat (by omega) (by omega), ← S.entries (c - r) c (by omega) (by omega), inner, outer]
  exact S.opening (c - r) c (by omega) (by omega)

end SkewExistenceAyb.CutDomains
