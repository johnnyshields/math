/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.ClosingEntries

/-!
# The inputs of `eq:free-closing` in a domain

The statements of `ClosingEntries` in every domain: translation of the smallest-domain entries of
the domain (`dcv_shift`), with no cut of the domain, vanishing into a free column (`dcv_free`), and
the four families of `eq:padded-arms` at a free column (`dcloseTerm_eq`).
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N b c A C T r x y i hh J o len : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
  {k : Coequal D D' len} {kr : ∀ i j, i + j + 0 < len → SkewExistenceAyb.ent k.xM i j = 0}

/-- Long entries with a private endpoint vanish. -/
theorem dcv_large (S : Sub h hreach b c B k kr o) (H : CutHeading h hreach b c A C B) (br : b ≤
    r) (fit : x + r ≤ len)
    (priv : (x : ZMod b) ≠ 0 ∨ (x : ZMod b) + r ≠ c) : cv k b c x (x + r : ℕ) = 0 := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  rw [cv_nat (by omega) fit]
  refine canon_large_zero (h := k) (hreach := kr) S.facts cb S.two H.least (by omega) fit ?_
  rwa [Nat.cast_add]

/-- Translation of a private interval of reach below `b` inside a domain. -/
theorem dcv_up (H : CutHeading h hreach b c A C B) (S : Sub h hreach b c B k kr o) (r0 : 0 < r)
    (rb : r < b) {z : ℕ} (z1 : (z : ZMod b) ≠ 0) (z2 : (z : ZMod b) + r ≠ c) (n : ℕ)
    (fit : z + n * b + r ≤ len) :
    cv k b c z (z + r : ℕ) = cv k b c (z + n * b : ℕ) (z + n * b + r : ℕ) := by
  rw [cv_nat (by omega) (by omega), cv_nat (by omega) fit]
  induction n with
  | zero => rw [zero_mul, add_zero]
  | succ n ih =>
    rw [Nat.succ_mul] at fit ⊢
    have c1 : ((z + n * b : ℕ) : ZMod b) = z := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    have t := reach_translate H S (y := z + n * b) (r := r) r0 (by omega)
      (fun _ => ⟨by rwa [c1], by rwa [c1]⟩) (fun q => absurd q (by omega))
    rw [ih (by omega), t, show z + n * b + b = z + (n * b + b) by omega]

/-- A private interval of a domain containing a grid point or a closing-phase point vanishes. -/
theorem dcv_cross (H : CutHeading h hreach b c A C B) (S : Sub h hreach b c B k kr o)
    (r0 : 0 < r) (rb : r < b) (y1 : (x : ZMod b) ≠ 0) (j1 : (x : ZMod b) + r ≠ c)
    (fit : x + r ≤ len) {z : ℕ} (xz : x ≤ z) (zr : z ≤ x + r)
    (hz : b ∣ z ∨ (z : ZMod b) = c) : cv k b c x (x + r : ℕ) = 0 := by
  have b0 : 0 < b := by have := H.cb; omega
  have az : (o : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.offset
  have NL : (N : ZMod b) = c := H.facts.span
  have Fk := S.fit
  have c1 : ((o + x : ℕ) : ZMod b) = x := by rw [Nat.cast_add, az, zero_add]
  have lt : o + x + r < N := by
    refine lt_of_le_of_ne (by omega) fun q => j1 ?_
    have : ((o + x + r : ℕ) : ZMod b) = c := by rw [q, NL]
    rwa [Nat.cast_add, c1] at this
  rw [cv_nat (by omega) fit, S.entries _ _ (by omega) fit,
    show o + (x + r) = o + x + r by omega]
  have H0 := translates_zero H
  rcases hz with d | d
  · have zz : (z : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d
    have xz' : x < z := lt_of_le_of_ne xz fun q => y1 (by rw [q, zz])
    exact dom_zero_opening (h := h) H0 r0 rb (by rwa [c1]) (by rwa [c1]) lt H.bA H.AN H.bdA
      H.cutA (z := o + z) (by omega) (by omega) (Nat.dvd_add S.offset d)
  · have zr' : z < x + r := lt_of_le_of_ne zr fun q => j1 (by rw [← Nat.cast_add, ← q, d])
    exact dom_zero_closing (h := h) H.facts H0 r0 rb (by rwa [c1]) (by rwa [c1]) lt H.bC H.CN
      H.bdC H.cutC (z := o + z) (by omega) (by omega) (by rw [Nat.cast_add, az, zero_add, d])

/-- **Translation of a private interval** of reach below `b`, over all integer starts whose
interval ends past `0`, in a domain. -/
theorem dcv_shift (H : CutHeading h hreach b c A C B) (S : Sub h hreach b c B k kr o)
    (r0 : 0 < r) (rb : r < b) {s : ℤ} (s1 : (s : ZMod b) ≠ 0) (s2 : (s : ZMod b) + r ≠ c)
    (pos : 0 < s + r) (n : ℕ) (start : s + (n * b : ℕ) ≤ len) :
    cv k b c (s + (n * b : ℕ)) (s + (n * b : ℕ) + r) = cv k b c s (s + r) := by
  have b0 : 0 < b := by have := H.cb; omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have lc : (len : ZMod b) = c := S.facts.span
  have N2 := S.two
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · simp
  have nb : b ≤ n * b := Nat.le_mul_of_pos_left b n0
  have nz : ((n * b : ℕ) : ZMod b) = 0 := by rw [Nat.cast_mul, self, mul_zero]
  have s0 : s ≠ 0 := fun q => s1 (by rw [q, Int.cast_zero])
  rcases lt_or_gt_of_ne s0 with neg | posn
  · rw [cv_neg neg]
    obtain ⟨y, hy⟩ : ∃ y : ℕ, (y : ℤ) = s + (n * b : ℕ) := ⟨(s + (n * b : ℕ)).toNat, by omega⟩
    have ys : (y : ZMod b) = s := by
      have := congrArg (fun t : ℤ => (t : ZMod b)) hy
      simpa only [Int.cast_natCast, Int.cast_add, nz, add_zero] using this
    rw [← hy, show (y : ℤ) + r = ((y + r : ℕ) : ℤ) by omega]
    rcases lt_or_ge len (y + r) with p | p
    · exact cv_past (by exact_mod_cast p)
    exact dcv_cross H S r0 rb (ys.symm ▸ s1) (ys.symm ▸ s2) p (z := n * b) (by omega) (by omega)
      (Or.inl (dvd_mul_left b n))
  · obtain ⟨z, hz⟩ : ∃ z : ℕ, (z : ℤ) = s := ⟨s.toNat, by omega⟩
    subst hz
    rw [Int.cast_natCast] at s1 s2
    rw [show (z : ℤ) + ((n * b : ℕ) : ℤ) = ((z + n * b : ℕ) : ℤ) by omega,
      show ((z + n * b : ℕ) : ℤ) + r = ((z + n * b + r : ℕ) : ℤ) by omega,
      show (z : ℤ) + r = ((z + r : ℕ) : ℤ) by omega]
    rcases lt_or_ge len (z + n * b + r) with p | p
    swap
    · exact (dcv_up H S r0 rb s1 s2 n p).symm
    rw [cv_past (by exact_mod_cast p)]
    rcases lt_or_ge len (z + r) with q | q
    · exact (cv_past (by exact_mod_cast q)).symm
    have start' : z + n * b ≤ len := by omega
    refine (dcv_cross H S r0 rb s1 s2 q (z := len - n * b) (by omega) (by omega) (Or.inr ?_)).symm
    rw [Nat.cast_sub (by omega), lc, nz, sub_zero]

/-- No item of width at least `b + c` reaches the column `c`. -/
theorem dfree_first (S : Sub h hreach b c B k kr o) (H : CutHeading h hreach b c A C B) : Free D
    len b c c := by
  intro a l pos alN long q
  have cb := H.cb
  obtain ⟨E, hE⟩ := exists_itemWord k.left pos (by rw [k.span_left]; exact alN)
  obtain ⟨d, -⟩ := wide_alignment S.facts cb H.least hE pos (by omega)
  have := pos.one_le
  have := Nat.le_of_dvd (by omega) d
  omega

/-- **A long entry into a free column vanishes.** -/
theorem dcv_free (S : Sub h hreach b c B k kr o) (H : CutHeading h hreach b c A C B) (free : Free
    D len b c (i * b + c)) (br : b ≤ r)
    (fit : i * b + c ≤ len) : cv k b c (((i * b + c : ℕ) : ℤ) - r) (i * b + c : ℕ) = 0 := by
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
  · exact dcv_large S H br (by omega) (Or.inl x1)
  rw [not_not] at x1
  have none : ∀ a l, IsPositiveItem (wordX D) (wordY D) a (a + l) → a + l < len → b + c ≤ l →
      a ≤ x → J ≤ a + l → False := fun a l pos alN long ax Ja =>
    free a l pos alN long ⟨by omega, Ja⟩
  rw [cv_nat (by omega) (by omega), domEntry_root k.left k.span_left fun a l w =>
    none a l w.1 (k.span_left ▸ w.2.1) w.2.2.1.le w.2.2.2.1 (by have := w.2.2.2.2; omega)]
  rcases Nat.eq_zero_or_pos x with x0 | x0
  · rw [x0]
    exact ent_cM_row_zero k.left k.span_left _
  rcases fit.lt_or_eq with xN | xN
  swap
  · rw [show len - (x + r) = 0 by omega]
    exact ent_cM_col_zero k.left k.span_left _
  by_contra ne
  obtain ⟨a, e, ax, Je, pos, eN⟩ :=
    exists_item_of_cM_ne_zero k.left k.span_left (u := x) (v := x + r) x0 (by omega) (by omega) ne
  have ae := pos.lt
  obtain ⟨l, rfl⟩ : ∃ l, e = a + l := ⟨e - a, by omega⟩
  rw [k.span_left] at eN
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
theorem draw_near (S : Sub h hreach b c B k kr o) (H : CutHeading h hreach b c A C B) (x1 : (x :
    ZMod b) ≠ 0) (xy : x < y)
    (yN : y ≤ len)
    (near : ∀ a l, IsPositiveItem (wordX D) (wordY D) a (a + l) → a + l < len → b + c < l →
      a ≤ x → y ≤ a + l → x - a < b) :
    (k.board 0 kr).ent x y = domEntry (b + c) D k.left x y := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  rw [board_nat yN]
  by_cases wide : ∃ al : ℕ × ℕ, Wide D (b + c) x y al.1 al.2
  swap
  · exact (domEntry_root k.left k.span_left fun a l w => wide ⟨(a, l), w⟩).symm
  obtain ⟨⟨a, l⟩, w⟩ := wide
  have alN : a + l < len := k.span_left ▸ w.2.1
  have long : b + c < l := w.2.2.1
  have ax : a ≤ x := w.2.2.2.1
  have ya : y ≤ a + l := w.2.2.2.2
  have close := near a l w.1 alN long ax ya
  have hD := itemWord_spec k.left w.1 w.2.1
  obtain ⟨ha, -, -, ν1, -⟩ := lower_alignment S.facts cb S.two H.least hD w.1 long
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
  have ax' : a < x := lt_of_le_of_ne ax fun q => x1 (by rw [← q, az])
  rcases ya.lt_or_eq with q | q
  · have := kernel_eq_domEntry (h := k) (hreach := kr) (a := a) (l := l) (x := x - a)
      (j := y - a) S.facts cb S.two H.least w.1 alN long (by omega) (by omega) (by omega) (by omega)
    rwa [show a + (x - a) = x by omega, show a + (y - a) = y by omega] at this
  have rr : k.ReachLE 0 := fun i j _ _ ij => kr i j (by omega)
  obtain ⟨E, M, -⟩ := k.reach_match_item rr hD w.1 (by omega)
  have col := kernel_closing_column (h := k) M (y := x - a) (by omega)
  have zero : coeff (x - a) (M.left.nu k.left) = 0 := ν1 (x - a) (by omega) close
  rw [zero, zero_mul, neg_zero, show a + (x - a) = x by omega, ← q] at col
  have dz := dom_closing_column (b := b) (c := c) (h := k) w.1 w.2.1 long (y := x - a) (by omega)
  rw [show a + (x - a) = x by omega, ← q] at dz
  rw [col, dz]

/-- An entry around which there is no wide item. -/
theorem draw_none (_ : x < y) (yN : y ≤ len)
    (none : ∀ a l, IsPositiveItem (wordX D) (wordY D) a (a + l) → a + l < len → b + c < l →
      a ≤ x → y ≤ a + l → False) :
    (k.board 0 kr).ent x y = domEntry (b + c) D k.left x y := by
  rw [board_nat yN]
  exact (domEntry_root k.left k.span_left fun a l w =>
    none a l w.1 (k.span_left ▸ w.2.1) w.2.2.1 w.2.2.2.1 w.2.2.2.2).symm

/-- An entry of the word at integer positions with `x < y` agrees with `cv` if it does at natural
positions. -/
theorem dboard_eq_cv {x y : ℤ} (xy : x < y)
    (nat : ∀ p q : ℕ, x = p → y = q → p < q → q ≤ len →
      (k.board 0 kr).ent p q = domEntry (b + c) D k.left p q) :
    (k.board 0 kr).ent x y = cv k b c x y := by
  rcases lt_or_ge x 0 with q | q
  · rw [ent_neg q, cv_neg q]
  rcases lt_or_ge (len : ℤ) y with p | p
  · rw [ent_past (show ((k.board 0 kr).l : ℤ) < y from p), cv_past p]
  obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = x := ⟨x.toNat, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ, (v : ℤ) = y := ⟨y.toNat, by omega⟩
  rw [← hu, ← hv, cv_nat (by omega) (by omega)]
  exact nat u v hu.symm hv.symm (by omega) (by omega)

/-- **At a free column the four families of `eq:padded-arms` are those of the smallest domain.** -/
theorem dcloseTerm_eq (S : Sub h hreach b c B k kr o) (H : CutHeading h hreach b c A C B) (_ : T
    < b) (h0 : 0 < hh)
    (hb : hh ≤ b) (Jz : (J : ZMod b) = c) (free : Free D len b c J) (_ : J ≤ len)
    (priv : (c : ZMod b) - T + hh ≠ 0) (u : ℕ) (T0 : 0 < T ∨ 0 < u) (h0T : T = 0 → hh < b) :
    closeTerm (k.board 0 kr) T hh J u = closeTermE k b c (k.board 0 kr) T hh J u := by
  have cb := H.cb
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have NL : (len : ZMod b) = c := S.facts.span
  have lN : (k.board 0 kr).l = len := rfl
  have aligned : ∀ a l, IsPositiveItem (wordX D) (wordY D) a (a + l) → a + l < len → b + c < l →
      b ∣ a ∧ (l : ZMod b) = c ∧ b ≤ a := by
    intro a l pos alN long
    obtain ⟨E, hE⟩ := exists_itemWord k.left pos (by rw [k.span_left]; exact alN)
    obtain ⟨d, q⟩ := wide_alignment S.facts cb H.least hE pos (by omega)
    have := pos.one_le
    exact ⟨d, q, Nat.le_of_dvd (by omega) d⟩
  have f1 : (k.board 0 kr).ent ((J : ℤ) - T - u) J = cv k b c ((J : ℤ) - T - u) J := by
    refine dboard_eq_cv (by omega) fun p q ep eq pq qN => ?_
    refine draw_none pq qN fun a l pos alN long ap qa => ?_
    exact free a l pos alN long.le ⟨by omega, by omega⟩
  have f2 : (k.board 0 kr).ent ((J : ℤ) - T + hh) ((J : ℤ) + hh + u)
      = cv k b c ((J : ℤ) - T + hh) ((J : ℤ) + hh + u) := by
    refine dboard_eq_cv (by omega) fun p q ep eq pq qN => ?_
    have pz : (p : ZMod b) = c - T + hh := by
      have e := congrArg (fun z : ℤ => (z : ZMod b)) ep
      simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast] at e
      rw [← e, Jz]
    refine draw_near S H (pz.symm ▸ priv) pq qN fun a l pos alN long ap qa => ?_
    have out : ¬(a < J ∧ J ≤ a + l) := free a l pos alN long.le
    have : J ≤ a := by
      by_contra n
      exact out ⟨by omega, by omega⟩
    omega
  have f3 : (k.board 0 kr).ent ((hh : ℤ) - T - u) hh = cv k b c ((hh : ℤ) - T - u) hh := by
    refine dboard_eq_cv (by omega) fun p q ep eq pq qN => ?_
    refine draw_none pq qN fun a l pos alN long ap qa => ?_
    obtain ⟨-, -, ba⟩ := aligned a l pos alN long
    omega
  have f4 : (k.board 0 kr).ent (((k.board 0 kr).l : ℤ) - hh)
        (((k.board 0 kr).l : ℤ) - hh + T + u)
      = cv k b c (((k.board 0 kr).l : ℤ) - hh) (((k.board 0 kr).l : ℤ) - hh + T + u) := by
    refine dboard_eq_cv (by omega) fun p q ep eq pq qN => ?_
    refine draw_none pq qN fun a l pos alN long ap qa => ?_
    obtain ⟨d, lc, -⟩ := aligned a l pos alN long
    have rest : b ∣ len - (a + l) := by
      refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
      rw [Nat.cast_sub alN.le, Nat.cast_add, NL, (ZMod.natCast_eq_zero_iff _ _).2 d, lc, zero_add,
        sub_self]
    have := Nat.le_of_dvd (by omega) rest
    omega
  unfold closeTerm closeTermE
  rw [f1, f2, f3, f4]

end SkewExistenceAyb.CutDomains
