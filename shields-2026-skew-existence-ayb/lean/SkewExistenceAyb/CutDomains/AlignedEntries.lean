/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.ClosingColumn
import SkewExistenceAyb.CutDomains.ClosingEntries

/-!
# Entries near the ends of wide items, from alignment alone

The statements of `ClosingColumn` and `ClosingEntries` with the alignment of the wide items
(`lem:proper-alignment`) as hypothesis, at any reach of the comparison and any period below `b`.

* `AlignedWide`: the conclusion of `proper_alignment_growth` for every wide item of the first word.
* `Transfer`: a strict entry inside a wide item, within `b` of one of its ends, is that of the
  smallest domain.
* `item_near_opening`, `item_near_closing`: the entry of the word is that of the item, given that
  the longer entries of the item on the same row, resp. column, vanish.
* `kernel_eq_dom_of_inside_aligned`, `moving_entry_of_open_aligned`, `raw_near_aligned`,
  `closing_entries_aligned`, `closeTerm_eq_aligned`: from `AlignedWide` and `Transfer`.

The entry vanishing across a cut, `cv_cut`, has no hypothesis on the comparison.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N a l b c e x y j h₀ T J hh u : ℕ} {h : Coequal F G N}

/-- **Every wide item of the first word is aligned**, with both gauges one below `b`: the
conclusion of `lem:proper-alignment`. -/
def AlignedWide (h : Coequal F G N) (b c : ℕ) : Prop :=
  ∀ (a l : ℕ) (D : Diagram) (hD : ItemOf F a l D),
    IsPositiveItem (wordX F) (wordY F) a (a + l) → b + c < l →
      b ∣ a ∧ (l : ZMod b) = c ∧ 2 * b + c ≤ l ∧
        (∀ s, 0 < s → s < b → coeff s (hD.nu h.left) = 0) ∧
        ∀ s, 0 < s → s < b → coeff s (hD.mu h.left) = 0

/-- A strict entry inside a wide item, within `b` of one of its ends, is that of the smallest
domain. -/
def Transfer (h : Coequal F G N) (b c : ℕ) : Prop :=
  ∀ a l x j : ℕ, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
    0 < x → x < j → j < l → x < b ∨ l - j < b →
    SkewExistenceAyb.ent (cM h.left h.span_left) (a + x) (N - (a + j))
      = domEntry (b + c) F h.left (a + x) (a + j)

/-- The start, the length and the class of a wide item. -/
private theorem aligned_class (al : AlignedWide h b c)
    (pos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (alN : a + l < N) (wide : b + c < l) :
    b ∣ a ∧ (l : ZMod b) = c ∧ b ≤ a := by
  obtain ⟨E, hE⟩ := exists_itemWord h.left pos (by rw [h.span_left]; exact alN)
  obtain ⟨d, q, -⟩ := al a l E hE pos wide
  have := pos.one_le
  exact ⟨d, q, Nat.le_of_dvd (by omega) d⟩

/-- **Within `b` of the opening of an item with gauges one below `b`, the entry of the word is that
of the item**, given that the item's longer entries on the row vanish. -/
theorem item_near_opening (M : Matched (D := D) (D' := D') h a l)
    (ν1 : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0) (x0 : 0 < x) (xb : x < b)
    (xj : x < j) (jl : j ≤ l)
    (far : ∀ t, j + b ≤ t → t ≤ l →
      SkewExistenceAyb.ent (cM M.left.connected M.left.span_eq) x (l - t) = 0) :
    SkewExistenceAyb.ent (cM h.left h.span_left) (a + x) (N - (a + j))
      = SkewExistenceAyb.ent (cM M.left.connected M.left.span_eq) x (l - j) := by
  have block := M.left.local_block h.left h.span_left (x := x) (y := l - j) (by omega) (by omega)
  rw [show a + l - (l - j) = a + j by omega] at block
  have ν0 : coeff 0 (M.left.nu h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).1]
  have μ0 : coeff 0 (M.left.mu h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).2]
  rw [block, sum_eq_single_of_mem x (self_mem_range_succ _),
    sum_eq_single_of_mem (l - j) (self_mem_range_succ _), Nat.sub_self, Nat.sub_self, ν0, μ0,
    one_mul, one_mul, ite_eq_right (fun q => x0.ne' q.1), sub_zero]
  · intro t ht ne
    rw [mem_range] at ht
    rcases lt_or_ge (l - j - t) b with s | s
    · rw [μ1 _ (by omega) s, mul_zero, zero_mul]
    rw [ite_eq_right (fun q => x0.ne' q.1), sub_zero]
    have z := far (l - t) (by omega) (by omega)
    rw [show l - (l - t) = t by omega] at z
    rw [z, mul_zero]
  · intro p hp ne
    rw [mem_range] at hp
    refine sum_eq_zero fun t _ => ?_
    rw [ν1 (x - p) (by omega) (by omega), zero_mul, zero_mul]

/-- **Within `b` of the closing**, given that the item's longer entries on the column vanish. -/
theorem item_near_closing (M : Matched (D := D) (D' := D') h a l)
    (ν1 : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0) (x0 : 0 < x) (xj : x < j)
    (jl : j < l) (jb : l - j < b)
    (far : ∀ p, p + b ≤ x →
      SkewExistenceAyb.ent (cM M.left.connected M.left.span_eq) p (l - j) = 0) :
    SkewExistenceAyb.ent (cM h.left h.span_left) (a + x) (N - (a + j))
      = SkewExistenceAyb.ent (cM M.left.connected M.left.span_eq) x (l - j) := by
  have hN := M.lt_top
  have q : M.turn.left.mu h.rot.left = M.left.nu h.left := by
    change uS (isConnectedSkew_rotate M.turn.left.connected)
        * (uS (isConnectedSkew_rotate h.rot.left))⁻¹ = uS M.left.connected * (uS h.left)⁻¹
    rw [uS_congr_diagram (isConnectedSkew_rotate M.turn.left.connected) M.left.connected
        (SkewGluing.rotate_rotate (D := D)),
      uS_congr_diagram (isConnectedSkew_rotate h.rot.left) h.left
        (SkewGluing.rotate_rotate (D := F))]
  have turned := item_near_opening (h := h.rot) M.turn (b := b) (x := l - j) (j := l - x) μ1
    (fun s s0 sb => q ▸ ν1 s s0 sb) (by omega) jb (by omega) (by omega) fun t t1 t2 => by
      rw [cM_rotate_ent M.left.connected M.left.span_eq]
      exact far (l - t) (by omega)
  rw [show N - (a + l) + (l - j) = N - (a + j) by omega,
    show N - (N - (a + l) + (l - x)) = a + x by omega, show l - (l - x) = x by omega,
    cM_rotate_ent h.left h.span_left, cM_rotate_ent M.left.connected M.left.span_eq] at turned
  exact turned

/-- With the alignment: a private entry is that of the smallest domain if every wide item around it
closes after it and ends within `b` of one end. -/
theorem kernel_eq_dom_of_inside_aligned (al : AlignedWide h b c) (tr : Transfer h b c)
    (x1 : (x : ZMod b) ≠ 0) (xj : x < j)
    (near : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      a < x → j ≤ a + l → j < a + l ∧ (x < a + b ∨ a + l < j + b)) :
    SkewExistenceAyb.ent (cM h.left h.span_left) x (N - j) = domEntry (b + c) F h.left x j := by
  by_cases wide : ∃ al : ℕ × ℕ, Wide F (b + c) x j al.1 al.2
  swap
  · exact (domEntry_root h.left h.span_left fun a l w => wide ⟨(a, l), w⟩).symm
  obtain ⟨⟨a, l⟩, w⟩ := wide
  have alN : a + l < N := h.span_left ▸ w.2.1
  have long : b + c < l := w.2.2.1
  have ax : a ≤ x := w.2.2.2.1
  have ja : j ≤ a + l := w.2.2.2.2
  obtain ⟨d, -, -⟩ := aligned_class al w.1 alN long
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d
  have ax' : a < x := lt_of_le_of_ne ax fun q => x1 (by rw [← q, az])
  obtain ⟨ja', nr⟩ := near a l w.1 alN long ax' ja
  have := tr a l (x - a) (j - a) w.1 alN long (by omega) (by omega) (by omega) (by omega)
  rwa [show a + (x - a) = x by omega, show a + (j - a) = j by omega] at this

/-- With the alignment: the first moving entry with `x + T` of any class. -/
theorem moving_entry_of_open_aligned (al : AlignedWide h b c) (tr : Transfer h b c)
    (hb : h₀ < b)
    (outer : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      ¬(a < x ∧ x + h₀ + T < a + l))
    (open_ : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      a < y → a + l ≠ x + T)
    (yx : y ≤ x) (yj : y < x + T) (y1 : (y : ZMod b) ≠ 0) :
    SkewExistenceAyb.ent (cM h.left h.span_left) y (N - (x + T))
      = domEntry (b + c) F h.left y (x + T) := by
  refine kernel_eq_dom_of_inside_aligned al tr y1 yj fun a l pos alN long ay ja => ?_
  have ne := open_ a l pos alN long ay
  have out : a + l ≤ x + h₀ + T := by
    by_contra n
    exact outer a l pos alN long ⟨by omega, by omega⟩
  exact ⟨lt_of_le_of_ne ja (Ne.symm ne), Or.inr (by omega)⟩

/-- With the alignment: a private entry, closing columns included, is that of the smallest domain
if every wide item around it opens less than `b` before it. -/
theorem raw_near_aligned (al : AlignedWide h b c) (tr : Transfer h b c) (r : h.ReachLE e)
    (eb : e ≤ b + c) (x1 : (x : ZMod b) ≠ 0) (xy : x < y)
    (near : ∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N → b + c < l →
      a ≤ x → y ≤ a + l → x - a < b) :
    SkewExistenceAyb.ent (cM h.left h.span_left) x (N - y) = domEntry (b + c) F h.left x y := by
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
  obtain ⟨d, -, -, ν1, -⟩ := al a l _ hD w.1 long
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d
  have ax' : a < x := lt_of_le_of_ne ax fun q => x1 (by rw [← q, az])
  rcases ya.lt_or_eq with q | q
  · have := tr a l (x - a) (y - a) w.1 alN long (by omega) (by omega) (by omega) (Or.inl close)
    rwa [show a + (x - a) = x by omega, show a + (y - a) = y by omega] at this
  obtain ⟨E, M, -⟩ := h.reach_match_item r hD w.1 (by omega)
  have col := kernel_closing_column (h := h) M (y := x - a) (by omega)
  have zero : coeff (x - a) (M.left.nu h.left) = 0 := ν1 (x - a) (by omega) close
  rw [zero, zero_mul, neg_zero, show a + (x - a) = x by omega, ← q] at col
  have dz := dom_closing_column (b := b) (c := c) (h := h) w.1 w.2.1 long (y := x - a) (by omega)
  rw [show a + (x - a) = x by omega, ← q] at dz
  rw [col, dz]

/-- **The four entries of `eq:padded-arms` at a free column**, as smallest-domain entries. -/
theorem closing_entries_aligned (al : AlignedWide h b c) (tr : Transfer h b c) (r : h.ReachLE e)
    (eb : e ≤ b + c) (NL : (N : ZMod b) = c) (_ : c < b) (h0 : 0 < hh) (hb : hh ≤ b)
    (T0 : 0 < T ∨ 0 < u) (Tb : T < b) (h0T : T = 0 → hh < b) (Jz : (J : ZMod b) = c)
    (free : Free F N b c J) (_ : J ≤ N) (priv : (c : ZMod b) - T + hh ≠ 0) (Bd : Board HField)
    (ent_eq : ∀ p q : ℕ, p < q → q ≤ N →
      Bd.ent p q = SkewExistenceAyb.ent (cM h.left h.span_left) p (N - q))
    (Bl : Bd.l = N) :
    Bd.ent ((J : ℤ) - T - u) J = cv h b c ((J : ℤ) - T - u) J ∧
      Bd.ent ((J : ℤ) - T + hh) ((J : ℤ) + hh + u)
        = cv h b c ((J : ℤ) - T + hh) ((J : ℤ) + hh + u) ∧
      Bd.ent ((hh : ℤ) - T - u) hh = cv h b c ((hh : ℤ) - T - u) hh ∧
      Bd.ent ((Bd.l : ℤ) - hh) ((Bd.l : ℤ) - hh + T + u)
        = cv h b c ((Bd.l : ℤ) - hh) ((Bd.l : ℤ) - hh + T + u) := by
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have conv : ∀ X Y : ℤ, X < Y →
      (∀ p q : ℕ, X = p → Y = q → p < q → q ≤ N →
        SkewExistenceAyb.ent (cM h.left h.span_left) p (N - q) = domEntry (b + c) F h.left p q) →
      Bd.ent X Y = cv h b c X Y := by
    intro X Y XY nat
    rcases lt_or_ge X 0 with q | q
    · rw [ent_neg q, cv_neg q]
    rcases lt_or_ge (N : ℤ) Y with p | p
    · rw [ent_past (show (Bd.l : ℤ) < Y by rwa [Bl]), cv_past p]
    obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = X := ⟨X.toNat, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v : ℕ, (v : ℤ) = Y := ⟨Y.toNat, by omega⟩
    rw [← hp, ← hv, cv_nat (by omega) (by omega), ent_eq p v (by omega) (by omega)]
    exact nat p v hp.symm hv.symm (by omega) (by omega)
  have none : ∀ p q : ℕ, (∀ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) → a + l < N →
      b + c < l → a ≤ p → q ≤ a + l → False) →
      SkewExistenceAyb.ent (cM h.left h.span_left) p (N - q) = domEntry (b + c) F h.left p q :=
    fun p q n => (domEntry_root h.left h.span_left fun a l w =>
      n a l w.1 (h.span_left ▸ w.2.1) w.2.2.1 w.2.2.2.1 w.2.2.2.2).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine conv _ _ (by omega) fun p q ep eq pq qN => ?_
    refine none p q fun a l pos alN long ap qa => ?_
    exact free a l pos alN long.le ⟨by omega, by omega⟩
  · refine conv _ _ (by omega) fun p q ep eq pq qN => ?_
    have pz : (p : ZMod b) = c - T + hh := by
      have q' := congrArg (fun z : ℤ => (z : ZMod b)) ep
      simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast] at q'
      rw [← q', Jz]
    refine raw_near_aligned al tr r eb (pz.symm ▸ priv) pq fun a l pos alN long ap qa => ?_
    have out : ¬(a < J ∧ J ≤ a + l) := free a l pos alN long.le
    have : J ≤ a := by
      by_contra n
      exact out ⟨by omega, by omega⟩
    omega
  · refine conv _ _ (by omega) fun p q ep eq pq qN => ?_
    refine none p q fun a l pos alN long ap qa => ?_
    obtain ⟨-, -, ba⟩ := aligned_class al pos alN long
    omega
  · refine conv _ _ (by omega) fun p q ep eq pq qN => ?_
    refine none p q fun a l pos alN long ap qa => ?_
    obtain ⟨d, lc, -⟩ := aligned_class al pos alN long
    have rest : b ∣ N - (a + l) := by
      refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
      rw [Nat.cast_sub alN.le, Nat.cast_add, NL, (ZMod.natCast_eq_zero_iff _ _).2 d, lc, zero_add,
        sub_self]
    have := Nat.le_of_dvd (by omega) rest
    omega

/-- **At a free column the four families of `eq:padded-arms` are those of the smallest domain**, on
any board carrying the entries of the first word. -/
theorem closeTerm_eq_aligned (al : AlignedWide h b c) (tr : Transfer h b c) (r : h.ReachLE e)
    (eb : e ≤ b + c) (NL : (N : ZMod b) = c) (cb : c < b) (h0 : 0 < hh) (hb : hh ≤ b)
    (T0 : 0 < T ∨ 0 < u) (Tb : T < b) (h0T : T = 0 → hh < b) (Jz : (J : ZMod b) = c)
    (free : Free F N b c J) (Jl : J ≤ N) (priv : (c : ZMod b) - T + hh ≠ 0) (Bd : Board HField)
    (ent_eq : ∀ p q : ℕ, p < q → q ≤ N →
      Bd.ent p q = SkewExistenceAyb.ent (cM h.left h.span_left) p (N - q))
    (Bl : Bd.l = N) :
    closeTerm Bd T hh J u = closeTermE h b c Bd T hh J u := by
  obtain ⟨f1, f2, f3, f4⟩ := closing_entries_aligned al tr r eb NL cb h0 hb T0 Tb h0T Jz free Jl
    priv Bd ent_eq Bl
  unfold closeTerm closeTermE
  rw [f1, f2, f3, f4]

end SkewExistenceAyb.CutDomains
