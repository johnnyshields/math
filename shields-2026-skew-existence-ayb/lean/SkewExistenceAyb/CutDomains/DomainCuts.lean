/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.DomainDiag
import SkewExistenceAyb.Boxes.CutChart

/-!
# The cuts after the heads in every domain

`dclosing_cut`: a domain has a cut at every free closing column `i b + c`, `c > 0`, given that the
strict entries from the grid position `i b` of reach above `c` vanish (the zeros which the free
closings of the turned domain give; they are a hypothesis here).
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes

variable {F G D D' : Diagram} {N b c A C len o : ℕ} {B : ZMod b → HField} {h : Coequal F G N}
  {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
  {k : Coequal D D' len} {kr : ∀ i j, i + j + 0 < len → SkewExistenceAyb.ent k.xM i j = 0}

/-- **A cut at a free closing column of a domain.** -/
theorem dclosing_cut (H : CutHeading h hreach b c A C B) (S : Sub h hreach b c B k kr o)
    (c0 : 0 < c) {i : ℕ} (fit : i * b + c + b ≤ len) (free : Free D len b c (i * b + c))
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
  have cz : (c : ZMod b) ≠ 0 := zmod_ne_zero_of_lt c0 cb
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
    have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d
    have ne : a ≠ i * b + c := fun q => cz (by rw [← Jz, ← q, az])
    exact free a l pos alN long.le ⟨by omega, by omega⟩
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
    have ne : a ≠ i * b + c := fun q => cz (by rw [← Jz, show i * b + c = x by omega, x1])
    have short : w < b + c := by
      by_contra n
      exact free a w pos eN (by omega) ⟨by omega, by omega⟩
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

end SkewExistenceAyb.CutDomains
