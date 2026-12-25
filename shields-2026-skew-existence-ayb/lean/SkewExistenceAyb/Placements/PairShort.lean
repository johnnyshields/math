/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.PairGrowth
import SkewExistenceAyb.FullDiagonal.WordData

/-!
# The reaches from `b` on

`lem:two-offsets`, natural heads.

* `large_of_shortItems`: with no proper item wider than `b + c`, no entry of reach above `b + c`
  survives.
* `natural_vanishing`: after the comparison at `b`, an entry of reach at least `b` survives only
  from the `b`-grid to the class of `c`: every higher reach with a private end is below `b`.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal SkewGluing
  SkewRestorationClock SkewRestorationClock.Words

variable {N H c d Q b : ℕ} {F G : Diagram}

/-- No proper item wider than `w` leaves no entry of reach above `w`. -/
theorem large_of_shortItems {A : Diagram} (hA : IsConnectedSkew A)
    (hN : SkewGluing.span A = N) {w : ℕ} (short : ShortItems A w) (T z : ℕ) (wT : w < T) :
    entryAt hA hN T z = 0 := by
  unfold entryAt
  split_ifs with f
  swap
  · rfl
  rcases Nat.eq_zero_or_pos z with rfl | z0
  · exact ent_cM_row_zero hA hN _
  rcases eq_or_lt_of_le f with e | lt
  · rw [show N - (z + T) = 0 by omega]
    exact ent_cM_col_zero hA hN _
  by_contra ne
  obtain ⟨a, e, ha, he, item, hes⟩ :=
    exists_item_of_cM_ne_zero hA hN (u := z) (v := z + T) z0 (by omega) lt ne
  have := short a e item hes
  omega

/-- After the comparison at `b`, an entry of reach at least `b` vanishes unless it runs from the
`b`-grid to the class of `c`. -/
theorem vanishing_of_compared [NeZero b] {A : Diagram} (hA : IsConnectedSkew A)
    (hN : SkewGluing.span A = N) (H₁ : NaturalHead A N Q c b) (bQ : b ≤ Q) (dvd : b ∣ Q)
    (cb : c < b) (room : 2 * Q + 3 * b + c ≤ N) (rel : PairReloc N b c (entryAt hA hN))
    (large : ∀ T z, b + c < T → entryAt hA hN T z = 0) {T z : ℕ} (bT : b ≤ T)
    (cmp : PairCompared (dvd_refl b) N c (entryAt hA hN) T) (zN : z + c < N)
    (private_ : (z : ZMod b) ≠ 0 ∨ (z : ZMod b) + T ≠ c) : entryAt hA hN T z = 0 := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  set z₀ := (z : ZMod b).val with hz₀
  have z₀b : z₀ < b := ZMod.val_lt _
  have cz : (z₀ : ZMod b) = z := ZMod.natCast_zmod_val _
  have Q0 : ((Q - b : ℕ) : ZMod b) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_sub dvd dvd_rfl)
  have cw : ((Q - b + z₀ : ℕ) : ZMod b) = z := by rw [Nat.cast_add, Q0, zero_add, cz]
  -- the start of this class just before the cut at `Q - 1` carries nothing
  have zero : entryAt hA hN T (Q - b + z₀) = 0 := by
    by_cases f : Q - b + z₀ + T ≤ N
    swap
    · exact ite_eq_right f
    rw [entryAt_eq hA hN f]
    have cut : IsCut A (Q - 1) := ⟨by omega, H₁.cut_before⟩
    exact cM_eq_zero_of_cut hA hN cut (by omega) (by omega) f
  rw [← zero]
  exact compared_any (dvd_refl b) rel large (by omega) (OffGrid c T) cmp zN (by omega) cw.symm
    private_

/-- **Every higher reach with a private end is below `b`** (`lem:two-offsets`), on the word and
on its turn. -/
theorem natural_vanishing [NeZero d] [NeZero b] (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (H₁ : NaturalHead F N Q c b) (H₂ : NaturalHead (rotate F) N Q c b) (bQ : b ≤ Q)
    (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N) (short : ShortItems F (b + c))
    (Gr : OffsetGrowth Fu H d b) {T z : ℕ} (bT : b ≤ T) (zN : z + c < N)
    (private_ : (z : ZMod b) ≠ 0 ∨ (z : ZMod b) + T ≠ c) :
    entryAt h.left h.span_left T z = 0 ∧
      entryAt (isConnectedSkew_rotate h.left) h.span_leftT T z = 0 := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have db : d ≤ b := Nat.le_of_dvd b0 S.dvd
  have c0 := S.width
  have step := S.step
  have cb : c < b := by omega
  have large := large_of_shortItems h.left h.span_left short
  obtain ⟨rel, rel', -, -, large', -, -⟩ := natural_data h S H₁ H₂ bQ dvd room large
  have cmp := natural_compared_growth h S H₁ H₂ bQ dvd room large Gr dvd_rfl T (by omega)
  have H₁' : NaturalHead (rotate (rotate F)) N Q c b := by rwa [rotate_rotate]
  exact ⟨vanishing_of_compared h.left h.span_left H₁ bQ dvd cb room rel large bT cmp.1 zN
      private_,
    vanishing_of_compared (isConnectedSkew_rotate h.left) h.span_leftT H₂ bQ dvd cb room rel'
      large' bT cmp.2 zN private_⟩

end SkewExistenceAyb.Placements
