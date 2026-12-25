/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.Strips

/-!
# The placement lemma for the entries in the smallest domain

`shields-2026-skew-existence-ayb.tex`, `subsec:full-domains`: near both ends of the word the
entries `domC` are the entries of the word itself, so the translation by the first diagonal `q`
applies to them.

* `domC_shift`: `c(y, y+T) = c(y+q, y+q+T)` for `y < g`.
* `domC_placement`: every interval meeting the word has a placement `g` away from both ends.
-/

namespace SkewExistenceAyb.FullDiagonal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing SkewRestorationClock.Words

variable {g N q L T : ℕ} {A : Diagram}

/-- The data of a repetition of the word at distance `q` near its start, as given by
`Cut.exists_shift`. -/
structure Repeats (A : Diagram) (N q g L : ℕ) : Prop where
  le : g ≤ L
  fit : L + q ≤ N
  cut : IsCut A (L - 1)
  words : ∀ k, 1 ≤ k → k < L →
    wordX A (q + k) = wordX A k ∧ wordY A (q + k) = wordY A k
  at_q : IsCut A q
  before_q : IsCut A (q - 1)

/-- **Translation near the start** for the entries in the smallest domain. -/
theorem domC_shift (hA : IsConnectedSkew A) (hN : span A = N) (al : AlignedItems A g)
    (g2 : 2 ≤ g) (q0 : 0 < q) (gq : g ∣ q) (room : q + 2 * g ≤ N) (R : Repeats A N q g L)
    {y : ℤ} (T1 : 1 ≤ T) (Tg : T ≤ g) (lo : -(T : ℤ) ≤ y) (hi : y < g) :
    domC g N A hA T y = domC g N A hA T (y + q) := by
  have gq' : g ≤ q := Nat.le_of_dvd q0 gq
  -- in both places the entry is that of the word
  have root : ∀ z : ℤ, z = y ∨ z = y + q →
      domC g N A hA T z = Cut.arc hA hN T z := by
    intro z hz
    unfold domC
    by_cases c : 0 ≤ z ∧ z + T ≤ N
    swap
    · rw [ite_eq_right c, Cut.arc_outside hA hN c]
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le c.1
    rw [ite_eq_left c, Int.toNat_natCast, Cut.arc_nat hA hN (by omega)]
    refine domEntry_root hA hN fun a l w => ?_
    obtain ⟨I, hb, gl, ai, jl⟩ := w
    have a1 := I.one_le
    obtain ⟨ga, -⟩ := al a l I hb gl
    have ag : g ≤ a := Nat.le_of_dvd (by omega) ga
    rcases hz with hz | hz
    · omega
    -- an item meeting the translate would contain a cut
    have aq : a ≤ q := by
      by_contra c'
      have : g ∣ a - q := Nat.dvd_sub ga gq
      have := Nat.le_of_dvd (by omega) this
      omega
    have inside : ∀ k, a ≤ k → k < a + l → ¬IsCut A k := fun k k1 k2 hc => by
      have := I.above k k1 k2
      have e : wordHeight (wordX A) (wordY A) k = 1 := hc.2
      omega
    rcases lt_or_ge (0 : ℤ) (y + T) with c' | c'
    · exact inside q aq (by omega) R.at_q
    · exact inside (q - 1) (by omega) (by omega) R.before_q
  rw [root y (Or.inl rfl), root (y + q) (Or.inr rfl)]
  exact Cut.arc_shift hA hN q0 gq' room R.le R.fit R.cut R.words R.at_q R.before_q T1 Tg lo hi

/-- **The placement lemma** (`subsec:full-domains`): with the repetition near both ends, every
interval meeting the word has a placement `g` away from both ends with the same residue and the
same entry. -/
theorem domC_placement [NeZero g] (hA : IsConnectedSkew A) (hN : span A = N)
    (al : AlignedItems A g) (gN : g ∣ N) (g2 : 2 ≤ g) (q0 : 0 < q) (gq : g ∣ q)
    (room : q + 4 * g ≤ N) (R : Repeats A N q g L) {L' : ℕ}
    (R' : Repeats (rotate A) N q g L') :
    ∀ T y, 1 ≤ T → T ≤ g → Cut.Valid N T y → ∃ z, Cut.Inner g N T z ∧
      (z : ZMod g) = (y : ZMod g) ∧ domC g N A hA T z = domC g N A hA T y := by
  have alr : AlignedItems (rotate A) g := al.rotate hA (by rw [hN]; exact gN)
  have hN' : span (rotate A) = N := span_rotate.trans hN
  refine Cut.placement_of_shift (c := domC g N A hA) gq room q0
    (fun T y T1 Tg lo hi => domC_shift hA hN al g2 q0 gq (by omega) R T1 Tg lo hi)
    fun T y T1 Tg yN far => ?_
  have e := domC_shift (isConnectedSkew_rotate hA) hN' alr g2 q0 gq (by omega) R'
    (y := (N : ℤ) - y - T) T1 Tg (by omega) (by omega)
  rw [← turn_domC hA hN (by omega), ← turn_domC hA hN (by omega)] at e
  unfold FullDiagonal.turn at e
  rwa [show (N : ℤ) - (N - y - T) - T = y by ring,
    show (N : ℤ) - (N - y - T + q) - T = y - q by ring] at e

end SkewExistenceAyb.FullDiagonal
