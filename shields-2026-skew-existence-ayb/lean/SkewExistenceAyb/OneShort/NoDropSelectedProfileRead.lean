/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropIntegerProfileBridge
import SkewExistenceAyb.OneShort.NoDropRawShorterLists

/-! Fitted physical reads of the selected cyclic profile. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock SkewRestorationClock.Words

/-- Every permitted positive-grade selected cyclic value reads the same box profile at the
reversed integer coordinate, including the low-boundary blank and the exceptional grade. -/
theorem selected_positive_profile_read {F B : Diagram} {m c n Q d b Hstep : ℕ}
    {h : Coequal F B (m + c)} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    {G : ℤ → HField} {Fu : ℕ → ZMod b → HField}
    (c0 : 0 < c) (nm : n ≤ m)
    (T : TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
      (boxX X' m φ) (boxY Y' m φ (m - n)))
    (SL : ShorterLists h (m - n) b c d Fu) (bQ : b ∣ Q) (Hb : Hstep ∣ b)
    (undo : ∀ u < Q, ∀ i j, i + j = n + u →
      substXY φ Y' i j = ent h.turn.xM i j) :
    ∀ u, 0 < u → u < Hstep → ∀ i : ℤ,
      (u = m - n → ¬(Hstep : ℤ) ∣ i) →
      Fu u (i : ZMod b) = boxY Y' m φ (m - n) u (((m : ℤ) - i) % Q) := by
  classical
  have Q0 : 0 < Q := by exact_mod_cast T.p_pos
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos bQ Q0
  have b_le : b ≤ Q := Nat.le_of_dvd Q0 bQ
  have HQ : Hstep ≤ b := Nat.le_of_dvd b0 Hb
  have mQ : Q ∣ m := by exact_mod_cast T.p_dvd_N
  have mb : b ∣ m := bQ.trans mQ
  have five : 5 * Q ≤ m := by have x := T.five; exact_mod_cast x
  have Hlt : m - n < d := by exact_mod_cast T.H_lt
  have db := SL.dvd
  have d_le : d ≤ b := Nat.le_of_dvd b0 db
  intro u u0 uH i off
  have ub : u < b := by omega
  have uQ : u < Q := by omega
  set s : ℤ := ((m : ℤ) - i) % Q with hs
  have s0 : 0 ≤ s := Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt Q0)
  have sQ : s < Q := Int.emod_lt_of_pos _ (by exact_mod_cast Q0)
  have modQ : (Q : ℤ) ∣ ((m : ℤ) - i) - s := by
    exact (Int.mod_modEq ((m : ℤ) - i) Q).dvd
  have bQZ : (b : ℤ) ∣ (Q : ℤ) := by exact_mod_cast bQ
  have modb : (b : ℤ) ∣ ((m : ℤ) - i) - s := bQZ.trans modQ
  have mbZ : (b : ℤ) ∣ (m : ℤ) := by exact_mod_cast mb
  have castS : (s : ZMod b) = -(i : ZMod b) := by
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub s ((m : ℤ) - i) b).2 modb
    have m0 : ((m : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 mb
    simpa only [Int.cast_sub, Int.cast_natCast, m0, zero_sub] using h
  have offS : u = m - n → ¬(b : ℤ) ∣ s := by
    intro uh sd
    apply off uh
    have bd : (b : ℤ) ∣ i := by
      have z := (mbZ.sub modb).sub sd
      convert z using 1
      ring_nf
    exact (by exact_mod_cast Hb : (Hstep : ℤ) ∣ (b : ℤ)).trans bd
  by_cases fit : (m - n : ℤ) < s + u
  · let I : ℕ := m - s.toNat
    have Is : I + s.toNat = m := by dsimp [I]; omega
    have castI : (I : ZMod b) = (i : ZMod b) := by
      have e : ((I : ℤ) : ZMod b) = (i : ZMod b) := by
        have iz : (I : ℤ) = (m : ℤ) - s := by dsimp [I]; omega
        rw [iz]
        simp only [Int.cast_sub, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).2 mb, zero_sub,
          castS, neg_neg]
      simpa only [Int.cast_natCast] using e
    have offI : u = m - n → ¬b ∣ I := by
      intro uh div
      have is : (I : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 div
      have ii : (i : ZMod b) = 0 := castI ▸ is
      have idiv : (b : ℤ) ∣ i := (ZMod.intCast_zmod_eq_zero_iff_dvd i b).1 ii
      exact off uh ((by exact_mod_cast Hb : (Hstep : ℤ) ∣ (b : ℤ)).trans idiv)
    have ls := SL.lists u ub I (by dsimp [I]; omega) (by omega) (by omega) offI (by omega)
    have box : boxY Y' m φ (m - n) u s =
        substXY φ Y' I (n + u - I) := by
      rw [boxY, ite_eq_left (by omega), show ((m : ℤ) - s).toNat = I by dsimp [I]; omega,
        show (s + (u : ℤ) - (m - n : ℕ)).toNat = n + u - I by dsimp [I]; omega]
    rw [undo u uQ I (n + u - I) (by dsimp [I]; omega)] at box
    rw [show m + c + u - (m - n + c) - I = n + u - I by omega] at ls
    rw [box, ls, castI]
  · have zeroBox : boxY Y' m φ (m - n) u s = 0 := by
      by_contra nz
      have supp := T.y_supp u s nz
      omega
    have nzS : s = 0 → u < m - n := by
      intro zs
      have ule : u ≤ m - n := by omega
      rcases lt_or_eq_of_le ule with lt | eq
      · exact lt
      · have no := offS eq
        apply False.elim
        apply no
        rw [zs]
        exact dvd_zero _
    have blankCond : ((u : ℤ) - (m - n + c : ℕ) ≤ -s ∧ -s ≤ -1) ∨
        ((u : ℤ) - (m - n : ℕ) < -s ∧ -s ≤ c) ∨
        (u < m - n ∧ (u : ℤ) - (m - n : ℕ) ≤ -s ∧ -s ≤ 0) := by
      by_cases sz : s = 0
      · exact Or.inr (Or.inr ⟨nzS sz, by omega, by omega⟩)
      · exact Or.inl ⟨by omega, by omega⟩
    have blank := SL.lower_blank u (by omega) (-s) blankCond
      (fun uh div => offS uh (dvd_neg.mp div))
    have classEq : ((-s : ℤ) : ZMod b) = (i : ZMod b) := by
      rw [Int.cast_neg, castS, neg_neg]
    rw [classEq] at blank
    rw [zeroBox]
    exact blank

/-- The exact integer profile used by `stable_of_period` on this selected box. -/
noncomputable def selectedStableProfile (Y' : ℕ → ℕ → HField) (φ : PowerSeries HField)
    (m n Q : ℕ) (G : ℤ → HField) (u : ℕ) (t : ℤ) : HField :=
  if u = 0 then -G t else boxY Y' m φ (m - n) u (t % Q)

/-- An integer chain on the actual stable-period profile transfers to `OffsetGrowth` for the
same raw `ShorterLists` profile. The integer chain itself remains an explicit input. -/
theorem selected_integer_growth_to_offset {F B : Diagram} {m c n Q d b : ℕ}
    {h : Coequal F B (m + c)} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    {G : ℤ → HField} {Fu : ℕ → ZMod b → HField}
    (c0 : 0 < c) (nm : n ≤ m)
    (T : TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
      (boxX X' m φ) (boxY Y' m φ (m - n)))
    (SL : ShorterLists h (m - n) b c d Fu) (bQ : b ∣ Q)
    (undo : ∀ u < Q, ∀ i j, i + j = n + u →
      substXY φ Y' i j = ent h.turn.xM i j)
    (chain : IntegerOffsetGrowth (selectedStableProfile Y' φ m n Q G) (m - n) d b b) :
    OffsetGrowth Fu (m - n) d b := by
  have Q0 : 0 < Q := by exact_mod_cast T.p_pos
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos bQ Q0
  let : NeZero b := ⟨Nat.ne_of_gt b0⟩
  have mQ : Q ∣ m := by exact_mod_cast T.p_dvd_N
  have mb : (b : ℤ) ∣ (m : ℤ) := by exact_mod_cast bQ.trans mQ
  have read : ∀ D, D ∣ b → ∀ u, 0 < u → u < D → ∀ i : ℤ,
      (u = m - n → ¬(D : ℤ) ∣ i) →
      Fu u (i : ZMod b) = selectedStableProfile Y' φ m n Q G u ((m : ℤ) - i) := by
    intro D Db u u0 uD i off
    rw [selectedStableProfile, ite_eq_right (by omega : u ≠ 0)]
    exact selected_positive_profile_read c0 nm T SL bQ Db undo u u0 uD i off
  exact (integer_growth_to_selected_profile SL.dvd mb read chain).2

end SkewExistenceAyb.OneShort
