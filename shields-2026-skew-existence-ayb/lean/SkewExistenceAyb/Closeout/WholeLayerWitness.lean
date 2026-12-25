/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SmallRes.WholeLayer
import SkewExistenceAyb.Closeout.CapPeriodWitness

/-!
# A coequal instance of the hypotheses of `lem:whole-layer`

The coequal pair of span `15` of `Prefix/FlatWitness.lean` carries the data of
`SmallRes.whole_layer_full` with `d = 3`, `H = 0`, `c = 0`, `Q = 3`, both first diagonals being
full.  So the coequality, the carrier data and the lag are consistent together.  Since `c = 0` there
is no positive layer, and the instance exercises only the first alternative.
-/

namespace SkewExistenceAyb.Closeout

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Flat
  SkewExistenceAyb.Layers

theorem whole_layer_instance :
    ∃ (F G : Diagram) (S : Carrier HField 3) (h : Coequal F G (S.m + S.c)) (D : ℕ),
      S.X = ent h.xM ∧ S.Y = ent h.turn.xM ∧ (∀ i < D, uA h.left i = uA h.right i) ∧
      uA h.left D ≠ uA h.right D ∧ S.Q = 3 ∧ S.m = 15 ∧ S.c = 0 := by
  have rotG := flatG.rot
  rw [show SG.image (15 - ·) = {2, 3, 5, 6, 8, 11, 14} by decide] at rotG
  obtain ⟨-, low, ne, -⟩ := first.lag
  have lowX : VanishesBelow (ent coequal.xM) 15 15 := Coequal.Lower.vanishesBelow lowerF
  have lowY : VanishesBelow (ent coequal.turn.xM) 15 15 :=
    Coequal.Lower.vanishesBelow (Flat.lower coequal.turn flatF rotG)
  have box : ∀ (M : Matrix (Fin (15 + 1)) (Fin (15 + 1)) HField) (i j : ℕ),
      15 + 1 ≤ i ∨ 15 + 1 ≤ j → ent M i j = 0 := fun M i j h => by
    unfold SkewExistenceAyb.ent
    rw [dite_eq_right (by omega)]
  have row : ∀ {B : Diagram} (h : Coequal F B 15) (j : ℕ), ent h.xM 0 j = 0 := fun h j => by
    by_cases c : j < 15 + 1
    · rw [ent_of_lt _ (Nat.succ_pos 15) c]
      exact h.xM_zero_row _
    · exact box _ _ _ (Or.inr (by omega))
  have below : ∀ {B : Diagram} (h : Coequal F B 15), VanishesBelow (ent h.xM) 15 15 →
      ∀ i j, i + j < 15 → ent h.xM i j = 0 := fun h v i j c =>
    v i j (by omega) (by omega) c
  have dX : ∀ i, 0 < i → i < 15 → ent coequal.xM i (15 - i)
      = (if i ∈ SF then 1 else 0) - (if i ∈ SG then 1 else 0) := fun i i0 i15 =>
    Flat.diag coequal flatF flatG i0 i15
  let S : Carrier HField 3 :=
    { m := 15
      H := 0
      c := 0
      Q := 3
      X := ent coequal.xM
      Y := ent coequal.turn.xM
      g := capCycle3
      hH := by omega
      hd := le_rfl
      hdm := by norm_num
      hm := by omega
      hQ := by omega
      hQm := by omega
      hdQ := dvd_rfl
      X_skew := coequal.ent_skew
      Y_skew := coequal.turn.ent_skew
      X_row := row coequal
      Y_row := row coequal.turn
      polarized := fun a ha b hb e he => coequal.polarized ha hb he
      X_below := below coequal lowX
      Y_below := fun i j c => below coequal.turn lowY i j (by omega)
      a_supp := fun i j total ne0 => by
        have i0 : i ≠ 0 := fun c => ne0 (c ▸ row coequal j)
        have j0 : j ≠ 0 := fun c => ne0 (by
          rw [coequal.ent_skew, c, row coequal, neg_zero])
        have e : j = 15 - i := by omega
        rw [e, dX i (by omega) (by omega)] at ne0
        have table : ∀ k < 15, 0 < k → (k ∈ SF ↔ ¬k ∈ SG) → 3 ∣ k ∧ 3 ≤ k ∧ k ≤ 12 := by
          decide
        refine table i (by omega) (by omega) ?_
        by_cases a : i ∈ SF <;> by_cases b : i ∈ SG <;> simp [a, b] at ne0 ⊢
      aQ := by
        rw [show 15 - 3 = 15 - 3 from rfl, dX 3 (by omega) (by omega),
          ite_eq_left (show 3 ∈ SF by decide), ite_eq_right (show 3 ∉ SG by decide), sub_zero]
        exact one_ne_zero
      G_eq := fun i i0 i15 off => by
        have ni : ¬3 ∣ i := fun c => off ⟨by
          rw [Nat.cast_zero, sub_zero]
          exact Int.natCast_dvd_natCast.2 c, Nat.dvd_sub (by norm_num) c⟩
        rw [Nat.sub_zero]
        have d := Flat.diag coequal.turn flatF rotG (i := i) i0 i15
        change ent coequal.turn.xM i (15 - i) = _ at d
        rw [d]
        have table : ∀ k < 15, ¬3 ∣ k →
            ((if k ∈ SF then (1 : ℤ) else 0)
              - (if k ∈ ({2, 3, 5, 6, 8, 11, 14} : Finset ℕ) then 1 else 0))
            = (if k % 3 = 1 then 1 else if k % 3 = 2 then -1 else 0) := by
          decide
        have h := congrArg (fun z : ℤ => (z : HField)) (table i i15 ni)
        simp only [Int.cast_sub, apply_ite (fun z : ℤ => (z : HField)), Int.cast_neg,
          Int.cast_one, Int.cast_zero] at h
        rw [h]
        have m1 : ((i : ZMod 3) = 1) ↔ i % 3 = 1 := by
          rw [← ZMod.natCast_mod, show (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) by simp]
          exact ⟨fun h => by
            have := congrArg ZMod.val h
            rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this,
            fun h => by rw [h]⟩
        have m2 : ((i : ZMod 3) = 2) ↔ i % 3 = 2 := by
          rw [← ZMod.natCast_mod, show (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) by simp]
          exact ⟨fun h => by
            have := congrArg ZMod.val h
            rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this,
            fun h => by rw [h]⟩
        simp only [capCycle3, m1, m2]
      g_per := fun h per => by
        have := capCycle3_data.least h.val fun s => by
          rw [ZMod.natCast_zmod_val]
          exact per s
        rw [← ZMod.natCast_zmod_val h]
        exact (ZMod.natCast_eq_zero_iff _ _).2 this
      g_odd := fun s => by
        have := capCycle3_data.odd s
        rwa [Int.cast_zero] at this
      g_blank := fun i h1 h2 => by
        obtain rfl : i = 0 := by omega
        have a : (0 : ZMod 3) ≠ 1 := by decide
        have b : (0 : ZMod 3) ≠ 2 := by decide
        simp [capCycle3, a, b] }
  exact ⟨F, G, S, coequal, 3, rfl, rfl, low, ne, rfl, rfl, rfl⟩

end SkewExistenceAyb.Closeout
