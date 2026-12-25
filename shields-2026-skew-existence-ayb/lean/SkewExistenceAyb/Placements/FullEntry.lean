/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.FullLists
import SkewExistenceAyb.FullDiagonal.PostInputs

/-!
# The leading list from the entry data

The leading list of the stable step is `-G` for the profile `G` of `TopLists` (`eq:full-lists`).
With the least period `d` of `G` dividing `g`, the entry data give the period of the leading arm
off the grid, its blank at `-H`, and `Leading` (`lem:lowest`).
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Top SkewGluing

variable {F G : Diagram} {N n g H d : ℕ} {h : Coequal F G N} {φ ψ : PowerSeries HField}
  {hreach : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0}

/-- **`Stable` and `Leading` from the entry data** of `sec:top` (`T`, in any normalized
substitution `ψ`), for `g` a multiple of `d` dividing the step `p`, and the periods of the lists
of positive grade. -/
theorem stable_of_topLists [NeZero g] (span : N = n + H) (dvd : g ∣ N) (hdg : d ∣ g) {p q : ℤ}
    (gp : (g : ℤ) ∣ p) {G₀ : ℤ → HField} {x : ℕ → ℤ → HField}
    (T : TopLists N p d H q G₀ x (yList h ψ H)) (ψ0 : PowerSeries.constantCoeff ψ = 0)
    (ψ1 : PowerSeries.coeff 1 ψ = 1)
    (entries : ∀ a b, a ≤ N → b ≤ N → a + b < n + g →
      substXY φ (SkewExistenceAyb.ent h.turn.xM) a b = SkewExistenceAyb.ent h.turn.xM a b)
    (period : ∀ v : ℕ, 0 < v → v < g → ∀ i : ℤ, (v = H → ¬(g : ℤ) ∣ i) → 0 ≤ i → i + g ≤ N →
      i + g ≤ N + (H : ℕ) - v → yList h φ H v (i + g) = yList h φ H v i) :
    Stable n g H h hreach φ ∧
      (0 < H → stableList g H h hreach 0 (-(H : ZMod g)) = 0) ∧
      ∃ B : ZMod d → HField, Leading hdg B (stableList g H h hreach) H ∧
        ∀ j ≤ H, B (-(j : ZMod d)) = 0 := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have d0 : 0 < d := by exact_mod_cast T.d_pos
  have : NeZero d := ⟨d0.ne'⟩
  have Hd : H < d := by exact_mod_cast T.H_lt
  have Hg : H < g := lt_of_lt_of_le Hd (Nat.le_of_dvd g0 hdg)
  have five : 5 * g ≤ N := by
    have h1 := Int.le_of_dvd T.p_pos gp
    have h2 : 5 * p ≤ N := T.toTopData.five
    omega
  -- the profile is read by the leading arm
  have arm : ∀ i : ℕ, i + g ≤ N → ¬g ∣ i →
      (h.turn.board H hreach).arm 0 (N - i) = -G₀ i := by
    intro i hi off
    have low : ∀ k ≤ 1, PowerSeries.coeff k ψ = PowerSeries.coeff k PowerSeries.X := by
      intro k hk
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, ψ0, PowerSeries.constantCoeff_X]
      · rw [ψ1, PowerSeries.coeff_one_X]
    have same : yList h ψ H 0 i = yList h φ H 0 i := by
      unfold yList
      split_ifs with c
      · rw [entries _ _ (by omega) (by omega) (by omega)]
        exact FullDiagonal.substXY_eq_self le_rfl low (m := n)
          (fun a b _ _ hab => hreach a b (by omega)) (by omega)
      · rfl
    have y := T.y_zero i (by omega) (by omega) (fun _ c => off (by
      have := gp.trans c
      exact_mod_cast this))
    rw [arm_eq_yList h hreach span entries g0 (Nat.sub_le _ _) (by omega),
      show N - (N - i) = i by omega, ← same, y]
  have GP : ∀ i j : ℤ, (d : ℤ) ∣ j - i → G₀ i = G₀ j := by
    rintro i j ⟨k, hk⟩
    have := (T.G_periodic.int_mul k) i
    simp only [Int.cast_id] at this
    rw [show i + k * (d : ℤ) = j by rw [mul_comm, ← hk]; ring] at this
    exact this.symm
  set B : ZMod d → HField := fun s => -G₀ (-(s.val : ℤ)) with hB
  have Bval : ∀ i : ℤ, B (i : ZMod d) = -G₀ (-i) := by
    intro i
    change -G₀ _ = -G₀ _
    rw [GP (-((i : ZMod d).val : ℤ)) (-i)]
    rw [ZMod.val_intCast]
    have := Int.emod_add_mul_ediv i d
    exact ⟨-(i / d), by linear_combination this⟩
  have G0 : G₀ 0 = 0 := T.G_blank 0 le_rfl (by omega)
  have lead : ∀ r : ZMod g, stableList g H h hreach 0 r = B (ZMod.castHom hdg (ZMod d) r) := by
    intro r
    have hr := ZMod.val_lt r
    have c : ZMod.castHom hdg (ZMod d) r = ((r.val : ℤ) : ZMod d) := by
      rw [ZMod.castHom_apply, ← ZMod.natCast_val, Int.cast_natCast]
    rw [c, Bval]
    unfold stableList
    split_ifs with hz
    · rw [hz.1, ZMod.val_zero, Nat.cast_zero, neg_zero, G0, neg_zero]
    have r0 : r ≠ 0 := fun e => hz ⟨e, Or.inr rfl⟩
    have v0 : r.val ≠ 0 := fun e => r0 ((ZMod.val_eq_zero r).1 e)
    have off : ¬g ∣ N - (2 * g + r.val) := fun c => by
      have h1 := Nat.dvd_sub dvd c
      rw [show N - (N - (2 * g + r.val)) = 2 * g + r.val by omega,
        Nat.dvd_add_right (dvd_mul_left g 2)] at h1
      exact v0 (Nat.eq_zero_of_dvd_of_lt h1 hr)
    have a := arm (N - (2 * g + r.val)) (by omega) off
    rw [show N - (N - (2 * g + r.val)) = 2 * g + r.val by omega] at a
    rw [a]
    congr 1
    refine GP _ _ ?_
    have dN : (d : ℤ) ∣ N := by exact_mod_cast hdg.trans dvd
    have dg : (d : ℤ) ∣ g := by exact_mod_cast hdg
    have e : -(r.val : ℤ) - ((N - (2 * g + r.val) : ℕ) : ℤ) = 2 * g - N := by omega
    rw [e]
    exact (dg.mul_left 2).sub dN
  have L : Leading hdg B (stableList g H h hreach) H := by
    refine ⟨Hd, lead, fun s => ?_, ?_, fun s hs => ?_⟩
    · have e : (-(H : ZMod d) - s) = ((-(H : ℤ) - (s.val : ℤ) : ℤ) : ZMod d) := by
        push_cast [ZMod.natCast_zmod_val]
        ring
      have es : s = ((s.val : ℤ) : ZMod d) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [e, Bval]
      conv_rhs => rw [es, Bval]
      rw [show -(-(H : ℤ) - (s.val : ℤ)) = (H : ℤ) - -(s.val : ℤ) by ring, T.G_odd]
    · have := Bval 0
      rwa [Int.cast_zero, neg_zero, G0, neg_zero] at this
    · have per : Function.Periodic G₀ (s.val : ℤ) := by
        intro i
        have := hs ((-i - s.val : ℤ) : ZMod d)
        have e : (s + ((-i - s.val : ℤ) : ZMod d)) = ((-i : ℤ) : ZMod d) := by
          push_cast [ZMod.natCast_zmod_val]
          ring
        rw [e, Bval, Bval, neg_neg, show -(-i - (s.val : ℤ)) = i + s.val by ring] at this
        exact (neg_injective this).symm
      have dv : (d : ℤ) ∣ (s.val : ℤ) := T.G_least _ per
      have : d ∣ s.val := by exact_mod_cast dv
      exact (ZMod.val_eq_zero s).1 (Nat.eq_zero_of_dvd_of_lt this (ZMod.val_lt s))
  have blank : 0 < H → stableList g H h hreach 0 (-(H : ZMod g)) = 0 := by
    intro _
    have e : ZMod.castHom hdg (ZMod d) (-(H : ZMod g)) = ((-(H : ℤ) : ℤ) : ZMod d) := by
      rw [map_neg, map_natCast]
      push_cast
      rfl
    rw [lead, e, Bval, neg_neg, T.G_blank H (by omega) le_rfl, neg_zero]
  have leading : ∀ I, g ≤ I → I + g ≤ N → ¬g ∣ I →
      (h.turn.board H hreach).arm 0 I = (h.turn.board H hreach).arm 0 (I + g) := by
    intro I hgI hIg off
    have off1 : ¬g ∣ N - I := fun c => by
      have h1 := Nat.dvd_sub dvd c
      rw [show N - (N - I) = I by omega] at h1
      exact off h1
    have off2 : ¬g ∣ N - (I + g) := fun c => by
      have h1 := Nat.dvd_sub dvd (c.add (dvd_refl g))
      rw [show N - (N - (I + g) + g) = I by omega] at h1
      exact off h1
    have a := arm (N - I) (by omega) off1
    have b := arm (N - (I + g)) (by omega) off2
    rw [show N - (N - I) = I by omega] at a
    rw [show N - (N - (I + g)) = I + g by omega] at b
    rw [a, b]
    congr 1
    refine GP _ _ ?_
    have dg : (d : ℤ) ∣ g := by exact_mod_cast hdg
    have e : ((N - (I + g) : ℕ) : ℤ) - ((N - I : ℕ) : ℤ) = -(g : ℤ) := by omega
    rw [e]
    exact dg.neg_right
  refine ⟨⟨span, Hg, dvd, five, entries, period, leading⟩, blank, B, L, fun j jH => ?_⟩
  have := Bval (-(j : ℤ))
  rw [Int.cast_neg, Int.cast_natCast, neg_neg, T.G_blank j (by omega) (by exact_mod_cast jH),
    neg_zero] at this
  exact this

end SkewExistenceAyb.Placements
