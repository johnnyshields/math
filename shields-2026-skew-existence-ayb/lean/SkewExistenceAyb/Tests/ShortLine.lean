/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.ShortLaw

/-!
# The line at two private endpoints, for a word without longer entries

When no entry of reach at least `b` survives, the offsets of the zero-shift equation from
`b - T` on contribute nothing, so the line of `eq:cut-difference` holds at every positive reach
with the arms periodic at the grades below `b`: the input `Short.LineAll` of the descent, at
threshold `0`.

* `lineAll_of_below`.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {l b c d : ℕ} {F₀ G : Diagram} {F : ℕ → ZMod b → HField}

open Short in
/-- **`Short.LineAll` at threshold `0`** for a word with no entry of reach at least `b`. -/
theorem lineAll_of_below [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (periodic : ∀ u i, u < b → u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    (below : ∀ y R : ℕ, b ≤ R → cI h y (y + R) = 0) :
    Short.LineAll 0 c l b B (diffZ h b) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have shiftb : ∀ z : ℕ, ((z + b : ℕ) : ZMod b) = z := fun z => by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have bd : (b : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdb
  set Δ := diffZ h b with hΔ
  have supp : ∀ T y, Δ T y ≠ 0 → Short.Valid l b T y := fun T y => diffZ_supp h
  have row0 : ∀ p, cI h 0 p = 0 := fun p => ent_cM_row_zero _ _ _
  have col0 : ∀ x p, l ≤ p → cI h x p = 0 := fun x p hp => by
    unfold cI
    rw [show l - p = 0 by omega]
    exact ent_cM_col_zero _ _ _
  have indiv : ∀ R : ℕ, b ≤ R → ∀ z : ℕ,
      (z : ZMod d) ≠ 0 ∨ (z : ZMod d) + R ≠ c → cI h z (z + R) = 0 :=
    fun R hR z _ => below z R hR
  intro T x hT ih hxb hxl hp hend
  have yarm : ∀ p u : ℕ, p ≤ l → yI h (p + u) p = (h.board 0 hreach).arm u (p + u) := by
    intro p u hp
    change _ = armF (SkewExistenceAyb.ent h.xM) l 0 u (p + u)
    rw [armF, ite_eq_left (by omega), show l + u - 0 - (p + u) = l - p by omega]
    rfl
  have T0 : 0 < T := by omega
  have xv : Valid l b T x := by
    unfold Valid
    omega
  set n := max 1 (b - T) with hn
  have ends : ∀ u < n, yI h (x + T + u) (x + T) = yI h (x + b + T + u) (x + b + T) := by
    intro u hu
    rw [yarm _ _ (by omega), yarm _ _ (by omega), periodic _ _ (by omega) (by omega) (by omega),
      periodic _ _ (by omega) (by omega) (by omega), show x + b + T + u = x + T + u + b by omega,
        shiftb]
  have starts : ∀ s < n, s ≤ x → s ≤ x + b →
      yI h x (x - s) = yI h (x + b) (x + b - s) := by
    intro s hs h1 h2
    have e1 := yarm (x - s) s (by omega)
    have e2 := yarm (x + b - s) s (by omega)
    rw [Nat.sub_add_cancel h1] at e1
    rw [Nat.sub_add_cancel h2] at e2
    rw [e1, e2, periodic _ _ (by omega) (by omega) (by omega), periodic _ _ (by omega) (by omega)
      (by omega),
      shiftb]
  have xb : ((x + b : ℕ) : ZMod d) = x := by rw [Nat.cast_add, bd, add_zero]
  have farC : ∀ s, n ≤ s → ∀ z : ℕ, (z : ZMod d) = x → cI h z (z + T + s) = 0 := by
    intro s hs z ez
    rw [Nat.add_assoc]
    exact indiv _ (by omega) z (Or.inl (by rwa [ez]))
  have farO : ∀ s, n ≤ s → ∀ z : ℕ, ((z + T : ℕ) : ZMod d) = (x : ZMod d) + T →
      cI h (z - s) (z + T) = 0 := by
    intro s hs z ez
    by_cases hsz : s ≤ z
    swap
    · rw [show z - s = 0 by omega, row0]
    rw [show z + T = z - s + (T + s) by omega]
    refine indiv _ (by omega) _ (Or.inr ?_)
    have er : ((z - s : ℕ) : ZMod d) + ((T + s : ℕ) : ZMod d) = (x : ZMod d) + T := by
      rw [← ez, ← Nat.cast_add, show z - s + (T + s) = z + T by omega]
    rwa [er]
  have eC : ((x + T : ℕ) : ZMod d) = (x : ZMod d) + T := by rw [Nat.cast_add]
  have eO : ((x + b + T : ℕ) : ZMod d) = (x : ZMod d) + T := by rw [Nat.cast_add, xb]
  have longC : ∀ s, 0 < s → cI h x (x + T + s) = cI h (x + b) (x + b + T + s) := by
    intro s hs
    by_cases hv : x + b + (T + s) < l
    · have z : Δ (T + s) x = 0 := (ih _ (by omega)).zero _ (Or.inl hp)
      rw [hΔ, diffZ_valid h ⟨by omega, hv⟩, ← Nat.add_assoc, ← Nat.add_assoc] at z
      exact sub_eq_zero.1 z
    rw [col0 (x + b) _ (by omega), Nat.add_assoc,
      indiv _ (by omega) x (Or.inl hp)]
  have longO : ∀ s, 0 < s → cI h (x - s) (x + T) = cI h (x + b - s) (x + b + T) := by
    intro s hs
    by_cases hs' : b - T ≤ s
    · have e1 : cI h (x - s) (x + T) = 0 := by
        by_cases hsz : s ≤ x
        swap
        · rw [show x - s = 0 by omega, row0]
        rw [show x + T = x - s + (T + s) by omega]
        refine indiv _ (by omega) _ (Or.inr ?_)
        have er : ((x - s : ℕ) : ZMod d) + ((T + s : ℕ) : ZMod d) = (x : ZMod d) + T := by
          rw [← eC, ← Nat.cast_add, show x - s + (T + s) = x + T by omega]
        rwa [er]
      have e2 : cI h (x + b - s) (x + b + T) = 0 := by
        by_cases hsz : s ≤ x + b
        swap
        · rw [show x + b - s = 0 by omega, row0]
        rw [show x + b + T = x + b - s + (T + s) by omega]
        refine indiv _ (by omega) _ (Or.inr ?_)
        have er : ((x + b - s : ℕ) : ZMod d) + ((T + s : ℕ) : ZMod d) = (x : ZMod d) + T := by
          rw [← eO, ← Nat.cast_add, show x + b - s + (T + s) = x + b + T by omega]
        rwa [er]
      rw [e1, e2]
    have hv : Valid l b (T + s) (x - s) := by
      unfold Valid
      omega
    have z : Δ (T + s) (x - s) = 0 := by
      refine (ih _ (by omega)).zero _ (Or.inr ?_)
      have er : ((x - s : ℕ) : ZMod d) + ((T + s : ℕ) : ZMod d) = (x : ZMod d) + T := by
        rw [← eC, ← Nat.cast_add, show x - s + (T + s) = x + T by omega]
      rwa [er]
    rw [hΔ, diffZ_valid h hv, show x - s + (T + s) = x + T by omega,
      show x - s + b = x + b - s by omega,
      show x + b - s + (T + s) = x + b + T by omega] at z
    exact sub_eq_zero.1 z
  have key := zero_line_trunc h hreach (x := x) (x' := x + b) (n := n) T0 (by omega)
    (by omega) (by omega) ends starts longC longO (fun s hs => farC s hs x rfl)
    (fun s hs => farO s hs x eC)
  have d0 : yI h x x = B x := by
    have e := yarm x 0 (by omega)
    rw [Nat.add_zero] at e
    rw [e, periodic _ _ (by omega) (by omega) (by omega), L.leading, map_natCast]
  have dT : yI h (x + T) (x + T) = -B ((c : ZMod d) - T - x) := by
    have e := yarm (x + T) 0 (by omega)
    rw [Nat.add_zero] at e
    rw [e, periodic _ _ (by omega) (by omega) (by omega), L.leading, map_natCast, Nat.cast_add,
      sub_sub,
      add_comm (T : ZMod d), L.refl, neg_neg]
  rw [d0, dT] at key
  rw [hΔ, diffZ_valid h xv]
  linear_combination key

end SkewExistenceAyb.Tests
