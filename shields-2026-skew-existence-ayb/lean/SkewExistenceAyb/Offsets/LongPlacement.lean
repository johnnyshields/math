/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.NaturalCase
import SkewExistenceAyb.Prefix.Growth
import SkewExistenceAyb.Layers.LateExtension

/-!
# The long placement at zero offset

The measurements of `lem:two-offsets` give the physical alignment and both gauges of a long item.
The two item margins supply translations into the interior window; the identities on the
translated word entries require a further comparison of the end pieces.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.Placements SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {N b c d a l : ℕ} [NeZero b]
variable {Fu : ℕ → ZMod b → HField}

private theorem preserves_iff_zero_offset {D t : ℕ} (Db : D ∣ b) :
    Preserves Fu c c D t ↔
      ∀ u, 0 < u → u < D → Function.Periodic (Fu u) (t : ZMod b) := by
  have Db' := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) Db
  constructor
  · intro p u u0 uD x
    refine p u u0 uD x (fun e => ?_)
    have z : (u : ZMod D) = 0 := by simpa only [sub_self, zero_add] using e.1
    have := Nat.le_of_dvd u0 ((ZMod.natCast_eq_zero_iff _ _).1 z)
    omega
  · exact fun p u u0 uD x _ => p u u0 uD x

private theorem periodic_gcd_zmod {f : ZMod b → HField} {t : ℕ}
    (p : Function.Periodic f (t : ZMod b)) : Function.Periodic f (Nat.gcd t b : ℕ) := by
  have q : Function.Periodic (fun x : ℕ => f x) t := by
    intro x
    simpa only [Nat.cast_add] using p (x : ZMod b)
  have r : Function.Periodic (fun x : ℕ => f x) b := by
    intro x
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero]
  intro z
  simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using Layers.periodic_gcd t b q r z.val

/-- At zero offset the exceptional grade is zero, so the positive-grade growth rules agree.
The least divisor condition extends to arbitrary multiple shifts by taking their gcd with `b`. -/
theorem offset_growth_zero {E : ℕ} (g : OffsetGrowth Fu 0 d E) :
    ∃ (n : ℕ) (δ : ℕ → ℕ), δ n = E ∧ δ 0 = d ∧ (∀ i < n, δ i ∣ δ (i + 1)) ∧
      (∀ i < n, Preserves Fu c c (δ i) (δ (i + 1))) ∧
      ∀ i < n, ∀ t, δ i ∣ t → Preserves Fu c c (δ i) t → δ (i + 1) ∣ t := by
  induction g with
  | base => exact ⟨0, fun _ => d, rfl, rfl, fun _ h => by omega, fun _ h => by omega,
      fun _ h => by omega⟩
  | @step D E _ DE Eb keeps least ih =>
    obtain ⟨n, δ, top, base, steps, per, min⟩ := ih
    let δ' := fun i => if i ≤ n then δ i else E
    have Db := DE.trans Eb
    have next : δ' n = D := by simpa [δ'] using top
    have last : δ' (n + 1) = E := ite_eq_right (by omega)
    have agree : ∀ i ≤ n, δ' i = δ i := fun _ hi => ite_eq_left hi
    refine ⟨n + 1, δ', last, (agree 0 (Nat.zero_le _)).trans base, ?_, ?_, ?_⟩
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
      · rwa [next, last]
      · rw [agree i (by omega), agree (i + 1) (by omega)]
        exact steps i lt
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
      · rw [next, last, preserves_iff_zero_offset Db]
        exact fun u u0 uD x => keeps u u0 uD x (fun e => (u0.ne' e).elim)
      · rw [agree i (by omega), agree (i + 1) (by omega)]
        exact per i lt
    · intro i hi t dt pt
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
      · rw [next] at dt pt
        rw [last]
        refine (least (t.gcd b) (Nat.dvd_gcd dt Db) (Nat.gcd_dvd_right _ _) ?_).trans
          (Nat.gcd_dvd_left _ _)
        intro u u0 uD x _
        exact periodic_gcd_zmod ((preserves_iff_zero_offset Db).1 pt u u0 uD) x
      · rw [agree i (by omega)] at dt pt
        rw [agree (i + 1) (by omega)]
        exact min i lt t dt pt

/-- The physical normalized lists give the full profiles and leading cycle of
`lem:proper-alignment` in the zero-offset placement. -/
theorem long_item_measurements {F G : Diagram} [NeZero d] (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) :
    (N : ZMod b) = c ∧ FullLists h.turn c b c Fu ∧
      ∃ B : ZMod d → HField, LeadingCycle h.turn c b c d B := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have step := S.step
  have c0 := S.width
  have phase : (N : ZMod b) = c := by
    have e : ((N - c : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.span.2
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  have ph := congrArg (ZMod.castHom S.dvd (ZMod d)) phase
  simp only [map_natCast] at ph
  obtain ⟨B, L, -⟩ := shorter_lists S
  have meas : FullLists h.turn c b c Fu := by
    intro u ub i i0 ui iN ile off
    have u0 : u = 0 → ¬ b ∣ i := by
      rintro rfl hi
      exact off ⟨by simp, (ZMod.natCast_eq_zero_iff _ _).2 hi⟩
    unfold Coequal.rx
    rw [show N - (i + c - u) = N + u - (0 + c) - i by omega]
    exact S.lists u ub i i0 (by omega) (by omega) u0 ile
  have lead : LeadingCycle h.turn c b c d B := by
    refine ⟨fun i j _ _ lt => S.reach i j (by omega), by omega, S.dvd, b0, ph,
      ?_, ?_, ?_, fun t p => L.least t (fun x => by simpa only [add_comm t x] using p x)⟩
    · intro i i0 ic off
      have val := meas 0 b0 i i0 (by omega) (by omega) (by omega) (fun e =>
        off ⟨rfl, (ZMod.natCast_eq_zero_iff _ _).1 e.2⟩)
      rw [Nat.sub_zero, L.leading, map_natCast] at val
      exact val
    · intro k k0 kc
      have e := S.lead_blank (-(k : ℤ)) (by push_cast; omega) (by omega)
      rw [L.leading, map_intCast] at e
      push_cast at e
      exact e
    · simpa only [Nat.zero_add, sub_self] using L.refl
  exact ⟨phase, meas, B, lead⟩

/-- `lem:proper-alignment` on the actual word of `lem:two-offsets` at zero offset.
No word overlap or end-piece repetition is an input to the alignment. -/
theorem long_item_alignment {F G A : Diagram} [NeZero d] (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (g : OffsetGrowth Fu 0 d b)
    (item : ItemOf F a l A) (positive : IsPositiveItem (wordX F) (wordY F) a (a + l))
    (width : b + c < l) :
    b ∣ a ∧ (l : ZMod b) = c ∧ 2 * b + c ≤ l ∧
      (∀ s, 0 < s → s < b → coeff s (item.nu h.left) = 0) ∧
      ∀ s, 0 < s → s < b → coeff s (item.mu h.left) = 0 := by
  obtain ⟨phase, meas, B, lead⟩ := long_item_measurements h S
  obtain ⟨n, δ, top, base, steps, keeps, least⟩ := offset_growth_zero (c := c) g
  exact lead.proper_alignment_growth meas ⟨base, top, steps, keeps, least⟩ phase item positive width

/-- The designated long item has actual end cuts, aligned margins and calibrated gauges.
Moving the first or last strip by the corresponding margin fits inside the interior window
without using a natural head or making a comparison on a cropped word. -/
theorem long_interval_placements {F G : Diagram} [NeZero d] (h : Coequal F G N)
    (S : ShorterLists h 0 b c d Fu) (g : OffsetGrowth Fu 0 d b)
    (place : LongInterval F N b c d) :
    ∃ (a l : ℕ) (A : Diagram) (I : ItemOf F a l A),
      b ∣ a ∧ b ∣ N - (a + l) ∧ 2 * b + c ≤ l ∧
      (∀ s, 0 < s → s < b → coeff s (I.nu h.left) = 0) ∧
      (∀ s, 0 < s → s < b → coeff s (I.mu h.left) = 0) ∧
      (∀ T ≤ b + c, ∀ x < b, InWindow N b T (a + x)) ∧
      ∀ T ≤ b + c, ∀ x, x + T ≤ N → N < x + T + b →
        InWindow N b T (x - (N - (a + l))) := by
  obtain ⟨a, l, pos, proper, -, left, right, width⟩ := place
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have long : 2 * b + c ≤ l := width.elim (fun w => by omega) (fun w => w.2.1)
  obtain ⟨A, I⟩ := exists_itemOf h.left pos (h.span_left ▸ proper)
  rw [Nat.add_sub_cancel_left] at I
  obtain ⟨da, pl, -, nu, mu⟩ := long_item_alignment h S g I pos (by omega)
  have phase : (N : ZMod b) = c := by
    have e : ((N - c : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.span.2
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  have dt : b ∣ N - (a + l) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), Nat.cast_add, phase,
      (ZMod.natCast_eq_zero_iff _ _).2 da, zero_add, pl, sub_self]
  exact ⟨a, l, A, I, da, dt, long, nu, mu, fun T hl x hx => ⟨by omega, by omega⟩,
    fun T hl x fit req => ⟨by omega, by omega⟩⟩

end SkewExistenceAyb.Offsets
