/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsLeafMean

/-!
# Gauges at a wider physical owner

A real matched item is used throughout. The full-cycle short-conjugation tests
are stated explicitly: this file does not infer a global reach bound from the
support of a separate older layer.
-/

namespace SkewExistenceAyb.WiderPhysicalOwnerGauge

open Finset PowerSeries SkewGluing SkewRestorationClock.Words

variable {F G D E : Diagram} {N A L b ρ ε h : ℕ} {H : Coequal F G N}

/-- Exact full-cycle fit for the separate older layer in `subsec:cell-open`.
The two older-layer indices are positive and below its grid modulus, and the
whole physical test lies inside the item's shortened rectangle. -/
theorem lone_reach_fit (phase : ε < ρ) (rhob : ρ < b) (grid : 3 * b ≤ h)
    (wide : 3 * b + ρ ≤ L) {j w s : ℕ}
    (jlo : ρ - ε < j) (jhi : j ≤ ρ - ε + b) (wb : w < b) (sw : s ≤ w) :
    ρ < j + ε ∧ j + w < L - ρ ∧
      0 < j - (ρ - ε) ∧ j - (ρ - ε) < h ∧
      0 < j + s - (ρ - ε) ∧ j + s - (ρ - ε) < h := by omega

/-- At both relative indices in the short-conjugation test a separately supported
older board vanishes. This does not assert anything about the live board. -/
theorem lone_reach_old_terms {R : ℕ → ℕ → HField}
    (old : ∀ i j, R i j ≠ 0 → h ∣ i ∧ h ∣ j)
    (phase : ε < ρ) (rhob : ρ < b) (grid : 3 * b ≤ h)
    (wide : 3 * b + ρ ≤ L) {j w s v t : ℕ}
    (jlo : ρ - ε < j) (jhi : j ≤ ρ - ε + b) (wb : w < b) (sw : s ≤ w) :
    R (j - (ρ - ε)) v = 0 ∧ R (j + s - (ρ - ε)) t = 0 := by
  obtain ⟨_, _, p, q, r, u⟩ := lone_reach_fit phase rhob grid wide jlo jhi wb sw
  constructor <;> by_contra ne
  · exact (Nat.not_le_of_lt q) (Nat.le_of_dvd p (old _ _ ne).1)
  · exact (Nat.not_le_of_lt u) (Nat.le_of_dvd r (old _ _ ne).1)

/-- The observed closing-column difference gives the actual gauge transfer;
only this one physical comparison is used, not a global reach hypothesis. -/
theorem closing_gauge_transfer (M : Matched (D := D) (D' := E) H A L)
    {k : ℕ} (kl : k ≤ L)
    (observed : ent H.xM (A + k) (N - (A + L)) = 0) :
    coeff k (M.left.nu H.left) = coeff k (M.right.nu H.right) := by
  rw [H.ent_xM, M.right.closing_col H.right H.span_right kl,
    M.left.closing_col H.left H.span_left kl, M.chi_eq, sub_eq_zero, neg_inj] at observed
  exact (mul_right_cancel₀ (inv_ne_zero (chi_ne_zero M.left.connected)) observed).symm

/-- Complete-cycle version of the first-offset argument at the real opening.
The premise is exactly the family of fitted short-conjugation equations at
`j = ρ - ε + 1 + z.val`; it is not a postulated gauge conclusion. The leading
cycle is primitive at `b`, and the genuine opening margin is on `b`. -/
theorem near_gauge_of_full_cycle [NeZero b]
    (M : Matched (D := D) (D' := E) H A L) (aGrid : b ∣ A)
    (f : ℕ → ZMod b → HField)
    (primitive : ∀ t : ZMod b, (∀ x, f 0 (x + t) = f 0 x) → t = 0)
    (tests : ∀ w, 0 < w → w < b → ∀ z : ZMod b,
      ∑ s ∈ range (w + 1), coeff s (M.left.nu H.left) *
        (f (w-s) (((A + (ρ - ε + 1 + z.val) + w : ℕ) : ZMod b)) -
         f (w-s) (((ρ - ε + 1 + z.val + w - s : ℕ) : ZMod b))) = 0) :
    ∀ w, 0 < w → w < b → coeff w (M.left.nu H.left) = 0 := by
  have a0 : (A : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr aGrid
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro w0 wb
    have equations : ∀ x : ZMod b, coeff w (M.left.nu H.left) * (f 0 (x + w) - f 0 x) = 0 := by
      intro x
      let z : ZMod b := x - ((ρ - ε + 1 : ℕ) : ZMod b)
      have xeq : (((ρ - ε + 1 + z.val : ℕ) : ZMod b)) = x := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
        dsimp [z]
        abel
      have raw := tests w w0 wb z
      have conv : ∑ s ∈ range (w + 1), coeff s (M.left.nu H.left) *
          (f (w-s) (x + (w : ZMod b) + (A : ZMod b)) -
           f (w-s) (x + ((w-s : ℕ) : ZMod b))) = 0 := by
        convert raw using 1
        apply sum_congr rfl
        intro s hs
        have sw : s ≤ w := by have := mem_range.mp hs; omega
        have q : (((ρ - ε + 1 + z.val + w - s : ℕ) : ZMod b)) =
            x + ((w - s : ℕ) : ZMod b) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, xeq, Nat.cast_sub sw]
          ring
        rw [Nat.cast_add, Nat.cast_add, xeq, q]
        congr 2
        abel
      have first := Placements.TwoCapsLeafMean.first_offset_equation f
        (fun s => coeff s (M.left.nu H.left)) (A : ZMod b) x w0
        (fun i i0 iw => ih i iw i0 (by omega)) conv
      simpa [a0] using first
    by_contra nz
    have period : ∀ x, f 0 (x + w) = f 0 x := fun x =>
      sub_eq_zero.mp ((mul_eq_zero.mp (equations x)).resolve_left nz)
    have wz : (w : ZMod b) = 0 := primitive w period
    have div : b ∣ w := (ZMod.natCast_eq_zero_iff _ _).mp wz
    exact (Nat.not_le_of_lt wb) (Nat.le_of_dvd w0 div)

/-- Transfer an actual paid near gauge to the matched item's near gauge using
only the measured closing-column differences at the required depths. -/
theorem matched_near_gauge_of_observed (M : Matched (D := D) (D' := E) H A L)
    (bl : b ≤ L)
    (near : ∀ k, 0 < k → k < b → coeff k (M.left.nu H.left) = 0)
    (observed : ∀ k, 0 < k → k < b → ent H.xM (A + k) (N - (A + L)) = 0) :
    ∀ k, 0 < k → k < b → coeff k (M.right.nu H.right) = 0 := by
  intro k k0 kb
  exact (closing_gauge_transfer M (by omega) (observed k k0 kb)).symm.trans (near k k0 kb)

/-- On the actual turned occurrence, the near gauge is definitionally the
original far gauge; the same observed-comparison transfer applies there. -/
theorem turned_near_gauge_transfer (M : Matched (D := D) (D' := E) H A L)
    (bl : b ≤ L)
    (far : ∀ k, 0 < k → k < b → coeff k (M.left.mu H.left) = 0)
    (observed : ∀ k, 0 < k → k < b →
      ent H.rot.xM (N - (A + L) + k) (N - (N - (A + L) + L)) = 0) :
    ∀ k, 0 < k → k < b → coeff k (M.right.mu H.right) = 0 := by
  have res := matched_near_gauge_of_observed M.turn bl far observed
  exact res

end SkewExistenceAyb.WiderPhysicalOwnerGauge
