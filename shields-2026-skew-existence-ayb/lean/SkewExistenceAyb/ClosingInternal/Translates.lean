/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.Global
import SkewExistenceAyb.ClosingInternal.Translation

/-!
# The internal comparisons of two translates

One domain, two windows `n` periods apart, at `e = 0`.  The nested entries, the support on `d`
above reach `c mod d`, and the opening rows above reach `c mod D` come from
`eq:nested-intervals`; `eq:shorter-response` comes from the rank of the window difference.

`internal_vanish_translates`: the difference vanishes inside every head and slab of the `N`
periods, from `TranslateInputs`.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset

variable {F G : Diagram} {l b c d N n p : ℕ} {h : Coequal F G l}
  {hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0}
  {Q : ℕ → ZMod b → HField}

/-- The inputs for two translates `p` and `p + n b` of one domain.  `Δ` is their difference. -/
structure TranslateInputs (h : Coequal F G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (b c d N n p : ℕ) [NeZero b] (Q : ℕ → ZMod b → HField) : Prop where
  lists : SlabLists b d c 0 Q
  cb : c < b
  growth : SlabStep b d c 0 Q b
  letters : ∀ v < b, ∀ z : ZMod b, ∀ m : ℕ, b + v < m → dh m.toPNat' (Q v z) = 0
  phase : ((p + 1 : ℕ) : ZMod b) = 0
  /-- `eq:nested-intervals`. -/
  nested : NestedUpper h b c d (atPos Q)
  low : 8 * b ≤ p
  room : p + N * b + 10 * b + c + n * b < l
  /-- The two ends agree: near the `N` periods the difference vanishes outside them. -/
  ends : ∀ i j : ℤ, Near b N i → -(b : ℤ) ≤ j - i →
    winDiff h h hreach hreach p (p + n * b) i j ≠ 0 → 0 ≤ i ∧ i < (N * b : ℕ)
  /-- The support on `d` at reaches up to `c mod d`. -/
  short : ∀ i j : ℤ, Near b N i → Inner b c i j → j - i ≤ (c % d : ℕ) →
    winDiff h h hreach hreach p (p + n * b) i j ≠ 0 → (d : ℤ) ∣ i ∧ (d : ℤ) ∣ c - j
  steps : ∀ D D', SlabStep b d c 0 Q D → IsSucc c 0 Q D D' → D < b →
    SlabDomains h h hreach hreach b c (D + (c - c % D)) ((N + 4) * b) p (p + n * b) Q ∧
    SlabDomains h.rot h.rot (reach_rot hreach) (reach_rot hreach) b c (D + (c - c % D))
      ((N + 4) * b) (l - (p + (c + N * b + 1) + 1)) (l - (p + n * b + (c + N * b + 1) + 1))
      (fun u s => -Q u s) ∧
    (∀ u < b, 0 < u → ((c : ℤ) - (0 : ℕ) + u : ZMod b) = 0 →
      (h.board 0 hreach).arm u (l - c) = -Q u ((c : ZMod b) - (0 : ℕ)) ∧
      (h.board 0 hreach).arm u (l - c) = -Q u ((c : ZMod b) - (0 : ℕ))) ∧
    (∀ u < b, 0 < u → ((c : ℤ) - (0 : ℕ) + u : ZMod b) = 0 →
      (h.rot.board 0 (reach_rot hreach)).arm u (l - c) = Q u ((c : ZMod b) - (0 : ℕ)) ∧
      (h.rot.board 0 (reach_rot hreach)).arm u (l - c) = Q u ((c : ZMod b) - (0 : ℕ))) ∧
    OpeningShort (Near b N) b c (winDiff h h hreach hreach p (p + n * b)) D ∧
    OpeningShort (Near b N) b c (turned (c + N * b)
      (winDiff h h hreach hreach p (p + n * b))) D ∧
    BoundarySites b c D ((N + 2) * b) (winDiff h h hreach hreach p (p + n * b)) ∧
    BoundarySites b c D ((N + 2) * b)
      (turned (c + N * b) (winDiff h h hreach hreach p (p + n * b)))

/-- **The internal comparisons of two translates.** -/
theorem internal_vanish_translates [NeZero b]
    (I : TranslateInputs h hreach b c d N n p Q) {i j : ℤ} (nr : Near b N i)
    (hij : Inner b c i j) : winDiff h h hreach hreach p (p + n * b) i j = 0 := by
  obtain ⟨hQ, cb, growth, letters, phase, nested, low, room, ends, short, steps⟩ := I
  have phase' : ((p + n * b + 1 : ℕ) : ZMod b) = 0 := by
    rw [show p + n * b + 1 = p + 1 + n * b by omega, Nat.cast_add, phase, zero_add,
      Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have nb : ((n * b : ℕ) : ℤ) = n * b := by push_cast; rfl
  -- the collar rows are far enough from the ends of the word
  have far : ∀ i j : ℤ, Near b N i → j - i ≤ c → (p : ℤ) + 1 + j + n * b + b < l := by
    intro i j ni reach
    have := ni.2
    omega
  refine internal_vanish_global (N := N) (d := d)
    ⟨hQ, cb, growth, letters, phase, phase', ends, fun i j ni hij ne => ?_,
      fun D D' hD hs ltD _ => ?_⟩ nr hij
  · by_cases s : j - i ≤ (c % d : ℕ)
    · exact short i j ni hij s ne
    have reach : j - i ≤ b := by
      have := Int.emod_nonneg i (show (b : ℤ) ≠ 0 by omega)
      rcases hij.2 with ⟨a, t⟩ | ⟨a, t⟩ <;> omega
    refine base_of_translates (R := 8 * b) h hreach hQ nested phase low ?_ ?_ (by omega) ne
    · have := ni.1
      omega
    · have small : j - i + i % b < b := by
        rcases hij.2 with ⟨-, t⟩ | ⟨-, t⟩ <;> omega
      have := ni.2
      have := Int.emod_nonneg i (show (b : ℤ) ≠ 0 by omega)
      omega
  obtain ⟨S, T, free, free', o, o', bs, bs'⟩ := steps D D' hD hs ltD
  refine ⟨Nat.zero_le _, S, T, free, free', fun i j ni reach near' ne => ?_, o, o', bs, bs'⟩
  refine higher_of_translates (R := 8 * b) h hreach hQ nested phase low hD hs i j ?_
    (far i j ni near') reach near' ne
  have := ni.1
  omega

end SkewExistenceAyb.ClosingInternal
