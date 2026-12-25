/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.Words
import SkewExistenceAyb.TermWindows.PureSteps

/-!
# `eq:projected-band` from two words and the pure comparisons

`projected_band_pure_words`: for the changed differences of two coequal words,
`eq:projected-band` from the facts of the pulse, the lag and the leading diagonal, and the pure
comparisons (`PureInputs`) or `GriddedAt` at every cost above the span.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewGluing SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.FirstGrid

variable {F G : Diagram} {n e : ℕ} {φ : PowerSeries HField}

/-- The rows of `Y' = substXY φ (ent h.turn.xM)` below the lag vanish on every column. -/
theorem below_words (h : Coequal F G (n + e)) {t : ℕ}
    (lag_low : ∀ i < t, uA h.turn.left i = uA h.turn.right i) (t0 : 0 < t) (tn : t ≤ n)
    (x : ℕ) (xt : x < t) (q : ℕ) : substXY φ (ent h.turn.xM) x q = 0 := by
  unfold substXY
  refine sum_eq_zero fun p hp => sum_eq_zero fun r _ => ?_
  have := mem_range.1 hp
  rcases Nat.lt_or_ge (n + e) r with c | c
  · rw [show ent h.turn.xM p r = 0 from dite_eq_right (by omega), mul_zero]
  · rw [Coefficient.rows_below_lag h.turn t0 lag_low (p := p) (by omega) (by omega) r c,
      mul_zero]

/-- **`eq:projected-band` for two words.**  On the long side every cost above the span is met by
`PureInputs`; otherwise the costs above `R` are assumed as `GriddedAt`. -/
theorem projected_band_pure_words (h : Coequal F G (n + e)) {H δ d t : ℕ}
    {f : ZMod d → HField}
    (lag_low : ∀ i < t, uA h.turn.left i = uA h.turn.right i)
    (lag_ne : uA h.turn.left t ≠ uA h.turn.right t)
    (constant : PowerSeries.constantCoeff φ = 0) (linear : PowerSeries.coeff 1 φ = 1)
    (δH : δ ≤ H) (dn : d ∣ n) (dt : d ∣ t) (t0 : 0 < t) (tn : t ≤ n)
    (width : 2 * e + δ + 3 ≤ d)
    (lowX : ∀ i j, i + j < n - H → substXY φ (ent h.xM) i j = 0)
    (lowY : ∀ i j, i + j < n → substXY φ (ent h.turn.xM) i j = 0)
    (leading : ∀ i j, i + j = n → substXY φ (ent h.turn.xM) i j ≠ 0 → d ∣ i)
    (grades : ∀ g i j, 0 < g → g ≤ e → i + j = n + g → substXY φ (ent h.turn.xM) i j = 0)
    (pivot : substXY φ (ent h.turn.xM) t (n - t) ≠ 0)
    (blank : ∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ δ + e → f x = 0)
    (least : ∀ i : ℤ, (∀ x, f x = f (x - i)) → (d : ℤ) ∣ i)
    (actual : ∀ j : ℤ, 0 ≤ j → j ≤ n → ¬(d : ℤ) ∣ j →
      tabX (substXY φ (ent h.xM)) n δ 0 j = f j)
    (old : ∀ a b, substXY φ (ent h.xM) a b ≠ 0 → a + b < n - δ → d ∣ a ∧ d ∣ b)
    (pulse : δ ≠ 0 → ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k →
      tabX (substXY φ (ent h.xM)) n δ 0 k = 0)
    (pure : ∀ s, e < s → s ≤ t + e → ¬d ∣ s →
      (∀ u < s, BandAt (substXY φ (ent h.turn.xM)) n d t u) →
      (∃ p i₀, PureInputs (substXY φ (ent h.xM)) (substXY φ (ent h.turn.xM)) n e H δ d t s p
          i₀) ∨ GriddedAt (substXY φ (ent h.turn.xM)) n d t s) :
    (∀ s ≤ t, ∀ I J : ℕ, I + J = n + s → substXY φ (ent h.turn.xM) I J ≠ 0 → d ∣ I ∧ d ∣ J) ∧
      (∀ j, 0 < j → j ≤ e → ∀ I J : ℕ, I + J = n + t + j →
        substXY φ (ent h.turn.xM) I J ≠ 0 → I = t ∨ J = t) := by
  refine projected_band_words h lag_low lag_ne constant linear δH dn dt t0 tn width lowX lowY
    leading grades pivot blank least actual old ?_
  have B := band_words h constant lowX lowY δH dn dt (by omega : 0 < n) width blank least actual
    old
  refine griddedVanishing_of_pure B
    (postRows_words h lag_low lag_ne constant linear dt t0 tn (by omega) lowY leading grades
      pivot) pulse (below_words h lag_low t0 tn) (fun s se off i => ?_) pure
  have s0 : 0 < s := Nat.pos_of_ne_zero fun c => off (c ▸ dvd_zero d)
  unfold tabC zent
  split_ifs with c
  · exact grades s _ _ s0 se (by omega)
  · rfl

end SkewExistenceAyb.TermWindows
