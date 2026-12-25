/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cutoffs.Blanks
import SkewExistenceAyb.History.MixedArrays

/-!
# The blank arcs from the direct grid

The hypotheses of `eq:actual-extra` on the triple follow from the direct grid of `X` at a unit
`s` dividing `m` and `Q`; on the range the unit is that of the visible support.
-/

namespace SkewExistenceAyb.Cutoffs

open SkewGluing SkewExistenceAyb.Induction SkewExistenceAyb.Boxes SkewExistenceAyb.History

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N} {X Y : ℕ → ℕ → HField}

/-- **The triple from the grid.**  If `X` lies on `s ℤ²` through total `m + v`, `s` divides `m`
and `Q`, `Q` is active, and `j ≠ v` with `j, v < s`, then `ExtraTriple` holds. -/
theorem extraTriple_of_grid (H : ArrayFacts N m n (ent h.xM) X Y) {Q s v j : ℕ} (Qm : Q ≤ m)
    (active : ent h.xM Q (m - Q) ≠ 0) (sm : s ∣ m) (sQ : s ∣ Q) (vs : v < s) (js : j < s)
    (jv : j ≠ v) (mN : m + v ≤ N) (zN : n + j ≤ N) (cN : Q + v - j ≤ N)
    (grid : ∀ u u', u ≤ N → u' ≤ N → u + u' ≤ m + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u') :
    ExtraTriple X m n Q v j where
  cost z hz q lo hi := by
    by_contra ne
    have zN' : z ≤ N := by rcases hz with rfl | rfl | rfl <;> omega
    obtain ⟨d1, d2⟩ := grid z q zN' (by omega) hi ne
    have d : s ∣ z + q - m := Nat.dvd_sub (Nat.dvd_add d1 d2) sm
    have := Nat.le_of_dvd (by omega) d
    omega
  lead := by
    rw [H.X_skew, H.diag Q (m - Q) (by omega)]
    exact neg_ne_zero.2 active
  no_second le := by
    by_contra ne
    have d1 := (grid _ _ cN (by omega) (by omega) ne).1
    apply jv
    have key : ((s : ℕ) : ℤ) ∣ (v : ℤ) - j := by
      rcases Nat.eq_zero_or_pos (Q + v - j) with z | pos
      · have : Q = 0 := by
          rcases Nat.eq_zero_or_pos Q with q0 | q0
          · exact q0
          have := Nat.le_of_dvd q0 sQ
          omega
        subst this
        rw [z] at ne
        exact absurd (H.X_row _) ne
      have a : ((s : ℕ) : ℤ) ∣ ((Q + v - j : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 d1
      rw [Nat.cast_sub (by omega), Nat.cast_add] at a
      have c : ((s : ℕ) : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.2 sQ
      have := Int.dvd_sub a c
      rwa [show (Q : ℤ) + v - j - Q = v - j by ring] at this
    have := Int.eq_zero_of_abs_lt_dvd key (by rw [abs_lt]; omega)
    omega

/-- **The blank arcs on the range**: from the entry, the leading data, the prepared arrays and the
grid at `l`, there is a unit `s` with `l ∣ s ∣ p` such that for `v < s`, `v ≤ N - m` and
`v < j ≤ e < s`, the entry of total `n + v` at the first exponent `Q + v - j` and its transpose
vanish. -/
theorem blank_of_range {Q t D q₀ p l : ℕ} {W : ℤ → HField} (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W) (pQ : p ∣ Q) (mn : m < n) (Qm : Q ≤ m) (mN : m ≤ N)
    (pre : Prepared h m Q p X Y) (grid : Grid N l (N + 1) X) :
    ∃ s, 0 < s ∧ l ∣ s ∧ s ∣ p ∧ ∀ v j e : ℕ, v < s → m + v ≤ N → v < j → j ≤ e → e < s →
      n + e ≤ N → j ≤ Q + v → Q + v - j ≤ N →
      Y (Q + v - j) (n - Q + j) = 0 ∧ Y (n - Q + j) (Q + v - j) = 0 := by
  have H := arrayFacts data pre
  obtain ⟨s, s0, ls, sp, g⟩ := exists_unit H LD grid mN
  refine ⟨s, s0, ls, sp, fun v j e vs vN vj je es Ne jQ cN => ?_⟩
  refine actual_blank H (extraTriple_of_grid H Qm data.activeX (sp.trans LD.p_dvd)
    (sp.trans pQ) vs (by omega) (by omega) vN (by omega) cN ?_) mn Qm vj je Ne cN jQ
  exact fun u u' uN u'N le ne => g u u' uN u'N (by omega) ne

end SkewExistenceAyb.Cutoffs
