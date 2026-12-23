/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndUpper.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndTop

/-!
# No upper entries above the displacement `d`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, nonspanning heads): "No `X` has a nonnegative upper displacement `v > d`.  Otherwise at
the greatest such `v` take `u = x = e_v` in `eq:polar`.  The first-row cutoff kills the last term and
the constant of `D u` is zero.  The left side is twice a sum of squares on that diagonal."

`upper_zero_above`: if `X` has zero first row, `D` has first row vanishing above `d`, and `eq:polar`
holds for all inputs, then `X` has no entry at a displacement above `d`.  Downward induction on the
displacement `v`: at the greatest `v > d` with a nonzero diagonal the top square
(`top_square`) has right side `D(0, v) ∑ X_{l, l+v} = 0`, so a sum of squares vanishes.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix Finset

theorem upper_zero_above {K : Type*} [Field K] [CharZero K] [IsFormallyReal K] {w d : ℕ}
    (D X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hdw : d ≤ w)
    (hrz : ∀ k : Fin (w + 1), d < (k : ℕ) → D 0 k = 0) (hX0 : ∀ j, X 0 j = 0)
    (hpolar : ∀ u x : K⟦X⟧, 2 * Matrix.trace (mulMat w u * X * mulMat w x * X) =
      Matrix.trace ((mulMat w x * mulMat w (act D u) + mulMat w u * mulMat w (act D x)) * X) -
        fapp (D 0) (x * act X u)) :
    ∀ a c : Fin (w + 1), (a : ℕ) + d < (c : ℕ) → X a c = 0 := by
  have step : ∀ v, d < v → v ≤ w →
      (∀ a c : Fin (w + 1), (a : ℕ) + v < (c : ℕ) → X a c = 0) →
      ∀ a c : Fin (w + 1), (a : ℕ) + (v - 1) < (c : ℕ) → X a c = 0 := by
    intro v hdv hvw hQ
    have hid := top_square D X v (by omega) hvw (fun k hk => hrz k (by omega)) hX0 hQ
      (hpolar _ _)
    have hDv : D ⟨0, by omega⟩ ⟨v, by omega⟩ = 0 := hrz ⟨v, by omega⟩ hdv
    rw [hDv, zero_mul] at hid
    have hz : ∀ x ∈ range (w + 1), dDiag X v x = 0 := by
      have := eq_zero_of_sum_mul_self_eq_zero (range (w + 1)) (fun x => dDiag X v x)
        (by simpa [sq] using hid)
      exact this
    intro a c hac
    by_cases h : (a : ℕ) + v < (c : ℕ)
    · exact hQ a c h
    · have hc : (c : ℕ) = a + v := by omega
      have := hz a (Finset.mem_range.mpr a.2)
      unfold dDiag at this
      rw [dif_pos (by omega)] at this
      convert this using 2
      exact Fin.ext hc
  have main : ∀ n, n ≤ w - d →
      ∀ a c : Fin (w + 1), (a : ℕ) + (w - n) < (c : ℕ) → X a c = 0 := by
    intro n
    induction n with
    | zero => intro _ a c h; have := c.2; have := a.2; omega
    | succ n ih =>
      intro hn
      have := step (w - n) (by omega) (by omega) (ih (by omega))
      intro a c h
      exact this a c (by have : w - n - 1 = w - (n + 1) := by omega
                         rw [this]; exact h)
  intro a c h
  exact main (w - d) le_rfl a c (by rw [show w - (w - d) = d by omega]; exact h)

end SkewRestorationClock.Operators
