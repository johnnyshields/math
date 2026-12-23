/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.FreeAction
import SkewRestorationClock.Strip.BoardRows

/-!
# The head action of the opposite child from the strip rows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:free-action`): "In fact an incident child has strip derivative by
`eq:strip`", and `lem:strip`: "Every nongrid row of `P` below `m p` agrees with the corresponding strip
row and sees no input beyond its band."

For a board `L₁` whose input agrees below `N` with that of a strip board `L₂` up to a series in `z^p`
(`hstrip`), the nongrid rows `i < N`, `p ∤ i`, of the two projections agree in every column `k ≥ 1`
(`Strip.ext_proj_row_agree`).  At a window `a0 = a p` of length `w + 1 ≤ p` with `a0 + w < N` the rows
`1, …, w` of the head are nongrid, so the head blocks of the two boards agree off the first row
(`head_rows_agree`).  The first row of the head, at the grid degree `a p`, is not covered: it is the
named input `hrow0` of `agreesOnR0_of_off_first_row`, which then gives the agreement on `R_0` with
the neutral head `B` of the strip board.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Strip PowerSeries Matrix

/-- **The head blocks of a board and of its strip agree off the first row.** -/
theorem head_rows_agree {m₁ m₂ : ℕ} {C₁ I₁ C₂ I₂ : Finset (Fin _)}
    {L₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) LambdaField}
    {L₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) LambdaField}
    (h₀₁ : (0 : Fin (m₁ + 1)) ∉ C₁) (h₀₂ : (0 : Fin (m₂ + 1)) ∉ C₂)
    (hL₁ : IsPaddedInverse (mulMat m₁ jtSeries) L₁ C₁ I₁)
    (hL₂ : IsPaddedInverse (mulMat m₂ jtSeries) L₂ C₂ I₂)
    (hlast₁ : Fin.last m₁ ∉ I₁) (hlast₂ : Fin.last m₂ ∉ I₂) (hm : m₁ ≤ m₂)
    {p N : ℕ} (hp : 0 < p) {l : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < N → coeff n (unitU m₁ L₁ jtSeries) =
      coeff n (unitU m₂ L₂ jtSeries * gridExpand p l))
    {a w : ℕ} (hw : w < p) (ha : 1 ≤ a) (hN : a * p + w < N) (hwin : a * p + w ≤ m₁)
    (i j : Fin (w + 1)) (hi : i ≠ 0) :
    Operators.blk (projOp m₁ L₁ jtSeries) (a * p) (a * p) (w + 1) i j =
      Operators.blk (projOp m₂ L₂ jtSeries) (a * p) (a * p) (w + 1) i j := by
  simp only [Operators.blk, Matrix.of_apply]
  have hi0 : 1 ≤ (i : ℕ) := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · exact absurd (Fin.ext (by simpa using h)) hi
    · exact h
  have hiw : (i : ℕ) ≤ w := Nat.lt_succ_iff.mp i.2
  have hjw : (j : ℕ) ≤ w := Nat.lt_succ_iff.mp j.2
  have hap : 1 ≤ a * p := Nat.mul_pos ha hp
  refine ext_proj_row_agree h₀₁ h₀₂ hL₁ hL₂ hlast₁ hlast₂ hm hp hl0 hstrip
    (i := a * p + (i : ℕ)) (k := a * p + (j : ℕ)) (by omega) (by omega) ?_ (by omega) (by omega)
  intro hdvd
  have : p ∣ (i : ℕ) := (Nat.dvd_add_right (Dvd.intro_left a rfl)).mp hdvd
  have := Nat.le_of_dvd hi0 this
  omega

/-- **Agreement on `R_0` from agreement off the first row.**  If the head block `Y` agrees with the
neutral head `B` off the first row and the first coordinates of `Y x` and `B x` agree for `x` in
`R_0`, then `Y` agrees with `B` on `R_0`. -/
theorem agreesOnR0_of_off_first_row {w : ℕ} {K : Type*} [Field K] (W : K⟦X⟧)
    (B Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hrows : ∀ i j : Fin (w + 1), i ≠ 0 → Y i j = B i j)
    (hrow0 : ∀ x : Fin (w + 1) → K, rhoRow w W ⬝ᵥ x = 0 → (Y *ᵥ x) 0 = (B *ᵥ x) 0) :
    AgreesOnR0 W B Y := by
  intro x hx
  funext i
  by_cases hi : i = 0
  · subst hi; exact hrow0 x hx
  · simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [hrows i j hi]

end SkewRestorationClock.Compensation
