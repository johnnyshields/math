/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyFreeFirst.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cell.CopyLogG
import SkewRestorationClock.Grid.BorderIdentify
import SkewRestorationClock.Grid.NormalBorder
import SkewRestorationClock.Cell.Statements

/-!
# `eq:free-first`: the congruence and the bookkeeping

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`, `eq:free-first`).

1. `product_small`: the congruence of the proof.  The product `U_H U_{Y^*}` of the near parent
   input and the turned incident cell input agrees below `n` with `G` of the mate's border board
   (`Grid.border_G_identify`), and the `G` of the matched source and mate border boards agree
   modulo `f` in the degrees `d < m` with `s < m - d` (`Grid.border_G_congruence`).  Hence, for a
   border of top `m = a + S` with `S < a` and `s = S`, `U_H U_{Y^*} - G(L₁)` is small at `f`
   through degree `S`.
2. The logarithmic derivative is `Windows.log_G_small` (`CopyLogG`).
3. `freeFirstEq_of_sum` (exact on `R_0`) and `freeFirstModKe_of_sum` (modulo `K e`): from the
   identity `B_1^σ u + T_{-σ} u = (T_+ + T_-) u` (exact, respectively modulo `K e`) follow
   `B_1^σ u = T_σ u` (exact, respectively modulo `K e`).

Sorry-free.
-/

namespace SkewRestorationClock

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon PowerSeries

/-- **The congruence of `eq:free-first`.**  If `A = U_H U_{Y^*}` agrees with `G(L₂)` below `n`
and the border boards `L₁`, `L₂` of span `m` have `G` congruent modulo `f` in the degrees `d < m`
with `s < m - d`, then `A - G(L₁)` is small at `f` through degree `S`, provided `S < n`,
`S + s < m`. -/
theorem product_small {f : Lambda} (hf : Prime f) {m n s S : ℕ}
    {A : LambdaField⟦X⟧} {L₁ L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hag : Grid.AgreeBelow n A (gOf m jtSeries L₂)) (hSn : S < n) (hSm : S + s < m)
    (hG : ∀ d, d < m → s < m - d →
      FSmall f (coeff d (gOf m jtSeries L₁) - coeff d (gOf m jtSeries L₂))) :
    SmallTo f S (A - gOf m jtSeries L₁) := by
  intro k hk
  have h1 := hG k (by omega) (by omega)
  have h2 : coeff k A = coeff k (gOf m jtSeries L₂) := hag k (by omega)
  rw [map_sub, h2]
  have := FSmall.neg hf h1
  convert this using 1
  ring

end SkewRestorationClock

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧}

/-- **`eq:free-first`, exact form.**  The identity `B_1^σ u + T_{-σ} u = (T_+ + T_-) u` on `R_0`
(the first head plus the opposite terminal action is the common paired sum of the terminal actions)
gives `B_1^σ|_{R_0} = T_σ|_{R_0}`. -/
theorem freeFirstEq_of_sum (E : EndHeads K w W)
    (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (h : ∀ σ x, rhoRow w W ⬝ᵥ x = 0 → B1 σ *ᵥ x + E.T (-σ) *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x) :
    FreeFirstEq E B1 := by
  intro σ x hx
  have := h σ x hx
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [Matrix.add_mulVec] at this
    exact add_right_cancel (b := E.T (-1) *ᵥ x) this
  · rw [Matrix.add_mulVec] at this
    simp only [neg_neg] at this
    exact add_right_cancel (b := E.T 1 *ᵥ x) (this.trans (add_comm _ _))

/-- **`eq:free-first`, modulo constants.**  If the identity holds modulo `K e`, so does the
conclusion. -/
theorem freeFirstModKe_of_sum (E : EndHeads K w W)
    (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (h : ∀ σ x, rhoRow w W ⬝ᵥ x = 0 →
      InKe w (B1 σ *ᵥ x + E.T (-σ) *ᵥ x - (E.T 1 + E.T (-1)) *ᵥ x)) :
    ∀ σ x, rhoRow w W ⬝ᵥ x = 0 → InKe w ((B1 σ - E.T σ) *ᵥ x) := by
  intro σ x hx
  have e : (B1 σ - E.T σ) *ᵥ x =
      B1 σ *ᵥ x + E.T (-σ) *ᵥ x - (E.T 1 + E.T (-1)) *ᵥ x := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, neg_neg] <;> abel
  rw [e]
  exact h σ x hx

end SkewRestorationClock.Cell
