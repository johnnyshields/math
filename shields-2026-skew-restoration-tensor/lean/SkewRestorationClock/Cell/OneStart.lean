/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/OneStart.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cell.Statements

/-!
# The case of one start in `prop:admission`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, after `lem:cell-blocks`): "If precisely one first head starts a cell, its positive
rows are initial by `eq:cell-blocks`.  The paired sum has the initial positive rows by the source,
so the free member has them too.  Equation `eq:free-first` and the opposite compression then give
`lem:admit-test`."

`one_start_core`: let `B σ` be the first internal heads.  If the read `σ` starts a cell
(`CellBlocksEq` for `B σ`), the read `-σ` is free (`B (-σ)|_{R_0} = T_{-σ}|_{R_0}`,
`eq:free-first`), and the paired sum `B_+ + B_-` has the initial positive rows
(`B_+ + B_- - A_+ - A_-` is a constant on all of `R`, the source value), then
`π Δ_σ|_{R_0} = 0` and `π Δ_{-σ}|_{R_0} = 0`.
`one_start_plus` is the form with `π Δ_+|_{R_0} = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧}

theorem EndHeads.paired_symm (E : EndHeads K w W) (σ : ℤˣ) {x : Fin (w + 1) → K}
    (hx : rhoRow w W ⬝ᵥ x = 0) : InKe w ((E.Δ σ + E.Δ (-σ)) *ᵥ x) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact E.paired x hx
  · have := E.paired x hx
    rw [neg_neg]
    unfold EndHeads.Δ at this ⊢
    have h' : E.A (-1) - E.T (-1) + (E.A 1 - E.T 1) = E.A 1 - E.T 1 + (E.A (-1) - E.T (-1)) :=
      add_comm _ _
    rw [h']
    exact this

/-- **The case of one start**: the read `σ` starts a cell, the read `-σ` has a free first head,
and the paired sum of the first heads has the initial positive rows. -/
theorem one_start_core (E : EndHeads K w W) (B B2 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    {ℓ : Fin (w + 1) → K} {b : ℤˣ → Fin (w + 1) → K} (σ : ℤˣ)
    (hcell : CellBlocksEq E B B2 ℓ b)
    (hfree : ∀ x, rhoRow w W ⬝ᵥ x = 0 → B (-σ) *ᵥ x = E.T (-σ) *ᵥ x)
    (hsum : ∀ x, InKe w ((B σ + B (-σ) - E.A σ - E.A (-σ)) *ᵥ x))
    {x : Fin (w + 1) → K} (hx : rhoRow w W ⬝ᵥ x = 0) :
    InKe w (E.Δ (-σ) *ᵥ x) ∧ InKe w (E.Δ σ *ᵥ x) := by
  have h1 : InKe w ((B (-σ) - E.A (-σ)) *ᵥ x) := by
    have h2 := (hcell.first_inKe σ x).neg.add (hsum x)
    convert h2 using 1
    rw [← Matrix.neg_mulVec, ← Matrix.add_mulVec]
    congr 1
    abel
  have h3 : InKe w (E.Δ (-σ) *ᵥ x) := by
    have : E.Δ (-σ) *ᵥ x = -((B (-σ) - E.A (-σ)) *ᵥ x) := by
      unfold EndHeads.Δ
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, hfree x hx]
      abel
    rw [this]; exact h1.neg
  refine ⟨h3, ?_⟩
  have h4 := E.paired_symm σ hx
  have : E.Δ σ *ᵥ x = (E.Δ σ + E.Δ (-σ)) *ᵥ x - E.Δ (-σ) *ᵥ x := by
    rw [Matrix.add_mulVec]; abel
  rw [this]
  have := h3.neg
  rw [sub_eq_add_neg]
  exact h4.add this

/-- **One start**, in the form `π Δ_+|_{R_0} = 0`. -/
theorem one_start_plus (E : EndHeads K w W) (B B2 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    {ℓ : Fin (w + 1) → K} {b : ℤˣ → Fin (w + 1) → K} (σ : ℤˣ)
    (hcell : CellBlocksEq E B B2 ℓ b)
    (hfree : ∀ x, rhoRow w W ⬝ᵥ x = 0 → B (-σ) *ᵥ x = E.T (-σ) *ᵥ x)
    (hsum : ∀ x, InKe w ((B σ + B (-σ) - E.A σ - E.A (-σ)) *ᵥ x))
    {x : Fin (w + 1) → K} (hx : rhoRow w W ⬝ᵥ x = 0) : InKe w (E.Δ 1 *ᵥ x) := by
  obtain ⟨h1, h2⟩ := one_start_core E B B2 σ hcell hfree hsum hx
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact h2
  · rwa [neg_neg] at h1

end SkewRestorationClock.Cell
