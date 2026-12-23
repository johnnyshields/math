/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/LastColumn.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Compensation.RunPropagate

/-!
# `lem:last-column` and the free-action consequence

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:last-column`, and the paragraph after it): "Let a run of unreturned pairs
terminate at a native or covered head with the indicated positive rows.  At its first index `i` it
is impossible to have `X_i U_u x = 0` for every `u, x ∈ R_0`." and "If `J_t` is doubly free and not
already native, `lem:free-action` gives `X_t = y ρ`.  Skewness implies `ρ U_u = 0`.  A maximum
starts strictly later, giving a stop for `lem:last-column`.  Hence `J_t` is native."

`lem_last_column` proves the lemma for the abstract run data `RunData` (zero corners, the exact self
identity `eq:real-self`, the outgoing identity `eq:outgoing` on the retained column `e_w`, a stop with
zero deviation), a nonzero first deviation, and the row test `FirstRowReach` (the statement that
the first nonzero output row of `X_i` reaches a column at least its index).  The board-level facts
carried as hypotheses are: `eq:real-self`, `eq:outgoing`, the row test, and the stop.

`free_action_rank_one` and `native_of_free_action` record the consumer: a deviation `X_t` that
vanishes on `R_0` (the content of `lem:free-action` at an unreturned pair) is `X_t = y ρ` up to the
normalization `W(0)`, hence satisfies the hypothesis of `lem_last_column` by `ρ U_u = 0`, and a
single-pair run with a stop forces `X_t = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

/-- **`lem:last-column`** for the abstract run `Xs i, …, Xs (i + m - 1)` with a stop at `i + m`:
a nonzero first deviation satisfying the row test cannot have `X_i U_u x = 0` for all
`u, x ∈ R_0`. -/
theorem lem_last_column [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (Xs : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i m : ℕ)
    (hm : 1 ≤ m) (R : RunData S Xs i m) (hne : Xs i ≠ 0) (hreach : FirstRowReach (Xs i)) :
    ¬ ∀ u x : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → rhoRow w W ⬝ᵥ coeffVec w x = 0 →
      Xs i *ᵥ (S.U u *ᵥ coeffVec w x) = 0 := by
  intro H
  have hXU := run_completion hW S (Xs i) H
  have hker := fun x₀ v => run_kernel_eq S (Xs i) (R.self_id i le_rfl (by omega)) hXU x₀ v
  by_cases hlast : Xs i *ᵥ lastVec w = 0
  · exact no_run_of_last_col_zero hW S (Xs i) hker hne hreach hlast
  · exact run_propagate hW S Xs i m hm R (hker (lastVec w)) hlast

/-- The statement of `lem:last-column` as a proposition on run data. -/
def LemLastColumn {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M)
    (Xs : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i m : ℕ) : Prop :=
  RunData S Xs i m → Xs i ≠ 0 → FirstRowReach (Xs i) →
    ¬ ∀ u x : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → rhoRow w W ⬝ᵥ coeffVec w x = 0 →
      Xs i *ᵥ (S.U u *ᵥ coeffVec w x) = 0

theorem lemLastColumn [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (Xs : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i m : ℕ)
    (hm : 1 ≤ m) : LemLastColumn S Xs i m :=
  fun R hne hreach => lem_last_column hW S Xs i m hm R hne hreach

/-- **`X_t = y ρ`.**  A deviation vanishing on `R_0` is, on every vector `x`, the multiple
`ρ(x) / W(0)` of its last column `X e_w`. -/
theorem free_action_rank_one {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hfree : ∀ v : Fin (w + 1) → K, rhoRow w W ⬝ᵥ v = 0 → Q *ᵥ v = 0) (x : Fin (w + 1) → K) :
    Q *ᵥ x = ((rhoRow w W ⬝ᵥ x) / constantCoeff W) • (Q *ᵥ lastVec w) := by
  have hρ : rhoRow w W ⬝ᵥ lastVec w = constantCoeff W := by
    simp [lastVec, rhoRow, dotProduct_single]
  have h0 := hfree (x - ((rhoRow w W ⬝ᵥ x) / constantCoeff W) • lastVec w) (by
    rw [dotProduct_sub, dotProduct_smul, hρ, smul_eq_mul, div_mul_cancel₀ _ hW, sub_self])
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at h0
  exact h0

/-- **`J_t` doubly free is native** (the algebra after `lem:free-action`).  If the deviation `X_t`
vanishes on `R_0`, forms a single-pair run with a stop, and satisfies the row test, then
`X_t = 0`. -/
theorem native_of_free_action [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (Xs : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (t : ℕ)
    (R : RunData S Xs t 1) (hreach : FirstRowReach (Xs t))
    (hfree : ∀ v : Fin (w + 1) → K, rhoRow w W ⬝ᵥ v = 0 → Xs t *ᵥ v = 0) : Xs t = 0 := by
  by_contra hne
  refine lem_last_column hW S Xs t 1 le_rfl R hne hreach ?_
  intro u x _ _
  exact hfree _ (rho_U_zero hW S u (coeffVec w x))

end SkewRestorationClock.Compensation
