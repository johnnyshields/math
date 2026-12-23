/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairRunStartAbs.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairChartStop

/-!
# A run that starts at a head whose deviation vanishes on `R_0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The entering edge» (the paragraph after
`lem:last-column`): "If \(J_t\) is doubly free and not already native, `lem:free-action` gives \(X_t=y\rho\).
Skewness implies \(\rho U_u=0\).  A maximum starts strictly later, giving a stop."

`X_zero_along_run_start`: the run `i ≤ l < i + mr` with both corners zero, the driver head `1` (`X_1`
vanishing on `R_0`), `X_i` vanishing on `R_0` (`lem:free-action` at `a = i`, `i ∈ {1, t}`), the stop
`X_{i+mr} = 0`, the self identity, `EdgePairMod` at the edges `l → l + 1`, `i ≤ l < i + mr`, and the row test:
`X_l = 0` on the run.  There is no predecessor of the run: the entrance at `i` is `entrance_first`, the
entrance at `l > i` comes from `X_{l-1} = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

theorem X_zero_along_run_start [CharZero LambdaField] {w : ℕ} {W : LambdaField⟦X⟧}
    (hW : constantCoeff W ≠ 0) {M : ℕ} (S : HeadSplit w W M) (i mr : ℕ)
    (hlam : ∀ l, i ≤ l → l < i + mr → S.lamP l = 0 ∧ S.lamM l = 0)
    (hself : ∀ l, i ≤ l → l < i + mr → ∀ x : LambdaField⟦X⟧, ∃ c : LambdaField,
      selfExpr S l x = c • E0 w W)
    (hPair : ∀ l, i ≤ l → l < i + mr → ∀ u : LambdaField⟦X⟧,
      rhoRow w W ⬝ᵥ coeffVec w u = 0 → EdgePairMod S u l 1 (l + 1))
    (hX1 : ∀ v : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ v = 0 → S.X 1 *ᵥ v = 0)
    (hXi : ∀ v : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ v = 0 → S.X i *ᵥ v = 0)
    (hreach : ∀ l, i ≤ l → l < i + mr → FirstRowReach (S.X l))
    (hstop : S.X (i + mr) = 0) :
    ∀ l, i ≤ l → l < i + mr → S.X l = 0 := by
  have key : ∀ n, ∀ l, l = i + n → l < i + mr → S.X l = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hl hlt
      by_contra hne
      have hent : EnteringEdgeEntrance S l := by
        by_cases hn : n = 0
        · subst hn
          have : l = i := by omega
          subst this
          exact entrance_first hW S _ hXi
        · have hprev : S.X (l - 1) = 0 := ih (n - 1) (by omega) (l - 1) (by omega) (by omega)
          have := enteringEdgeEntrance_of_pair S (l - 1) 1 (l - 1 + 1) hprev hX1
            (fun u hu => hPair (l - 1) (by omega) (by omega) u hu)
          rwa [show l - 1 + 1 = l by omega] at this
      have R : RunData S S.X l (i + mr - l) := by
        have h := runData_of_selfMod hW S l (i + mr - l) 1
          (fun l' h1 h2 => hlam l' (by omega) (by omega))
          (fun l' h1 h2 => hself l' (by omega) (by omega))
          (fun l' h1 h2 => hPair l' (by omega) (by omega))
          hX1 (by rw [show l + (i + mr - l) = i + mr by omega]; exact hstop)
        exact h
      exact lem_last_column hW S S.X l (i + mr - l) (by omega) R hne (hreach l (by omega) hlt) hent
  intro l h1 h2
  exact key (l - i) l (by omega) h2

end SkewRestorationClock.Compensation
