/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairRunFirst.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairRunReach
import SkewRestorationClock.Compensation.RunKernel

/-!
# A run that starts at the first internal head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The entering edge» (the paragraph after
`lem:last-column`): "If \(J_t\) is doubly free and not already native, `lem:free-action` gives
\(X_t=y\rho\).  Skewness implies \(\rho U_u=0\)."

* `entrance_first`: if `X_1` vanishes on `R_0` (`lem:free-action`), the entrance at the head `1` holds:
  `X_1 U_u x = 0` for `u, x ∈ R_0`, since `ρ U_u = 0` (`rho_U_zero`) puts `U_u x` in `R_0`.  No predecessor
  and no edge into the head `1` is used.
* `X_zero_along_run_first`: the run starting at `i = 1` has `X_l = 0` on the run, with the driver head `d = 1`,
  given the stop `X_{1 + mr} = 0`, the self identity, `EdgePairMod` at the edges `l → l + 1` of the run, the
  vanishing of `X_1` on `R_0` and the row test.  The head `0` and the head `M` of a head split have `X_0 = X_M = 0`,
  so a run that ends at the last internal head has its stop in the head split.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

theorem entrance_first {w : ℕ} {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) {M : ℕ}
    (S : HeadSplit w W M) (k : ℕ)
    (hXk : ∀ v : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ v = 0 → S.X k *ᵥ v = 0) :
    EnteringEdgeEntrance S k := by
  intro u x _ _
  exact hXk _ (rho_U_zero hW S u (coeffVec w x))

theorem X_zero_along_run_first [CharZero LambdaField] {w : ℕ} {W : LambdaField⟦X⟧}
    (hW : constantCoeff W ≠ 0) {M : ℕ} (S : HeadSplit w W M) (mr : ℕ)
    (hlam : ∀ l, 1 ≤ l → l < 1 + mr → S.lamP l = 0 ∧ S.lamM l = 0)
    (hself : ∀ l, 1 ≤ l → l < 1 + mr → ∀ x : LambdaField⟦X⟧, ∃ c : LambdaField,
      selfExpr S l x = c • E0 w W)
    (hPair : ∀ l, 1 ≤ l → l < 1 + mr → ∀ u : LambdaField⟦X⟧,
      rhoRow w W ⬝ᵥ coeffVec w u = 0 → EdgePairMod S u l 1 (l + 1))
    (hX1 : ∀ v : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ v = 0 → S.X 1 *ᵥ v = 0)
    (hreach : ∀ l, 1 ≤ l → l < 1 + mr → FirstRowReach (S.X l))
    (hstop : S.X (1 + mr) = 0) :
    ∀ l, 1 ≤ l → l < 1 + mr → S.X l = 0 := by
  have key : ∀ n, ∀ l, l = 1 + n → l < 1 + mr → S.X l = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hl hlt
      by_contra hne
      have hent : EnteringEdgeEntrance S l := by
        by_cases hn : n = 0
        · subst hn
          have : l = 1 := by omega
          subst this
          exact entrance_first hW S 1 hX1
        · have hprev : S.X (l - 1) = 0 := ih (n - 1) (by omega) (l - 1) (by omega) (by omega)
          have := enteringEdgeEntrance_of_pair S (l - 1) 1 (l - 1 + 1) hprev hX1
            (fun u hu => hPair (l - 1) (by omega) (by omega) u hu)
          rwa [show l - 1 + 1 = l by omega] at this
      have R : RunData S S.X l (1 + mr - l) := by
        have h := runData_of_selfMod hW S l (1 + mr - l) 1
          (fun l' h1 h2 => hlam l' (by omega) (by omega))
          (fun l' h1 h2 => hself l' (by omega) (by omega))
          (fun l' h1 h2 => hPair l' (by omega) (by omega))
          hX1 (by rw [show l + (1 + mr - l) = 1 + mr by omega]; exact hstop)
        exact h
      exact lem_last_column hW S S.X l (1 + mr - l) (by omega) R hne (hreach l (by omega) hlt) hent
  intro l h1 h2
  exact key (l - 1) l (by omega) h2

end SkewRestorationClock.Compensation
