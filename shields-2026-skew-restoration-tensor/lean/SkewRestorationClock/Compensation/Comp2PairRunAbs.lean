/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairRunAbs.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairWAgree
import SkewRestorationClock.Compensation.Comp2PairRun
import SkewRestorationClock.Compensation.Comp2EnteringEdge
import SkewRestorationClock.Operators.HeadsSelfConst

/-!
# A run of unreturned doubly free pairs has zero deviation, on an abstract head split

Formalizes `shields-2026-skew-restoration-clock.tex`, «The entering edge» and «Transport of the last
column» (`lem:last-column` and the paragraph after it).

`X_zero_along_run`: let `S` be a head split, `i ≤ l < i + mr` a run of pairs with both corners zero,
preceded by the head `i - 1` and followed by the head `i + mr`, both with zero deviation (a native or
covered head).  Assume

* the exact self identity modulo `K E_0` for every driver, at the heads of the run
  (`selfExpr S l x ∈ K E_0`; the exact identity follows from the zero corner, `real_self_exact`);
* the paired edge value of the references (`EdgePairMod`) at the edges `l → l + 1`, `i - 1 ≤ l < i + mr`,
  with the driver head `d`, for every `u ∈ R_0`;
* the vanishing of `X_d` on `R_0`;
* the row test `FirstRowReach` for the deviations of the run.

Then `X_l = 0` for all `l` of the run.  The proof is by induction along the run: the entrance at `l`
(`enteringEdgeEntrance_of_pair`, from `X_{l-1} = 0`) contradicts `lem_last_column` for the run
`l, …, i + mr - 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

theorem runData_of_selfMod {w : ℕ} {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) {M : ℕ}
    (S : HeadSplit w W M) (i mr d : ℕ)
    (hlam : ∀ l, i ≤ l → l < i + mr → S.lamP l = 0 ∧ S.lamM l = 0)
    (hself : ∀ l, i ≤ l → l < i + mr → ∀ x : LambdaField⟦X⟧, ∃ c : LambdaField,
      selfExpr S l x = c • E0 w W)
    (hPair : ∀ l, i ≤ l → l < i + mr → ∀ u : LambdaField⟦X⟧,
      rhoRow w W ⬝ᵥ coeffVec w u = 0 → EdgePairMod S u l d (l + 1))
    (hXd : ∀ v : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ v = 0 → S.X d *ᵥ v = 0)
    (hstop : S.X (i + mr) = 0) : RunData S S.X i mr where
  corner_zero l _ _ := S.corner_X l
  self_id l hl1 hl2 u :=
    real_self_exact hW S (S.X l) (S.corner_X l) (fun v => hself l hl1 hl2 v) u
  outgoing l hl1 hl2 u hu :=
    outgoing_modConst S u hu l d (l + 1) (hPair l hl1 hl2 u hu) hXd (by
      rw [HeadSplit.delta, (hlam l hl1 hl2).1, (hlam l hl1 hl2).2, sub_zero])
  stop := hstop

theorem X_zero_along_run [CharZero LambdaField] {w : ℕ} {W : LambdaField⟦X⟧}
    (hW : constantCoeff W ≠ 0) {M : ℕ} (S : HeadSplit w W M) (i mr d : ℕ) (hi : 1 ≤ i)
    (hlam : ∀ l, i ≤ l → l < i + mr → S.lamP l = 0 ∧ S.lamM l = 0)
    (hself : ∀ l, i ≤ l → l < i + mr → ∀ x : LambdaField⟦X⟧, ∃ c : LambdaField,
      selfExpr S l x = c • E0 w W)
    (hPair : ∀ l, i - 1 ≤ l → l < i + mr → ∀ u : LambdaField⟦X⟧,
      rhoRow w W ⬝ᵥ coeffVec w u = 0 → EdgePairMod S u l d (l + 1))
    (hXd : ∀ v : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ v = 0 → S.X d *ᵥ v = 0)
    (hreach : ∀ l, i ≤ l → l < i + mr → FirstRowReach (S.X l))
    (hpred : S.X (i - 1) = 0) (hstop : S.X (i + mr) = 0) :
    ∀ l, i ≤ l → l < i + mr → S.X l = 0 := by
  have key : ∀ n, ∀ l, l = i + n → l < i + mr → S.X l = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hl hlt
      have hprev : S.X (l - 1) = 0 := by
        by_cases hn : n = 0
        · subst hn; simpa [hl] using hpred
        · exact ih (n - 1) (by omega) (l - 1) (by omega) (by omega)
      by_contra hne
      have hent : EnteringEdgeEntrance S l := by
        have := enteringEdgeEntrance_of_pair S (l - 1) d (l - 1 + 1) hprev hXd
          (fun u hu => hPair (l - 1) (by omega) (by omega) u hu)
        rwa [show l - 1 + 1 = l by omega] at this
      have R : RunData S S.X l (i + mr - l) := by
        have h := runData_of_selfMod hW S l (i + mr - l) d
          (fun l' h1 h2 => hlam l' (by omega) (by omega))
          (fun l' h1 h2 => hself l' (by omega) (by omega))
          (fun l' h1 h2 => hPair l' (by omega) (by omega))
          hXd (by rw [show l + (i + mr - l) = i + mr by omega]; exact hstop)
        exact h
      exact lem_last_column hW S S.X l (i + mr - l) (by omega) R hne (hreach l (by omega) hlt)
        hent
  intro l h1 h2
  exact key (l - i) l (by omega) h2

end SkewRestorationClock.Compensation
