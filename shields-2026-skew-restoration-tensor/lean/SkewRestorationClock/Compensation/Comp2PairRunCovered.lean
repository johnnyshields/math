/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairRunCovered.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairRunStart
import SkewRestorationClock.Compensation.Comp2Stop

/-!
# A run that starts at a head acting on `R_0` natively and ends at a covered stop

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`eq:outgoing`: "where the target deviation is set to zero on the tested rows if the pair is native or a covered
stop") and «The entering edge»: "A maximum starts strictly later, giving a stop."

`runData_covered_selfMod`: `runData_covered` with the self identity given modulo `E_0` (as in `runData_of_selfMod`)
in place of `SelfLowInputs`.  The covered stop is not a head of the split: the run data are those of the sequence
`Function.update S.X (i + mr) 0`, and the last outgoing identity is the single input `hlast`:
`V_u X_{i+mr-1} e_w` is a constant for `u ∈ R_0` (`CoveredStopLast`).

`X_zero_along_run_start_covered`: the run theorem for a run that starts at a head `i` with `X_i` vanishing on
`R_0` and ends at a covered stop.  The edge identities `EdgePairMod` are needed at the edges `l → l + 1` with
`l + 1 < i + mr` only; the edge into the covered stop is replaced by `hlast`.

`hlast` is not derived on boards: the identity into a covered head needs the positive rows of the covered head
(`lem:private-return`, `CoveredTurnedDev`), and its block at the window of the start has only the cut before it, so
it is not a head of `boardHeadSplit_sub`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

/-- The last outgoing identity into a covered stop. -/
def CoveredStopLast {w : ℕ} {W : LambdaField⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (l : ℕ) : Prop :=
  ∀ u : LambdaField⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 →
    ModConst w ((S.V u * S.X l) *ᵥ lastVec w)

theorem runData_covered_selfMod {w : ℕ} {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) {M : ℕ}
    (S : HeadSplit w W M) (i mr : ℕ) (hm : 1 ≤ mr)
    (hlam : ∀ l, i ≤ l → l < i + mr → S.lamP l = 0 ∧ S.lamM l = 0)
    (hself : ∀ l, i ≤ l → l < i + mr → ∀ x : LambdaField⟦X⟧, ∃ c : LambdaField,
      selfExpr S l x = c • E0 w W)
    (hPair : ∀ l, i ≤ l → l + 1 < i + mr → ∀ u : LambdaField⟦X⟧,
      rhoRow w W ⬝ᵥ coeffVec w u = 0 → EdgePairMod S u l 1 (l + 1))
    (hX1 : ∀ v : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ v = 0 → S.X 1 *ᵥ v = 0)
    (hlast : CoveredStopLast S (i + mr - 1)) :
    RunData S (Function.update S.X (i + mr) 0) i mr where
  corner_zero l _ hl2 := by
    rw [Function.update_of_ne (by omega)]; exact S.corner_X l
  self_id l hl1 hl2 u := by
    rw [Function.update_of_ne (by omega)]
    exact real_self_exact hW S (S.X l) (S.corner_X l) (fun v => hself l hl1 hl2 v) u
  outgoing l hl1 hl2 u hu := by
    rw [Function.update_of_ne (by omega : l ≠ i + mr)]
    by_cases hl : l + 1 < i + mr
    · rw [Function.update_of_ne (by omega : l + 1 ≠ i + mr)]
      exact outgoing_modConst S u hu l 1 (l + 1) (hPair l hl1 hl u hu) hX1 (by
        rw [HeadSplit.delta, (hlam l hl1 hl2).1, (hlam l hl1 hl2).2, sub_zero])
    · have hl' : l = i + mr - 1 := by omega
      rw [show l + 1 = i + mr by omega, Function.update_self]
      simpa [hl'] using hlast u hu
  stop := Function.update_self _ _ _

theorem X_zero_along_run_start_covered [CharZero LambdaField] {w : ℕ} {W : LambdaField⟦X⟧}
    (hW : constantCoeff W ≠ 0) {M : ℕ} (S : HeadSplit w W M) (i mr : ℕ) (hm : 1 ≤ mr)
    (hlam : ∀ l, i ≤ l → l < i + mr → S.lamP l = 0 ∧ S.lamM l = 0)
    (hself : ∀ l, i ≤ l → l < i + mr → ∀ x : LambdaField⟦X⟧, ∃ c : LambdaField,
      selfExpr S l x = c • E0 w W)
    (hPair : ∀ l, i ≤ l → l + 1 < i + mr → ∀ u : LambdaField⟦X⟧,
      rhoRow w W ⬝ᵥ coeffVec w u = 0 → EdgePairMod S u l 1 (l + 1))
    (hX1 : ∀ v : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ v = 0 → S.X 1 *ᵥ v = 0)
    (hXi : ∀ v : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ v = 0 → S.X i *ᵥ v = 0)
    (hreach : ∀ l, i ≤ l → l < i + mr → FirstRowReach (S.X l))
    (hlast : CoveredStopLast S (i + mr - 1)) :
    ∀ l, i ≤ l → l < i + mr → S.X l = 0 := by
  set Xs : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField := Function.update S.X (i + mr) 0
    with hXs
  have hXs' : ∀ l, l < i + mr → Xs l = S.X l := fun l hl => Function.update_of_ne (by omega) _ _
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
      have R : RunData S Xs l (i + mr - l) := by
        have h := runData_covered_selfMod hW S i mr hm hlam hself hPair hX1 hlast
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro l' h1 h2; exact h.corner_zero l' (by omega) (by omega)
        · intro l' h1 h2; exact h.self_id l' (by omega) (by omega)
        · intro l' h1 h2; exact h.outgoing l' (by omega) (by omega)
        · rw [show l + (i + mr - l) = i + mr by omega]; exact h.stop
      have hne' : Xs l ≠ 0 := by rw [hXs' l hlt]; exact hne
      have hreach' : FirstRowReach (Xs l) := by rw [hXs' l hlt]; exact hreach l (by omega) hlt
      refine lem_last_column hW S Xs l (i + mr - l) (by omega) R hne' hreach' ?_
      intro u x hu hx
      rw [hXs' l hlt]; exact hent u x hu hx
  intro l h1 h2
  exact key (l - i) l (by omega) h2

end SkewRestorationClock.Compensation
