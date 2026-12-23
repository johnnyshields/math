/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2Stop.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2Outgoing
import SkewRestorationClock.Compensation.LastColumn

/-!
# A stop with zero deviation only on the tested rows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `eq:outgoing`, `lem:last-column`): "where the target deviation is set to
zero on the tested rows if the pair is native or a covered stop."

`lem_last_column` consumes the stop only through the outgoing identity at the last edge, where the
receiver's deviation is replaced by zero (`run_step` uses `U_u e_w = 0` and `M_u y = y_k e_w`, so
only the receiver's action on the retained column is seen).  Hence the covered stop is the run data
for the sequence `Function.update S.X (i + m) 0`: the deviations of the run itself are unchanged and
the last outgoing identity reads `π (V_u X_{i+m-1}) e_w = 0` (`runData_covered`).  For a native stop
the actual deviation is zero and `runData_of_inputs` applies.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

/-- **Run data with a covered stop.**  `hself` is `SelfLowInputs` for every driver `u ∈ R`
(`R = K[z]/z^{w+1}`, a derivation per `u`).  The inputs of `runData_of_inputs` at the edges whose
receiver is unreturned, and at the last edge the outgoing identity with the receiver's deviation
set to zero: the output of `V_u X_{i+m-1}` on `e_w` is a constant for `u ∈ R_0`. -/
theorem runData_covered {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (i m d : ℕ) (hm : 1 ≤ m)
    (hlam : ∀ l, i ≤ l → l < i + m → S.lamP l = 0 ∧ S.lamM l = 0)
    (hself : ∀ l, i ≤ l → l < i + m → SelfLowInputs S l)
    (hPair : ∀ l, i ≤ l → l + 1 < i + m → ∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 →
      EdgePairMod S u l d (l + 1))
    (hXd : ∀ v : Fin (w + 1) → K, rhoRow w W ⬝ᵥ v = 0 → S.X d *ᵥ v = 0)
    (hlast : ∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 →
      ModConst w ((S.V u * S.X (i + m - 1)) *ᵥ lastVec w)) :
    RunData S (Function.update S.X (i + m) 0) i m where
  corner_zero l _ hl2 := by
    rw [Function.update_of_ne (by omega)]; exact S.corner_X l
  self_id l hl1 hl2 u := by
    rw [Function.update_of_ne (by omega)]
    exact real_self_of_hyps hW S l (hlam l hl1 hl2).1 (hlam l hl1 hl2).2 (hself l hl1 hl2) u
  outgoing l hl1 hl2 u hu := by
    rw [Function.update_of_ne (by omega : l ≠ i + m)]
    by_cases hl : l + 1 < i + m
    · rw [Function.update_of_ne (by omega : l + 1 ≠ i + m)]
      exact outgoing_modConst S u hu l d (l + 1) (hPair l hl1 hl u hu) hXd (by
        rw [HeadSplit.delta, (hlam l hl1 hl2).1, (hlam l hl1 hl2).2, sub_zero])
    · have hl' : l = i + m - 1 := by omega
      rw [show l + 1 = i + m by omega, Function.update_self]
      simpa [hl'] using hlast u hu
  stop := Function.update_self _ _ _

/-- **`lem:last-column` with a covered stop.**  Given the row test for the first deviation. -/
theorem last_column_covered [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (i m d : ℕ) (hm : 1 ≤ m)
    (hlam : ∀ l, i ≤ l → l < i + m → S.lamP l = 0 ∧ S.lamM l = 0)
    (hself : ∀ l, i ≤ l → l < i + m → SelfLowInputs S l)
    (hPair : ∀ l, i ≤ l → l + 1 < i + m → ∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 →
      EdgePairMod S u l d (l + 1))
    (hXd : ∀ v : Fin (w + 1) → K, rhoRow w W ⬝ᵥ v = 0 → S.X d *ᵥ v = 0)
    (hlast : ∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 →
      ModConst w ((S.V u * S.X (i + m - 1)) *ᵥ lastVec w))
    (hne : S.X i ≠ 0) (hreach : FirstRowReach (S.X i)) :
    ¬ ∀ u x : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → rhoRow w W ⬝ᵥ coeffVec w x = 0 →
      S.X i *ᵥ (S.U u *ᵥ coeffVec w x) = 0 := by
  have hi : i ≠ i + m := by omega
  have := lem_last_column hW S (Function.update S.X (i + m) 0) i m hm
    (runData_covered hW S i m d hm hlam hself hPair hXd hlast)
    (by rw [Function.update_of_ne hi]; exact hne)
    (by rw [Function.update_of_ne hi]; exact hreach)
  rwa [Function.update_of_ne hi] at this

end SkewRestorationClock.Compensation
