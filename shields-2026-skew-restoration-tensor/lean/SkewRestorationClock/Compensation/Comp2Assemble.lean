/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2Assemble.lean (dependency closure of the cell admission)
import SkewRestorationClock.Compensation.Comp2Outgoing
import SkewRestorationClock.Compensation.Comp2Boards

/-!
# `lem:last-column` from the board inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:last-column`): "Let a run of unreturned pairs terminate at a native or
covered head with the indicated positive rows.  At its first index `i` it is impossible to have
`X_i U_u x = 0` for every `u, x ∈ R_0`."

`last_column_of_inputs` states the lemma for the deviations `S.X` of a head split over the field of
the boards, with every board-level input of the preceding modules supplied as a hypothesis:

* both corners zero along the run (`hlam`);
* the inputs of `self_identity` at every index of the run (`SelfLowInputs`), giving `eq:real-self`
  exactly by the zero corner (`real_self_of_hyps`);
* the paired edge value at every edge of the run, with a driver head whose deviation vanishes on
  `R_0` (`EdgePairMod`, giving `eq:outgoing`, `outgoing_modConst`);
* a stop of zero deviation (`stop_deviation_of_native`);
* the row test, from the first deviation being the gauged difference of the padded inverses of two
  boards (`firstRowReach_of_boards`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

/-- **`lem:last-column`, board form.**  The drivers of `hself` (`SelfLowInputs`) are all
`u ∈ R`, with a derivation per `u`; `hPair` is for `u ∈ R_0`. -/
theorem last_column_of_inputs [CharZero LambdaField] {w : ℕ} {W : LambdaField⟦X⟧} {M : ℕ}
    (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (i m d : ℕ) (hm : 1 ≤ m)
    (hlam : ∀ l, i ≤ l → l < i + m → S.lamP l = 0 ∧ S.lamM l = 0)
    (hself : ∀ l, i ≤ l → l < i + m → SelfLowInputs S l)
    (hPair : ∀ l, i ≤ l → l < i + m → ∀ u : LambdaField⟦X⟧,
      rhoRow w W ⬝ᵥ coeffVec w u = 0 → EdgePairMod S u l d (l + 1))
    (hXd : ∀ v : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ v = 0 → S.X d *ᵥ v = 0)
    (hstop : S.X (i + m) = 0) (hne : S.X i ≠ 0) (H H' : HeadBoard w)
    {a b : LambdaField⟦X⟧} (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0)
    (hBp : S.Bp i = mulMat w a * H.L * mulMat w b)
    (hA : S.A = mulMat w a * H'.L * mulMat w b) :
    ¬ ∀ u x : LambdaField⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → rhoRow w W ⬝ᵥ coeffVec w x = 0 →
      S.X i *ᵥ (S.U u *ᵥ coeffVec w x) = 0 :=
  lem_last_column hW S S.X i m hm (runData_of_inputs hW S i m d hlam hself hPair hXd hstop) hne
    (firstRowReach_of_boards S i (hlam i le_rfl (by omega)).1 H H' ha hb hBp hA)

end SkewRestorationClock.Compensation
