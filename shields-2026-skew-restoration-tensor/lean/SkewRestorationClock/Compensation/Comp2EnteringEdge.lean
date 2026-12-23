/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2EnteringEdge.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2Assemble
import SkewRestorationClock.Compensation.Comp2NativePairResidue

/-!
# The entering edge and the deviation at an interior free head (statements of record)

Formalizes `shields-2026-skew-restoration-clock.tex`, «Transport of the last column»
(`eq:real-self`, `eq:outgoing`) and «The entering edge» (`lem:last-column`).

The paper: let `i > 1` start a remaining run of unreturned doubly free pairs (both corners zero).
Its predecessor may end a large component.  With the fixed neutral choice `A', B'` on all free
heads, the reference `Z = T_E` of the same layout, and `ξ = z^{(i-1)p} b_x / W` for `x ∈ R_0`, the
paired projections of `H` and `Z` agree on `ξ` below `M p` (a direction of `eq:lifts`).
Differentiating along `f_{1,u}`, `u ∈ R_0`, with the nonpivot numerator `b_x` fixed, the two reads
give `A x`, `B x` on the mate, `A' x`, `B' x` on `Z`, the extra term is `-α e ρ(η x)` with
`η = (1 - A - B) u` and cancels against `(∂_u (α e ρ)) x`, and the remaining contribution is
`-X_i U_u x`.  This is "the entrance required by `lem:last-column`".

* `EnteringEdgeEntrance S i` is that entrance: `X_i U_u x = 0` for all `u, x ∈ R_0`.
* `native_of_entrance` is proved: the entrance together with the board inputs of the run
  (`last_column_of_inputs`: zero corners along the run, the inputs of `self_identity` at every
  index, the paired edge value at every edge with a driver head vanishing on `R_0`, a stop of zero
  deviation, and the two gauge forms of the first head and the reference) gives `X_i = 0`.
* `EnteringEdgeNative` states the conclusion at the level of the mate: at an interior free head with
  both corners zero (an unreturned doubly free pair that is not covered), the deviations of both
  reads vanish.  It is not proved.  The entrance itself is the unformalized calculation above.

The hypotheses of the run are the ones the paper lists: the start of the run (`hlam` from the
corners, `i > 1`), the stop of zero deviation (a native pair or a covered stop, `Comp2Stop`), the
low derivatives of the actual heads and references modulo `K E_0` (`SelfLowInputs`), and the paired
edge value (`EdgePairMod`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

/-- **The entrance of `lem:last-column`** at the head `i`: `X_i U_u x = 0` for all `u, x ∈ R_0`. -/
def EnteringEdgeEntrance {w : ℕ} {W : LambdaField⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (i : ℕ) :
    Prop :=
  ∀ u x : LambdaField⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → rhoRow w W ⬝ᵥ coeffVec w x = 0 →
    S.X i *ᵥ (S.U u *ᵥ coeffVec w x) = 0

/-- **The entrance gives the deviation zero.**  The drivers of `hself` are all `u ∈ R`
(`R = K[z]/z^{w+1}`, a derivation per `u`); the entrance is for `u, x ∈ R_0`.  With the board
inputs of the run, the entrance
`X_i U_u x = 0` on `R_0` forces `X_i = 0`. -/
theorem native_of_entrance {w : ℕ} {W : LambdaField⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (i m d : ℕ) (hm : 1 ≤ m)
    (hlam : ∀ l, i ≤ l → l < i + m → S.lamP l = 0 ∧ S.lamM l = 0)
    (hself : ∀ l, i ≤ l → l < i + m → SelfLowInputs S l)
    (hPair : ∀ l, i ≤ l → l < i + m → ∀ u : LambdaField⟦X⟧,
      rhoRow w W ⬝ᵥ coeffVec w u = 0 → EdgePairMod S u l d (l + 1))
    (hXd : ∀ v : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ v = 0 → S.X d *ᵥ v = 0)
    (hstop : S.X (i + m) = 0) (H H' : HeadBoard w)
    {a b : LambdaField⟦X⟧} (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0)
    (hBp : S.Bp i = mulMat w a * H.L * mulMat w b)
    (hA : S.A = mulMat w a * H'.L * mulMat w b)
    (hent : EnteringEdgeEntrance S i) : S.X i = 0 := by
  by_contra hne
  exact last_column_of_inputs hW S i m d hm hlam hself hPair hXd hstop hne H H' ha hb hBp hA hent

end SkewRestorationClock.Compensation

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

/-- **The deviations at an interior free head with both corners zero vanish** (both readings): the
conclusion of the entering-edge argument.  Unproved; see the module docstring.  The head `j` is
interior (`1 < j`, `j + 1 < M'`), not covered by a matched component, with the four cuts in both
readings and both corners zero (an unreturned doubly free pair). -/
def EnteringEdgeNative : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ j, 1 < j → j + 1 < M' + 1 → ¬ CoveredHeadAt' H p χ.ω.width j →
      (IsCut (Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p + (χ.ω.width + 1))) →
      Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 →
      Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 →
      headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0 ∧
        headDev (antiT (Prof.properPaddedInverse PH)) p χ.ω.width (M' + 1 - j) = 0

end SkewRestorationClock.Cell
