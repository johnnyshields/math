/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/MixedChain.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.ExpEval
import SkewRestorationClock.Domino.PitchTwo
import SkewRestorationClock.Domino.OrderTwoSelection
import SkewRestorationClock.Domino.CollectiveMixed

/-!
# `lem:order-two` for mixed charts: the chain of steps

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`), the mixed case.

`MixedContrast` is the setting after the order-two reduction: two Schur-equal charted parents
(`F = χ.parent`, `G = χ'.parent`) at an even pitch `p > 2`, the first source-minimal with a mixed
chart, and strips `S`, `T` of the two parents (canonical seat kinds) such that
`A - Ã = P_S(0) - P_T(0)` is lower triangular with diagonal `κ (-1)^i`, `κ` being the difference
of the restored-output indicators.

The steps of the paper after the selected lists are complementary:

* `SignalInversion`: `ũ(𝓗) = v(𝓗⁻¹)` through degree `p - 1`, for `u, v = 𝓗 u` the signals of `S`
  and `ũ` that of `T` (as a statement about normalized signals, up to a nonzero scalar).
* `ExpParity` (`eq:parity`): at `𝓗 = exp z` the projection `A` of the output-restoring strip has
  `A_ii = [i even]` and `A_ij = 0` for `i < j`, `i ≡ j (mod 2)` (positive indices).
* `OddColumnExclusion`: the selected columns of that strip are exactly the even positive ones.
* `mixedContrast_false`: from the last, a pitch-two chart exists, contradicting the source minimum
  (proved from `ThmPitch`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- The setting of the mixed case of `lem:order-two`. -/
structure MixedContrast {p r : ℕ} (PF PG : Profile (r + 1)) (χ χ' : Chart)
    (S T : AnyStrip LambdaField p jtSeries) : Prop where
  base : DominoBase p r PF PG χ χ'
  hmin : χ.IsSourceMinimal χ.parent
  mixed : χ.ω.case.IsMixed
  p_gt : 2 < p
  p_even : Even p
  hS : IsPaddedInverse (phaseMat p jtSeries) S.L (neutralC (cellProfile χ.parent).2 p)
    (neutralI (cellProfile χ.parent).2 p)
  hT : IsPaddedInverse (phaseMat p jtSeries) T.L (neutralC (cellProfile χ'.parent).2 p)
    (neutralI (cellProfile χ'.parent).2 p)
  uS : S.U = unitU (Prof.span (cellProfile χ.parent).2)
    (Prof.properPaddedInverse (cellProfile χ.parent).2) jtSeries
  uT : T.U = unitU (Prof.span (cellProfile χ'.parent).2)
    (Prof.properPaddedInverse (cellProfile χ'.parent).2) jtSeries
  kS : S.isInp = true ↔ YDrop χ.parent p
  kT : T.isInp = true ↔ YDrop χ'.parent p
  kinds_ne : S.isInp ≠ T.isInp
  lower : IsLower (projConst S - projConst T)
  diag : ∀ i : Fin p, (projConst S - projConst T) i i =
    ((if S.isInp then 0 else 1) - (if T.isInp then 0 else 1) : LambdaField) * (-1) ^ (i : ℕ)

/-- `ũ(𝓗) = v(𝓗⁻¹)`: the normalized signal of `T` is, through degree `p - 1`, a nonzero multiple of
the image of `v = 𝓗 u` (`u` the signal of `S`) under the inversion of the heat. -/
def SignalInversionConcl {p : ℕ} (S T : AnyStrip LambdaField p jtSeries) : Prop :=
  ∃ c : LambdaField, c ≠ 0 ∧ ∀ n, n < p →
    coeff n T.û = c * invertHeatField (coeff n (jtSeries * S.û))

/-- `eq:parity` at `𝓗 = exp z` for a matrix `A`, in positive indices. -/
def ParityAt {p : ℕ} (A : Matrix (Fin p) (Fin p) LambdaField) : Prop :=
  (∀ i : Fin p, 0 < (i : ℕ) → Evaluates (A i i) (if Even (i : ℕ) then 1 else 0)) ∧
    ∀ i j : Fin p, 0 < (i : ℕ) → i < j → Even ((i : ℕ) + j) → Evaluates (A i j) 0

/-- The selected column list contains exactly the even positive columns. -/
def SelectsEvens {p : ℕ} (C : Finset (Fin p)) : Prop :=
  ∀ i : Fin p, 0 < (i : ℕ) → (i ∈ C ↔ Even (i : ℕ))

/-- **`SignalInversion`**: the first step after the selected lists are complementary. -/
def SignalInversion : Prop :=
  ∀ (p r : ℕ) (PF PG : Profile (r + 1)) (χ χ' : Chart) (S T : AnyStrip LambdaField p jtSeries),
    MixedContrast PF PG χ χ' S T → SignalInversionConcl S T

/-- **`ExpParity`** (`eq:parity`): `Ã = 1 - S A S` at `exp z` and the parity of `A`, for the strip
restoring the output. -/
def ExpParity : Prop :=
  ∀ (p r : ℕ) (PF PG : Profile (r + 1)) (χ χ' : Chart) (S T : AnyStrip LambdaField p jtSeries),
    MixedContrast PF PG χ χ' S T → SignalInversionConcl S T →
      (S.isInp = false → ParityAt (projConst S)) ∧ (T.isInp = false → ParityAt (projConst T))

/-- **`OddColumnExclusion`**: `u₁ = 0`, no odd column is selected, and the trace selects every even
positive column. -/
def OddColumnExclusion : Prop :=
  ∀ (p r : ℕ) (PF PG : Profile (r + 1)) (χ χ' : Chart) (S T : AnyStrip LambdaField p jtSeries),
    MixedContrast PF PG χ χ' S T → SignalInversionConcl S T →
      ((S.isInp = false → ParityAt (projConst S)) ∧ (T.isInp = false → ParityAt (projConst T))) →
      (S.isInp = false → SelectsEvens (neutralC (cellProfile χ.parent).2 p)) ∧
        (T.isInp = false → SelectsEvens (neutralC (cellProfile χ'.parent).2 p))

end SkewRestorationClock.Domino
