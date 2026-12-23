-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/NeutralInterfaces.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/NeutralInterfaces.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/NeutralInterfaces.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedF1Agree
import SkewRibbonRecognition.Cofaces.CohMixedClock
import SkewRibbonRecognition.Cofaces.CoherentTop
import SkewRibbonRecognition.Cofaces.LetterAffine

/-!
# Interfaces of the unrestricted mixed column equation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`).  The column equation
`η Q_{N+δ-g} = -b` at every absent mixed column is assembled at the coherent mixed point `c` of
`coh_mixed_clock` from four statements, stated here as propositions so that each can be proved
independently.

* `leftRow L s t σ c`: the row `λ = ellResp` of the actual alphabet `pointAlphabet c s t`, with
  `λ_x = [u¹] ℓ_x` at a native row `x` and `λ_{r+b} = [u⁰] ℓ_b`.
* `cofaceZ J t d`: the correction coefficient `Z_d = ∑_i (T⁻¹)_{t,i} h_{ξ_i - d}` of the proper
  matrix `T = (h_{ξ_i - ζ_j})` of the profile `J`, zero when `t` is not a proper column
  (`t = 0`).
* `CofaceDecomp`: **the uniqueness half.**  A row `λ` supported on the rows `X_J` that annihilates
  every column of `Y_J` except `t`, with nonzero top coefficient, is `λ_N` times the left coframe
  plus the residual at `t` times the correction row; read at a column `d` this is
  `λ·h_{·-d} = λ_N Q_{N-d} + (λ·h_{·-t}) Z_d`.
* `CohMixedPointMarkOnly`: **the mark-only half.**  The coherent mixed point can be chosen with
  every coordinate that is neither an outside coordinate nor the returned coordinate `R_1` in the
  mark field `letterField (v+1)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap

/-- **The correction coefficient `Z_d`** of the proper matrix of a profile: the row of the inverse
of `T = (h_{ξ_i - ζ_j})` at the proper column `t`, read against the column `h_{ξ_i - d}`.  It is
zero when `t` is not a proper column. -/
noncomputable def cofaceZ {n : ℕ} (J : Profile n) (t d : ℤ) : CohField := by
  classical
  exact if h : ∃ j : Fin n, properCols J j = t then
    ∑ i, ((jtG cohH (properRows J) (properCols J))⁻¹ h.choose i) * cohH (properRows J i - d)
  else 0

/-- **The uniqueness half of the column equation** (`ph:zero-matrix`, "uniqueness of the complete
left coframe").  A row `λ` supported on `X_J` with nonzero top coefficient that annihilates every
column `y ≠ t` of `Y_J` equals `λ_N` times the left coframe plus its residual at `t` times the
correction row.  Read at a column `d`, with `0 < d < N`:
`∑_x λ_x h_{x-d} = λ_N Q_{N-d} + (∑_x λ_x h_{x-t}) Z_d`, where `Q_A` is the numerator
coefficient `cofaceQcoh` of the rotated profile. -/
def CofaceDecomp : Prop :=
  ∀ (E : Diagram), IsConnectedSkew E → ∀ (lam : ℤ → CohField) (t : ℤ),
    (∀ x, lam x ≠ 0 → x ∈ betaX E) → lam (span E) ≠ 0 → t ∈ betaY E →
    (∀ y ∈ betaY E, y ≠ t → ∑ x ∈ betaX E, lam x * cohH (x - y) = 0) →
    ∀ d : ℤ, 0 < d → d < (span E : ℤ) →
      ∑ x ∈ betaX E, lam x * cohH (x - d) =
        lam (span E) * cofaceQcoh (cellProfile E).2 ((span E : ℤ) - d) +
          (∑ x ∈ betaX E, lam x * cohH (x - t)) * cofaceZ (cellProfile E).2 t d

/-- **The mark-only half of the column equation.**  At a mixed landing the coherent point of
`coh_mixed_clock` can be taken with every coordinate other than the outside coordinates and the
returned coordinate `R_1` in the mark field `letterField (v + 1)`.  (In particular the higher
returned coordinates `R_j`, `j ≥ 2`, are mark-only, for instance zero.) -/
def CohMixedPointMarkOnly : Prop :=
  ∀ {L : LandingData}, L.μ.case = .d → ∀ {s t : ℤ}, L.μ.HasPhases s t →
    ∃ c : LandingCoords L → CohField,
      (chartBaseG L c s.toNat t.toNat).coeff 0 ≠ 0 ∧
      (∀ n : ℕ, (n : ℤ) ≤ span L.μ.E →
        PowerSeries.coeff n ((chartBaseP L c s.toNat : PowerSeries CohField) *
          (chartBaseG L c s.toNat t.toNat : PowerSeries CohField)⁻¹) = cohH n) ∧
      ∀ j : LandingCoords L, j ∉ outsideCoordSet L → j ≠ .inr (.inr (.inr 1)) →
        c j ∈ letterField (L.μ.width + 1)

/-- The row `λ` of the actual alphabet at a mixed landing. -/
noncomputable def leftRow (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card)
    (c : LandingCoords L → CohField) : ℤ → CohField :=
  ellResp (pointAlphabet c s t) L.μ.period.toNat
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsMix L s t) (landingRows L).card) σ

end SkewRibbonRecognition
