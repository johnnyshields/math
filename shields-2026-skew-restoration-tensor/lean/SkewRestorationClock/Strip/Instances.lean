/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/Instances.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.NeutralHead
import SkewRestorationClock.Strip.DirC

/-!
# Instances of the source-end derivative: the neutral heads through `E` and `K`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two lifts of the same local input»
(`lem:free-action`): "The two source ends give `-(A' + B') v` on this shifted head ... the opposite
selected child on the left gives `-B v`."

* `dlog_end_neutral`: `dlog_source_end_dir` with the right side `-(neutralHead ω R p a x)`.  For the
  source end of `ω = ω_E` it is `-(A' x)`; for an incident or opposite child through the inner
  `K`, `ω = ω_K` and `A` its outer (`Y^*`), with `Γ_K`: `-(B x)` (`neutralHeadThroughK`).
* `dlog_end_neutral_turned`: the same for the half-turned data `ω^*`, `A^*`, `R^*`; its right side
  is `neutralHeadTurned`, the neutral head of the turned strip (`B' = (A')^*`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon PowerSeries Matrix

/-- The neutral head through the inner `K` (mark `ωK`) at the window `a p`: `B`. -/
noncomputable abbrev neutralHeadThroughK (ωK : MarkedInner) (RK : Diagram) (p a : ℕ) :
    Matrix (Fin (ωK.width + 1)) (Fin (ωK.width + 1)) LambdaField :=
  neutralHead ωK RK p a

/-- The neutral head of the turned strip: `B' = (A')^*`, the neutral head through the half-turned
mark and row outer. -/
noncomputable abbrev neutralHeadTurned (ω : MarkedInner) (R : Diagram) (p a : ℕ) :
    Matrix (Fin (ω.rotate.width + 1)) (Fin (ω.rotate.width + 1)) LambdaField :=
  neutralHead ω.rotate (rotate R) p a

variable {ω : MarkedInner} {s t s' t' p : ℕ} {A R : Diagram} {M N : ℕ} {c c' : LambdaField⟦X⟧}

/-- **The source-end derivative with the neutral head.** -/
theorem dlog_end_neutral (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p)
    (hph : ω.HasPhases s t) (hph' : ω.rotate.HasPhases s' t')
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hspA : span A = M) (hspR : span R = N)
    (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hσ' : coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) ≠ 0)
    (hHc' : ∀ i, coeff i c' = coeff (i * p + s')
        (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)) /
      coeff s' (diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case)))
    {Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
      LambdaField}
    (hLc : IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) c) Lc
      (Finset.univ.image (Prof.properCol (cellProfile A).2))
      (Finset.univ.image (Prof.properRow (cellProfile A).2)))
    (D : DerOn LambdaField) {a : ℕ} (ha : 1 ≤ a) (haM : a < M) {b f ρ : LambdaField⟦X⟧}
    (hb : ∀ n, ω.width < n → coeff n b = 0) (hbw : coeff ω.width b = 0)
    (hf : ∀ n, n < a * p → coeff n f = 0)
    (hD : IsVariation D (Prof.span (cellProfile (ω.compose R)).2) jtSeries f)
    (hΓ : ∀ n, n < N * p + ω.width → coeff n (gammaPair (ω.compose R) * (jtSeries * f)) =
      coeff n (X ^ (a * p) * b * gridExpand p ρ))
    (j : Fin (ω.width + 1)) :
    coeff (a * p + (j : ℕ)) ((diagU (ω.compose A))⁻¹ * serD D (diagU (ω.compose A))) =
      -(neutralHead ω R p a *ᵥ fun i : Fin (ω.width + 1) => coeff (a * p + (i : ℕ)) f) j := by
  exact dlog_source_end_dir hω hp hf2 hph hph' hA hR hspA hspR hMN hRrow hσ hHc hσ' hHc' hLc D ha
    haM hb hbw hf hD hΓ j

section Turned

variable {ω' : MarkedInner}

/-- **The turned variant.**  The statement of `dlog_end_neutral` for the data `ω'` (to be taken as
`ω.rotate`), with outer `A` (`rotate A`) and row `R` (`rotate R`): the half-turn data of the
original are hypotheses on `ω'`. -/
theorem dlog_end_neutral_turned (hω : ω'.IsLegal) (hp : ω'.period = p) (hf2 : 2 ≤ p)
    (hph : ω'.HasPhases s t) (hph' : ω'.rotate.HasPhases s' t')
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hspA : span A = M) (hspR : span R = N)
    (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω'.compose R) (xPortLabel ω'.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω'.compose R) (xPortLabel ω'.case)) /
      coeff s (diagSignal (ω'.compose R) (xPortLabel ω'.case)))
    (hσ' : coeff s' (diagSignal (ω'.rotate.compose (rotate R)) (xPortLabel ω'.rotate.case)) ≠ 0)
    (hHc' : ∀ i, coeff i c' = coeff (i * p + s')
        (diagSignal (ω'.rotate.compose (rotate R)) (xPortLabel ω'.rotate.case)) /
      coeff s' (diagSignal (ω'.rotate.compose (rotate R)) (xPortLabel ω'.rotate.case)))
    {Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
      LambdaField}
    (hLc : IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) c) Lc
      (Finset.univ.image (Prof.properCol (cellProfile A).2))
      (Finset.univ.image (Prof.properRow (cellProfile A).2)))
    (D : DerOn LambdaField) {a : ℕ} (ha : 1 ≤ a) (haM : a < M) {b f ρ : LambdaField⟦X⟧}
    (hb : ∀ n, ω'.width < n → coeff n b = 0) (hbw : coeff ω'.width b = 0)
    (hf : ∀ n, n < a * p → coeff n f = 0)
    (hD : IsVariation D (Prof.span (cellProfile (ω'.compose R)).2) jtSeries f)
    (hΓ : ∀ n, n < N * p + ω'.width → coeff n (gammaPair (ω'.compose R) * (jtSeries * f)) =
      coeff n (X ^ (a * p) * b * gridExpand p ρ))
    (j : Fin (ω'.width + 1)) :
    coeff (a * p + (j : ℕ)) ((diagU (ω'.compose A))⁻¹ * serD D (diagU (ω'.compose A))) =
      -(neutralHead ω' R p a *ᵥ fun i : Fin (ω'.width + 1) => coeff (a * p + (i : ℕ)) f) j := by
  exact dlog_source_end_dir hω hp hf2 hph hph' hA hR hspA hspR hMN hRrow hσ hHc hσ' hHc' hLc D ha
    haM hb hbw hf hD hΓ j

end Turned

end SkewRestorationClock.Strip
