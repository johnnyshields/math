/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Statements/Headline.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Statements.Setting
import SkewRestorationClock.Words.Basic

/-!
# The headline statements

Formalizes `shields-2026-skew-restoration-clock.tex`, «Introduction» (`sec:intro`,
`thm:pitch`, `thm:fiber`, `thm:prime`) and «The fixed mark and the two-slot criterion»
(`sec:fiber`, `cor:two-slot-criterion`). The conditional comparison interfaces use the
generation test of «The leading levels on the pitch cycle» (`sec:shifts`, `eq:generate`).

Each result is a `Prop`-valued definition: the assertion, with the paper's hypotheses and
conclusions, against the skew Schur function `cellSchur` of the copied base.  None is proved
here.  The implications the paper derives between them are in
`SkewRestorationClock.Statements.Reductions`.

* `ThmPitch`: `thm:pitch`.
* `ThmPrime`, `ThmPrimeContained`: `thm:prime`, as stated (the fiber is the class) and its
  inclusion of the class in the fiber.
* `ThmFiber`, `ThmFiberContained`: `thm:fiber`, likewise.
* `CorTwoSlotCriterion`: `cor:two-slot-criterion`, with the word condition `TwoSlotCondition`.
* `DominoTestData`, `DominoTestData.Passes`, `ThmCollective`: the generation test and
  conditional collective generation.  The reduction by `lem:probes` and the Fourier data of a domino comparison are
  not formalized: `ThmCollective` takes the predicate "some reduction of this charted pair has
  only passing domino comparisons" as a parameter.
* `QUnrestricted`: the inclusion direction of the marked-fiber equality at every source-minimal pitch.

Sorry-free.
-/

namespace SkewRestorationClock

open SkewGluing

/-- **`thm:pitch`, reconstruction at a given pitch.**  Let `F = D ∘_ω E` be a proper legal chart
of pitch `p` (width `w`, `M = N_D`, `n = |F|`).  Every connected `H` with `s_H = s_F` has exactly
two labeled residues of its closed words varying modulo `p`, and a proper legal chart
`H = A ∘_η K` of pitch `p` and width `w` with `N_A = M`, `N_K = p + w` and `2 ≤ |A|, |K| < n`.

The residues are `Words.diagramVariesSet`, the labeled residues modulo `p` of the closed words of
`H` that vary. -/
def ThmPitch : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
    ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      (Words.diagramVariesSet H p).card = 2 ∧
      ∃ χ' : Chart, IsProperLegalOfPitch χ' p ∧ χ'.IsChartOf H ∧
        χ'.ω.width = χ.ω.width ∧ span χ'.D = span χ.D ∧ span χ'.ω.E = p + χ.ω.width ∧
        2 ≤ χ'.D.card ∧ χ'.D.card < F.card ∧ 2 ≤ χ'.ω.E.card ∧ χ'.ω.E.card < F.card

/-- **`thm:prime`, as stated.**  For a proper legal chart `F = D ∘_ω E` of prime pitch, the
prescribed marked fiber `𝓕(ω, s_D)` is the entire connected Schur class of `F` (up to translation),
without assuming the lower joint package. -/
def ThmPrime : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), p.Prime → IsProperLegalOfPitch χ p → χ.IsChartOf F →
    {H | connectedClass (cellSchur F) H} = markedFiber χ.ω (cellSchur χ.D)

/-- The inclusion of `thm:prime`: every connected Schur mate of `F` lies in `𝓕(ω, s_D)`.  The
reverse inclusion is the forward composition theorem. -/
def ThmPrimeContained : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), p.Prime → IsProperLegalOfPitch χ p → χ.IsChartOf F →
    ∀ H, connectedClass (cellSchur F) H → H ∈ markedFiber χ.ω (cellSchur χ.D)

/-- **`thm:fiber`, as stated.**  Let `F = D ∘_ω E` be a proper legal source-minimal chart of area
`n`, and assume the lower joint package `J(n-1)`.  Every connected `H` with `s_H = s_F` lies in
`𝓕(ω, s_D)`; thus the fiber is the entire connected Schur class of `F`. -/
def ThmFiber : Prop :=
  ∀ (F : Diagram) (χ : Chart), χ.IsSourceMinimal F → LowerJointPackage F.card →
    {H | connectedClass (cellSchur F) H} = markedFiber χ.ω (cellSchur χ.D)

/-- The inclusion of `thm:fiber`: every connected `H` with `s_H = s_F` lies in `𝓕(ω, s_D)`. -/
def ThmFiberContained : Prop :=
  ∀ (F : Diagram) (χ : Chart), χ.IsSourceMinimal F → LowerJointPackage F.card →
    ∀ H, connectedClass (cellSchur F) H → H ∈ markedFiber χ.ω (cellSchur χ.D)

/-- The word condition of `cor:two-slot-criterion`: every connected diagram `F` with a connected
Schur mate other than `F` and `F*` admits an integer `2 ≤ p ≤ ⌊N_F / 2⌋` for which at most two
labeled residues of its closed boundary words vary modulo `p`. -/
def TwoSlotCondition : Prop :=
  ∀ F : Diagram, IsConnectedSkew F →
    (∃ H : Diagram, IsConnectedSkew H ∧ cellSchur H = cellSchur F ∧ ¬ RotationMates F H) →
      ∃ p : ℕ, 2 ≤ p ∧ p ≤ span F / 2 ∧ (Words.diagramVariesSet F p).card ≤ 2

/-- **`cor:two-slot-criterion`.**  The connected composition-and-reversal classification holds if
and only if every connected diagram with a connected Schur mate other than itself and its half-turn
admits a pitch `2 ≤ p ≤ ⌊N_F / 2⌋` at which at most two labeled residues of its closed boundary
words vary. -/
def CorTwoSlotCriterion : Prop :=
  ConnectedClassification ↔ TwoSlotCondition

/-- The data of one domino comparison that the generation test reads, in the notation of
`lem:leading`: the group order `q` generated by the leading blue support, the simultaneous row
list `θ` (entries in the coefficient field `K`), and whether one of the two upper Fourier supports
of the comparison is empty.  The matrices and supports of `sec:domino` that produce these data are
not formalized. -/
structure DominoTestData (K : Type*) [Zero K] where
  /-- One of the two upper Fourier supports is empty. -/
  upperSupportEmpty : Prop
  /-- The order `q` of the subgroup generated by the leading blue support. -/
  q : ℕ
  /-- The simultaneous row list `θ_x`, `0 ≤ x < p`. -/
  θ : ℕ → K

open Classical in
/-- **The generation test.**  A domino comparison of pitch `p` passes the test if one of the two
upper Fourier supports is empty or, with `θ` and `q` as in `lem:leading`,
`gcd(p, {x : 0 < x < p, θ_x ≠ 0}) = q` (`eq:generate`): the active positive row shifts together
generate the lift cycle `q ℤ / p ℤ`. -/
def DominoTestData.Passes {K : Type*} [Zero K] (p : ℕ) (d : DominoTestData K) : Prop :=
  d.upperSupportEmpty ∨
    Nat.gcd p (((Finset.Ioo 0 p).filter fun x => d.θ x ≠ 0).gcd id) = d.q

/-- **Conditional collective generation, collective generation at arbitrary pitch.**  Let `F = D ∘_ω E` be a proper
legal source-minimal chart of pitch `p` and `H` a connected Schur mate with a proper legal
pitch-`p` chart `χ'`.  Suppose that in a reduction of this charted pair by `lem:probes` every
domino comparison used, including after a hook probe, passes the generation test.  Then
`H ∈ 𝓕(ω, s_D)`, without assuming the lower joint package.

`PassingReduction χ χ'` stands for the hypothesis "some reduction of the charted pair `(χ, χ')`
by `lem:probes` has only passing domino comparisons".  Neither the reduction nor the Fourier data
of a domino comparison is formalized, so this is the statement for a supplied predicate: it is the
paper's theorem for the predicate the paper defines, and it is not true of every predicate. -/
def ThmCollective (PassingReduction : Chart → Chart → Prop) : Prop :=
  ∀ (F H : Diagram) (χ χ' : Chart) (p : ℕ), χ.IsSourceMinimal F → χ.period = p →
    IsConnectedSkew H → cellSchur H = cellSchur F → IsProperLegalOfPitch χ' p → χ'.IsChartOf H →
    PassingReduction χ χ' → H ∈ markedFiber χ.ω (cellSchur χ.D)

/-- **`QUnrestricted`.**  For a proper legal source-minimal chart `F = D ∘_ω E` of area `n` and
arbitrary pitch: does every connected Schur mate of `F` lie in the prescribed marked fiber
`𝓕(ω, s_D)` without the lower joint package `J(n-1)`?  This is the assertion asked about; whether
it holds is open. -/
def QUnrestricted : Prop :=
  ∀ (F : Diagram) (χ : Chart), χ.IsSourceMinimal F →
    ∀ H, connectedClass (cellSchur F) H → H ∈ markedFiber χ.ω (cellSchur χ.D)

end SkewRestorationClock
