-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWave2Cutoff.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWave2Cutoff.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWave2Cutoff.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWave2Range

/-!
# The cutoff equations of both kinds at a landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equation `ph:ordinary-gradient`:
`∑_D C_{a,D} F_{D+a,i} + ∂_{x_i} S_a = 0`, `S_a = ∑_{m=0}^{a} J_{a+τ+1-m} T_m`,
for every cutoff `1 ≤ a ≤ M` and every outside input `i`, numerator or denominator.

`OutIn.resp` and `OutIn.cutoffEq` give the response and the cutoff equation of an outside input of
either kind.  `WaveTransports` is the data under which the equation is available for every input
and every cutoff: the half-turn partners and ring transports of `WaveRotTransport` and
`WaveRotTransportG`, and the effective currents of the denominator wave charts.
`cutoffEquations_of_baselineJ` assembles `landing_cutoff_numerator` and `landing_cutoff_denominator`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing

variable {L : LandingData}

/-- The response `F_n` of the wave-free chart at an outside input of either kind. -/
noncomputable def outResp (L : LandingData) (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (o : OutIn L) (n : ℤ) : CoordField (LandingCoords L) :=
  Sum.elim (fun p => landingResp L s t r B₀ C₀ p n) (fun g => landingRespG L s t r B₀ C₀ g n) o

/-- **The cutoff equation of cutoff `a` at the outside input `o`.** -/
def CutoffEq (L : LandingData) (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (β τ a : ℕ)
    (o : OutIn L) : Prop :=
  ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
      landingArray L s j k * (((if k < a then 1 else 0) - (if L.M < j + a then 1 else 0)) *
        outResp L s t r B₀ C₀ o ((j : ℤ) + a - k))
    + ∑ m ∈ Finset.range (a + 1),
      partialField (inCoord L o) (landingRecord L s t r B₀ C₀ β m) *
        jacobiForm (landingArray L s)
          (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M (a - m + 1 + τ) = 0

/-- The half-turn partners, ring transports and denominator wave currents under which every
cutoff equation of both kinds is available. -/
structure WaveTransports (L : LandingData) (s t r v : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (Q β : ℕ) : Prop where
  num : ∀ (p : OutsideP L.μ.E L.μ.width) (a : ℕ), 1 ≤ a → a ≤ L.M →
    ∃ p' : OutsideP L.rotate.μ.E L.rotate.μ.width,
      Nonempty (WaveRotTransport L s t r B₀ C₀ β p p' a)
  den : ∀ (g : OutsideG L.μ.E L.μ.width) (a : ℕ), 1 ≤ a → a ≤ L.M →
    ∃ g' : OutsideG L.rotate.μ.E L.rotate.μ.width,
      Nonempty (WaveRotTransportG L s t r B₀ C₀ β g g' a) ∧
        DenWaveCurrent L s t r v B₀ C₀ Q g a ∧ DenWaveCurrent L.rotate s t r v B₀ C₀ Q g' a

/-- **The cutoff equations of both kinds at a landing.**  From the baseline data of the landing and
its half-turn and the transports of the wave data, every outside input of either kind satisfies the
cutoff equation at every cutoff `1 ≤ a ≤ M`. -/
theorem cutoffEquations_of_baselineJ (L : LandingData) {s t r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ) (hτ : τ ≤ 1)
    (T : WaveTransports L s t r v B₀ C₀ Q β) (a : ℕ) (ha : 1 ≤ a) (haM : a ≤ L.M)
    (o : OutIn L) : CutoffEq L s t r B₀ C₀ β τ a o := by
  rcases o with p | g
  · obtain ⟨p', ⟨W⟩⟩ := T.num p a ha haM
    exact landing_cutoff_numerator L D hτ p p' a ha haM W
  · obtain ⟨g', ⟨W⟩, hc, hcR⟩ := T.den g a ha haM
    exact landing_cutoff_denominator L D hτ g g' a haM W hc hcR

end SkewRibbonRecognition.Comparison
