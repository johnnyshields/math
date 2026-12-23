-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AmpChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AmpChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AmpChart.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChartSpecialization

/-!
# The amplified chart: the landing chart at horizon `2`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: "The dense full chart
is `P_full = P' + R₁ z^{r+s} + R₂ z^{2r+s} + ∑_i α_{P_i} z^{r+i}`, `G_full = G' + ∑_j α_{G_j}
z^{r+j}`."

The chart of a landing has returned terms `∑_{ℓ=1}^{M} R_ℓ z^{ℓr+s}` and outside waves of depth
`a` at `(M - a) r + i`, `1 ≤ a < M`.  At horizon `M = 2` these are exactly the returned terms
`R₁ z^{r+s}`, `R₂ z^{2r+s}` and the single depth `a = 1` of waves at `r + i`.  So the dense chart of
`Z = Row₂ ∘_μ J` is the chart of `μ` at horizon two.  The definitions here take the horizon as a
parameter, so that every later statement about the amplified chart is over the coordinate set
`AmpCoords μ = ChartCoords μ.E v 2 LandingRest`.

* `AmpCoords`, `ampP`, `ampG`, `ampAlphabet` at an arbitrary horizon `M` for an ordinary finer.
* `ampP_landing`, `ampG_landing`: at the horizon `M = L.M` they are the chart of the landing.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Polynomial

/-- The coordinate set of the chart of `μ` at horizon `M`. -/
abbrev AmpCoords (μ : MarkedInner) (M : ℕ) : Type :=
  ChartCoords μ.E μ.width M LandingRest

section Amp

variable (μ : MarkedInner) (M : ℕ)

/-- The low numerator positions. -/
noncomputable def ampLowP : Finset ℕ :=
  (Finset.range (μ.width + 1)).filter fun k => (k : ℤ) ∉ betaX μ.E

/-- The low denominator positions other than the returned column `t`. -/
noncomputable def ampLowG (t : ℕ) : Finset ℕ :=
  (Finset.range (μ.width + 1)).filter fun k => k ≠ t ∧ (k : ℤ) ∈ betaY μ.E

/-- The coordinate as an element of the coordinate field. -/
noncomputable def ampX (c : AmpCoords μ M) : CoordField (AmpCoords μ M) := coordElt c

/-- The returned coefficients. -/
noncomputable def ampR : ℕ → CoordField (AmpCoords μ M) :=
  fun m => ampX μ M (.inr (.inr (.inr m)))

/-- The amplified numerator at the returned phase `s`, ordinary finer. -/
noncomputable def ampP (s : ℕ) : (CoordField (AmpCoords μ M))[X] :=
  ∑ k ∈ ampLowP μ, C (ampX μ M (.inr (.inr (.inl (.inl k))))) * X ^ k +
    ∑ p : OutsideP μ.E μ.width, C (ampX μ M (.inl (.inl p))) * X ^ p.val.toNat +
    returnedShift M μ.period.toNat s (ampR μ M) +
    ∑ a : Fin M, ∑ o : OutsideP μ.E μ.width, if 1 ≤ a.val then
      C (ampX μ M (.inr (.inl (a, Sum.inl o)))) * X ^ ((M - a.val) * μ.period.toNat + o.val.toNat)
    else 0

/-- The amplified denominator at the phases `(s, t)`, ordinary finer. -/
noncomputable def ampG (t : ℕ) : (CoordField (AmpCoords μ M))[X] :=
  X ^ t + ∑ k ∈ ampLowG μ t, C (ampX μ M (.inr (.inr (.inl (.inr k))))) * X ^ k +
    ∑ g : OutsideG μ.E μ.width, C (ampX μ M (.inl (.inr g))) * X ^ g.val.toNat +
    ∑ a : Fin M, ∑ o : OutsideG μ.E μ.width, if 1 ≤ a.val then
      C (ampX μ M (.inr (.inl (a, Sum.inr o)))) * X ^ ((M - a.val) * μ.period.toNat + o.val.toNat)
    else 0

/-- The amplified alphabet. -/
noncomputable def ampAlphabet (s t : ℕ) : ℤ → CoordField (AmpCoords μ M) :=
  chartAlphabet (ampP μ M s) (ampG μ M t)

end Amp

section Landing

variable (L : LandingData)

theorem ampP_landing (s : ℕ) (hmix : ¬ L.μ.case.IsMixed) :
    ampP L.μ L.M s = landingP L s := by
  unfold ampP landingP landingBaseP landingWaves
  rw [if_neg hmix]
  simp only [add_assoc]
  rfl

theorem ampG_landing (t s : ℕ) (hmix : ¬ L.μ.case.IsMixed) :
    ampG L.μ L.M t = landingG L s t := by
  unfold ampG landingG landingBaseG landingWaves
  rw [if_neg hmix, sub_zero]
  simp only [add_assoc]
  rfl

end Landing

end SkewRibbonRecognition
