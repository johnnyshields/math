-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Two/TwoCoincidentLineFromBands.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Two/TwoCoincidentLineFromBands.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Two/TwoCoincidentLineFromBands.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.CoincidentLineIndicator
import SkewRibbonPeriod.Reduction.Two.CoprimeCutsZero

/-!
# The two-coincident outer is a line, from the class indicators

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:mark-pair`, `eq:two-coincident-counts`, `prop:two-coincident`): with both
marks coincident, `p = A g`, `q = B g`, `gcd (A, B) = 1`, `A > B ≥ 2`, `M = μ B`, `J = μ A`, the
two parents have one weighted seam polynomial (`classCuts_ribQ_of_top`), the class positions are
`A`-periodic on the source and `B`-periodic on the counterpart, and the class of the first band
occupies every position (`coprime_cuts_whole_zero`); a class at every seam makes the outer a line.

`TwoCoincidentBandGeometry` names the geometric facts the argument is applied to, in the form of
`CoincidentBandGeometry` for a coincident counterpart: one span-`u` component per internal band on
the source and on a Schur-equal transport `T` of the counterpart, both with `𝒫(g, u)`, the
`A`-periodicity of the source class positions off the seams, their `B`-periodicity on `T`, and the
reading of the outer steps at the seams.  `twoCoincidentLine_of_geometry` closes
`TwoCoincidentLine` from it, the seam form of one diagram and the cited ribbon classification, and
`counterpartRibbonLineTwo_of_geometry` closes `CounterpartRibbonLineTwo`: the same argument at
either of the two coincident charts.

Conditional on the cited ribbon classification.  Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

/-- **The band geometry of the two-coincident gauge** (`lem:mark-pair`).  For a coincident chart
`κ` on `P` against the coincident `ρ` on `Q`, of periods `A g`, `B g`, and its case-(a) gauge `χS`
on a transport `S` of `P` with the outer of `κ`, `𝒫(g, u)` and span `L g + u`, where `L = m A`,
`m` the outer span and `u` the common width: every internal band of `S` is one span-`u` component;
the class positions are `A`-periodic off the seams `t A`; a Schur-equal transport `T` of `Q` has
`𝒫(g, u)`, one span-`u` component per internal band and `B`-periodic class positions; and a class
at every seam makes the outer a line. -/
def TwoCoincidentBandGeometry : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (_c : Comparison n F H χ χ') {P Q S : Diagram}
    {κ ρ χS : Chart} {A B g : ℕ},
    ((κ = χ ∧ ρ = χ' ∧ P = F ∧ Q = H) ∨ (κ = χ' ∧ ρ = χ ∧ P = H ∧ Q = F)) →
    markKind κ.ω = .coincident → markKind ρ.ω = .coincident →
    IsTransportOf S P → χS.D = κ.D → CoinFrame S χS κ.ω.period κ.ω.width (span κ.D) →
    κ.period = ((A * g : ℕ) : ℤ) → ρ.period = ((B * g : ℕ) : ℤ) → Nat.Coprime A B →
    κ.ω.width < g → HasPHeights S g κ.ω.width →
    span S = span κ.D * A * g + κ.ω.width →
    ¬ κ.period ∣ ρ.period → ¬ ρ.period ∣ κ.period →
      (∀ i, 0 < i → i < span κ.D * A →
        ∃ C, bandComponents S g κ.ω.width i = {C} ∧ span C = κ.ω.width) ∧
      (∀ φ : Lambda, ∀ i, 0 < i → i + A < span κ.D * A → i % A ≠ 0 →
        (i ∈ classCuts S g κ.ω.width (span κ.D * A) φ ↔
          i + A ∈ classCuts S g κ.ω.width (span κ.D * A) φ)) ∧
      (∃ T : Diagram, cellSchur T = cellSchur S ∧ HasPHeights T g κ.ω.width ∧
        (∀ i, 0 < i → i < span κ.D * A →
          ∃ C, bandComponents T g κ.ω.width i = {C} ∧ span C = κ.ω.width) ∧
        ∀ φ : Lambda, PeriodicCuts B (span κ.D * A)
          (classCuts T g κ.ω.width (span κ.D * A) φ)) ∧
      (∀ φ : Lambda, (∀ t, 1 ≤ t → t < span κ.D →
        t * A ∈ classCuts S g κ.ω.width (span κ.D * A) φ) → IsLine χS.D)

/-- **One side of the two-coincident outer.** -/
theorem twoCoincident_side_line (hRC : RibbonClassification) (hTop : TopSeamForm)
    (hG : TwoCoincidentBandGeometry) {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {P Q : Diagram} {κ ρ : Chart}
    (hside : (κ = χ ∧ ρ = χ' ∧ P = F ∧ Q = H) ∨ (κ = χ' ∧ ρ = χ ∧ P = H ∧ Q = F))
    (hκ : κ.IsSourceMinimal P) (hρ : ρ.IsSourceMinimal Q) (hPn : P.card = n)
    (hs : cellSchur P = cellSchur Q) (hk : markKind κ.ω = .coincident)
    (hk' : markKind ρ.ω = .coincident) (hD : interior κ.D = ∅)
    (hnd1 : ¬ κ.period ∣ ρ.period) (hnd2 : ¬ ρ.period ∣ κ.period) : IsLine κ.D := by
  obtain ⟨S, χS, hSP, hSD, cf⟩ := coin_ribbon_frame hκ hk hD
  obtain ⟨A, B, g, hA, hB, hA2, hB2, hcop, hu2, hug, hPS, hspS, -, heq, -, hcc⟩ :=
    coin_frame_arith c.joint hκ hρ hPn hs (by rw [hk']; decide) hnd1 hnd2 hSP cf
  obtain ⟨hone, hper, ⟨T, hTS, hPT, honeT, hperT⟩, hseam⟩ :=
    hG c hside hk hk' hSP hSD cf hA hB hcop hug hPS hspS hnd1 hnd2
  set m := span κ.D
  set j := span ρ.D
  set u := κ.ω.width
  have hm2 : 2 ≤ m := two_le_span_of_two_le_card hκ.1.1 hκ.1.2.1
  have hj2 : 2 ≤ j := two_le_span_of_two_le_card hρ.1.1 hρ.1.2.1
  have hwu : ρ.ω.width = u := hcc hk'
  have hg : 0 < g := by omega
  have hL : m * A = j * B := by
    have : m * A * g = j * B * g := by omega
    exact Nat.eq_of_mul_eq_mul_right hg this
  have hL1 : 1 < m * A := by nlinarith
  obtain ⟨C₀, hC₀s, -⟩ := hone 1 Nat.one_pos hL1
  have hC₀ : C₀ ∈ bandComponents S g u 1 := by rw [hC₀s]; exact mem_singleton_self _
  set φ := cellSchur C₀
  have hq := classCuts_ribQ_of_top hTop hTS.symm hPS hPT hu2 (by omega)
    (by rw [hspS]) hone honeT φ
  have h1 : 1 ∈ classCuts S g u (m * A) φ :=
    mem_filter.mpr ⟨mem_Ioo.mpr ⟨Nat.one_pos, hL1⟩, C₀, hC₀, rfl⟩
  rcases coprime_cuts_whole_zero hRC hA2 hB2 hcop hm2 hj2 rfl hL (hper φ) (hperT φ) hq with
    h0 | hall
  · exact absurd h1 (h0 1 Nat.one_pos hL1)
  · have hl := hseam φ fun t ht1 htm => hall (t * A) (by nlinarith)
      (Nat.mul_lt_mul_of_pos_right htm (by omega))
    rwa [hSD] at hl

/-- The periods of a nondividing comparison divide neither way. -/
theorem Comparison.not_dvd_both {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') (hnd : ¬ c.q ∣ c.p) :
    ¬ χ.period ∣ χ'.period ∧ ¬ χ'.period ∣ χ.period := by
  have hp2 : 2 ≤ χ.period := period_ge_two c.minF.1
  have hq2 : 2 ≤ χ'.period := period_ge_two c.minH.1
  have hlt := c.larger
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := Int.le_of_dvd (by omega) h; omega
  · apply hnd
    have e1 : χ.period = (c.p : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have e2 : χ'.period = (c.q : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    rw [e1, e2] at h
    exact Int.natCast_dvd_natCast.mp h

/-- **`TwoCoincidentLine`** from the class indicators: the larger-period outer is a line. -/
theorem twoCoincidentLine_of_geometry (hRC : RibbonClassification) (hTop : TopSeamForm)
    (hG : TwoCoincidentBandGeometry) : TwoCoincidentLine := by
  intro n F H χ χ' c hnd hk hk'
  left
  obtain ⟨h1, h2⟩ := c.not_dvd_both hnd
  exact twoCoincident_side_line hRC hTop hG c (Or.inl ⟨rfl, rfl, rfl, rfl⟩) c.minF c.minH c.area
    c.schur hk hk' c.ribbon h1 h2

/-- **`CounterpartRibbonLineTwo`** from the class indicators: a coincident chart with a ribbon
outer, on either side of a two-coincident comparison, has a line outer. -/
theorem counterpartRibbonLineTwo_of_geometry (hRC : RibbonClassification) (hTop : TopSeamForm)
    (hG : TwoCoincidentBandGeometry) : CounterpartRibbonLineTwo := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hk hk' _
  obtain ⟨h1, h2⟩ := c.not_dvd_both hnd
  have hFc : IsConnectedSkew F := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc : IsConnectedSkew H := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hHn : H.card = n := by
    rw [← c.area]; exact card_eq_of_cellSchur_eq hFc hHc.1 c.schur.symm
  exact ⟨fun _ _ _ hI => twoCoincident_side_line hRC hTop hG c (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
      c.minH c.minF hHn c.schur.symm hk' hk hI h2 h1,
    fun _ _ _ hI => twoCoincident_side_line hRC hTop hG c (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      c.minF c.minH c.area c.schur hk hk' hI h1 h2⟩

end SkewRibbonPeriod
