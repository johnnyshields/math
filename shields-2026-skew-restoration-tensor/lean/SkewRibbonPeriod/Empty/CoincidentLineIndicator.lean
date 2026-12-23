-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/CoincidentLineIndicator.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/CoincidentLineIndicator.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/CoincidentLineIndicator.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.CoincidentFrameLine
import SkewRibbonPeriod.Empty.CoprimeCutsLine
import SkewRibbonPeriod.Reduction.IndicatorCuts
import SkewRibbonPeriod.Empty.IndicatorGeneral

/-!
# The coincident-side outer is a line, from the class indicators

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`, last two paragraphs): "On the wide row side its
indicator word has period `a` ... On the coincident side the indicator native has `b` cells and
empty overlap.  In a genuine case-(a) gauge its outer is `D_J` for `f = s_W`, `AT(D_J)` for
`f = s_Ŵ`, and `Row_J` for any other class ... Choose any class that occurs.  Its indicator has a
cut, so it is the whole column.  Therefore that class occupies every internal position on both
sides.  The actual empty line action on the coincident side now makes its original outer a row or
column."

The coincident side is put in a case-(a) gauge on its own ribbon outer (`coin_ribbon_frame`), with
no line hypothesis, so the order is the paper's: the frame arithmetic and `𝒫(g, u)` on the source
(`coin_frame_arith`) and the indicator come first, the line outer last.  The analytic input is the
seam form of one diagram, `TopSeamForm`, through `classCuts_ribQ_of_top`; `CoincidentBandGeometry`
names the geometric facts it is applied to: one span-`u` component per internal band on both
parents, the `A`- and `B`-periodicity of their class positions, and the reading of the outer step
at a seam.  `oneCoincidentLine_of_indicator` closes `OneCoincidentLine` by `coprime_cuts_whole`,
so `OneCoincidentFrame` follows (`oneCoincidentFrame_of_indicator`).

Conditional on the cited ribbon classification.  Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

/-- **The band geometry of the coincident gauge** (`lem:one-coincident-entry`).  For the coincident
chart `κ` on `P` against the counterpart `ρ` on `Q`, of periods `A g`, `B g`, and its case-(a)
gauge `χS` on a transport `S` of `P` with the outer of `κ`, `𝒫(g, u)` and span `L g + u`, where
`L = m A`, `m` the outer span and `u` the width: every internal band of `S` is one span-`u`
component ("Each marked band is one actual connected span-`u` component on both sides"); the class
positions are `A`-periodic off the seams `t A` (the copies of the inner); the same transport `T` of
`Q` has `𝒫(g, u)`, one span-`u` component per internal band and `B`-periodic class positions ("On
the wide row side its indicator word has period `a`"); and a class at every seam makes the outer a
line ("In a genuine case-(a) gauge its outer is `D_J` for `f = s_W`, `AT(D_J)` for `f = s_Ŵ`"). -/
def CoincidentBandGeometry : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (_c : Comparison n F H χ χ') {P Q S : Diagram}
    {κ ρ χS : Chart} {A B g : ℕ},
    ((κ = χ ∧ ρ = χ' ∧ P = F ∧ Q = H) ∨ (κ = χ' ∧ ρ = χ ∧ P = H ∧ Q = F)) →
    markKind κ.ω = .coincident → markKind ρ.ω = .distinct →
    IsTransportOf S P → χS.D = κ.D → CoinFrame S χS κ.ω.period κ.ω.width (span κ.D) →
    κ.period = ((A * g : ℕ) : ℤ) → ρ.period = ((B * g : ℕ) : ℤ) → Nat.Coprime A B →
    κ.ω.width < g → HasPHeights S g κ.ω.width →
    span S = span κ.D * A * g + κ.ω.width →
      (∀ i, 0 < i → i < span κ.D * A →
        ∃ C, bandComponents S g κ.ω.width i = {C} ∧ span C = κ.ω.width) ∧
      (∀ φ : Lambda, ∀ i, 0 < i → i + A < span κ.D * A → i % A ≠ 0 →
        (i ∈ classCuts S g κ.ω.width (span κ.D * A) φ ↔
          i + A ∈ classCuts S g κ.ω.width (span κ.D * A) φ)) ∧
      (∃ T : Diagram, cellSchur T = cellSchur S ∧ HasPHeights T g κ.ω.width ∧
        (∀ i, 0 < i → i < span κ.D * A →
          ∃ C, bandComponents T g κ.ω.width i = {C} ∧ span C = κ.ω.width) ∧
        ∀ φ : Lambda, PeriodicCuts B (span κ.D * A) (classCuts T g κ.ω.width (span κ.D * A) φ)) ∧
      (∀ φ : Lambda, (∀ t, 1 ≤ t → t < span κ.D →
        t * A ∈ classCuts S g κ.ω.width (span κ.D * A) φ) → IsLine χS.D)

/-- **One side of `OneCoincidentLine`.** -/
theorem coin_side_line (hRC : RibbonClassification) (hTop : TopSeamForm)
    (hI : CoincidentBandGeometry) {n : ℕ}
    {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {P Q : Diagram} {κ ρ : Chart}
    (hside : (κ = χ ∧ ρ = χ' ∧ P = F ∧ Q = H) ∨ (κ = χ' ∧ ρ = χ ∧ P = H ∧ Q = F))
    (hκ : κ.IsSourceMinimal P) (hρ : ρ.IsSourceMinimal Q) (hPn : P.card = n)
    (hs : cellSchur P = cellSchur Q) (hk : markKind κ.ω = .coincident)
    (hk' : markKind ρ.ω = .distinct) (hD : interior κ.D = ∅)
    (hnd1 : ¬ κ.period ∣ ρ.period) (hnd2 : ¬ ρ.period ∣ κ.period) : IsLine κ.D := by
  obtain ⟨S, χS, hSP, hSD, cf⟩ := coin_ribbon_frame hκ hk hD
  obtain ⟨A, B, g, hA, hB, hA2, hB2, hcop, hu2, hug, hPS, hspS, -, heq, hd, -⟩ :=
    coin_frame_arith c.joint hκ hρ hPn hs (by rw [hk']; decide) hnd1 hnd2 hSP cf
  obtain ⟨hone, hper, ⟨T, hTS, hPT, honeT, hperT⟩, hseam⟩ :=
    hI c hside hk hk' hSP hSD cf hA hB hcop hug hPS hspS
  set m := span κ.D
  set j := span ρ.D
  set u := κ.ω.width
  set w := ρ.ω.width
  have hm2 : 2 ≤ m := two_le_span_of_two_le_card hκ.1.1 hκ.1.2.1
  have hj2 : 2 ≤ j := two_le_span_of_two_le_card hρ.1.1 hρ.1.2.1
  have hwu := hd hk'
  -- `w < B g`, the width of a positive mark being below its period
  have hwB : w < B * g := by
    have hW : ρ.ω.W.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have := width_eq_zero_of_eq_empty h
      omega
    have hl : ρ.ω.IsLegalNonempty := ⟨hρ.1.2.2.2, hW⟩
    have := hl.width_lt_period
    have e : ρ.ω.period = ((B * g : ℕ) : ℤ) := hB
    have : ((w : ℕ) : ℤ) < ((B * g : ℕ) : ℤ) := by
      rw [← e]; exact this
    exact_mod_cast this
  have hg : 0 < g := by omega
  have hlt : j * B < m * A := by
    by_contra h
    have : m * A * g ≤ j * B * g := Nat.mul_le_mul_right g (by omega)
    omega
  set k := m * A - j * B with hk
  have hkg : k * g = w - u := by
    rw [hk, Nat.sub_mul]; omega
  have hkB : k < B := by
    by_contra h
    have : B * g ≤ k * g := Nat.mul_le_mul_right g (by omega)
    omega
  have hL : m * A = j * B + k := by omega
  -- the class of band `1`
  have hL1 : 1 < m * A := by nlinarith
  obtain ⟨C₀, hC₀s, -⟩ := hone 1 Nat.one_pos hL1
  have hC₀ : C₀ ∈ bandComponents S g u 1 := by rw [hC₀s]; exact mem_singleton_self _
  set φ := cellSchur C₀
  have hq := classCuts_ribQ_of_top hTop hTS.symm hPS hPT hu2 (by omega)
    (by rw [hspS]) hone honeT φ
  have hC' := hperT φ
  have h1 : 1 ∈ classCuts S g u (m * A) φ :=
    mem_filter.mpr ⟨mem_Ioo.mpr ⟨Nat.one_pos, hL1⟩, C₀, hC₀, rfl⟩
  rcases coprime_cuts_whole hRC hA2 hB2 hcop hm2 hj2 (by omega) hkB rfl hL (hper φ) hC' hq with
    h0 | hall
  · exact absurd h1 (h0 1 Nat.one_pos hL1)
  · have hl := hseam φ fun t ht1 htm => hall (t * A) (by nlinarith)
      (Nat.mul_lt_mul_of_pos_right htm (by omega))
    rwa [hSD] at hl

/-- **`OneCoincidentLine`** from the class indicators. -/
theorem oneCoincidentLine_of_indicator (hRC : RibbonClassification) (hTop : TopSeamForm)
    (hI : CoincidentBandGeometry) : OneCoincidentLine := by
  intro n F H χ χ' c hnd hcase
  obtain ⟨he, he', -, hnot, hline⟩ := hcase
  have hp2 : 2 ≤ χ.period := period_ge_two c.minF.1
  have hq2 : 2 ≤ χ'.period := period_ge_two c.minH.1
  have hlt := c.larger
  have hnd' : ¬ χ.period ∣ χ'.period := fun h => by
    have := Int.le_of_dvd (by omega) h; omega
  have hnd2 : ¬ χ'.period ∣ χ.period := fun h => by
    apply hnd
    have e1 : χ.period = (c.p : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have e2 : χ'.period = (c.q : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    rw [e1, e2] at h
    exact Int.natCast_dvd_natCast.mp h
  have hFc : IsConnectedSkew F := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc : IsConnectedSkew H := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hHn : H.card = n := by
    rw [← c.area]; exact card_eq_of_cellSchur_eq hFc hHc.1 c.schur.symm
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · exact coin_side_line hRC hTop hI c (Or.inl ⟨rfl, rfl, rfl, rfl⟩) c.minF c.minH c.area c.schur hk
      (markKind_distinct he' fun h => hnot ⟨hk, h⟩) c.ribbon hnd' hnd2
  · exact coin_side_line hRC hTop hI c (Or.inr ⟨rfl, rfl, rfl, rfl⟩) c.minH c.minF hHn c.schur.symm
      hk (markKind_distinct he fun h => hnot ⟨h, hk⟩) (hline hk).2 hnd2 hnd'

/-- **`OneCoincidentFrame`** from the class indicators. -/
theorem oneCoincidentFrame_of_indicator (hRC : RibbonClassification) (hTop : TopSeamForm)
    (hI : CoincidentBandGeometry) : OneCoincidentFrame :=
  oneCoincidentFrame_of_line (oneCoincidentLine_of_indicator hRC hTop hI)

end SkewRibbonPeriod
