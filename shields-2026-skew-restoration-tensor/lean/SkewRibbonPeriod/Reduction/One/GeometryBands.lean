-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/One/GeometryBands.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/One/GeometryBands.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/One/GeometryBands.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.CoincidentLineIndicator
import SkewRibbonPeriod.Reduction.CounterpartBand
import SkewRibbonPeriod.Reduction.TopSeamProof

/-!
# One component per internal band on the coincident source

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "Each marked band is one actual connected span-`u`
component on both sides.  On the coincident side a true original seam gives height `Ω + 1`,
propagated by `𝒫`."

`coin_source_band_single` is the first clause of `CoincidentBandGeometry`, for a source whose outer
is a ribbon (not yet a row): the coincident case-(a) chart has height at least two on the first
block (`coin_block_two`), the `g`-periodic heights carry this to every internal marked band
(`band_height_eq`), and `band_single_of_heights` reads off one component of span `u`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- **Every internal band of a coincident case-(a) source with ribbon outer is one component of
span `u`.** -/
theorem coin_source_band_single {S : Diagram} {χS : Chart} {κ : Chart} {A g : ℕ}
    (hk : markKind κ.ω = .coincident)
    (cf : CoinFrame S χS κ.ω.period κ.ω.width (span κ.D)) (hDS : χS.D = κ.D)
    (hper : κ.period = ((A * g : ℕ) : ℤ)) (hug : κ.ω.width < g)
    (hH : HasPHeights S g κ.ω.width) (hspS : span S = span κ.D * A * g + κ.ω.width)
    {i : ℕ} (hi0 : 0 < i) (hiL : i < span κ.D * A) :
    ∃ C, bandComponents S g κ.ω.width i = {C} ∧ span C = κ.ω.width := by
  have hχS := cf.minimal.1
  have hwκ : κ.ω.width ≠ 0 := by
    intro h; unfold markKind at hk; rw [if_pos h] at hk; exact absurd hk (by decide)
  have hwS : χS.ω.width ≠ 0 := by rw [cf.width]; exact hwκ
  have hW : χS.ω.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h; apply hwS; simp [width, span, contents, h]
  have hl : χS.ω.IsLegalNonempty := ⟨hχS.2.2.2, hW⟩
  obtain ⟨s, hph⟩ := cf.phases
  obtain ⟨e1, e2⟩ := phase_eq hl hph
  have hkS : markKind χS.ω = .coincident := by
    unfold markKind
    rw [if_neg hwS, if_pos (e1.trans e2.symm)]
  have hu2 : 2 ≤ κ.ω.width := by
    obtain ⟨hs1, -, -, ht2, -⟩ := id hph
    have hwz : χS.ω.widthZ = (χS.ω.width : ℤ) := rfl
    rw [← cf.width]
    have : 2 ≤ (χS.ω.width : ℤ) := by omega
    exact_mod_cast this
  set u := κ.ω.width with hu
  set L := span κ.D * A with hLdef
  have hg : 0 < g := by omega
  have hκ2 : 2 ≤ span κ.D := by
    rw [← hDS]; exact two_le_span_of_two_le_card hχS.1 hχS.2.1
  have hA1 : 1 ≤ A := by
    have hp := hχS.2.2.2.period_pos
    rw [cf.period] at hp
    change 0 < κ.period at hp
    rw [hper] at hp
    have : 0 < A * g := by exact_mod_cast hp
    exact Nat.pos_of_mul_pos_right this
  have hL1 : A < L := by nlinarith
  have hspan : span S / g = L := by
    rw [hspS, span_div hug]
  have hpc : χS.ω.period.toNat = A * g := by
    rw [cf.period]; change κ.period.toNat = _; rw [hper, Int.toNat_natCast]
  have hSc : IsConnectedSkew S := hH.1
  refine band_single_of_heights hH hspan hu2 (fun i' a h1 h2 hau => ?_) hi0 hiL
  have hlt : χS.ω.period.toNat + a < span S := by
    rw [hpc, hspS]
    have : A * g < L * g := Nat.mul_lt_mul_of_pos_right hL1 hg
    omega
  have h0 := coin_block_two hχS hkS cf.minimal.2.1 (a := a) (by rw [cf.width]; exact hau) hlt
  rw [hpc] at h0
  have hag : a < g := by omega
  rcases le_total i' A with h | h
  · rw [band_height_eq hH hspan hug hag h1 h hL1] at h0; exact h0
  · rw [band_height_eq hH hspan hug hag hA1 h h2]; exact h0

/-- The hypotheses of `CoincidentBandGeometry`, one comparison and one side. -/
def CoinBandHyp {n : ℕ} {F H : Diagram} {χ χ' : Chart} (_c : Comparison n F H χ χ')
    (P Q S : Diagram) (κ ρ χS : Chart) (A B g : ℕ) : Prop :=
  ((κ = χ ∧ ρ = χ' ∧ P = F ∧ Q = H) ∨ (κ = χ' ∧ ρ = χ ∧ P = H ∧ Q = F)) ∧
    markKind κ.ω = .coincident ∧ markKind ρ.ω = .distinct ∧
    IsTransportOf S P ∧ χS.D = κ.D ∧ CoinFrame S χS κ.ω.period κ.ω.width (span κ.D) ∧
    κ.period = ((A * g : ℕ) : ℤ) ∧ ρ.period = ((B * g : ℕ) : ℤ) ∧ Nat.Coprime A B ∧
    κ.ω.width < g ∧ HasPHeights S g κ.ω.width ∧
    span S = span κ.D * A * g + κ.ω.width

/-- **The `A`-periodicity of the class positions of the coincident source** (second clause of
`CoincidentBandGeometry`; `lem:one-coincident-entry`, "The row coding has only the initial `t`
correction and terminal `M a g + s = L g + t` correction.  Both are outside the internal marked
bands, so their complete component words have period `a`"), a named input. -/
def CoincidentClassPeriodic : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {P Q S : Diagram}
    {κ ρ χS : Chart} {A B g : ℕ}, CoinBandHyp c P Q S κ ρ χS A B g →
      ∀ φ : Lambda, ∀ i, 0 < i → i + A < span κ.D * A → i % A ≠ 0 →
        (i ∈ classCuts S g κ.ω.width (span κ.D * A) φ ↔
          i + A ∈ classCuts S g κ.ω.width (span κ.D * A) φ)

/-- **The counterpart class positions** (third clause of `CoincidentBandGeometry`;
`lem:one-coincident-entry`, "On the wide row side its indicator word has period `a`"): the same
transport of the counterpart has `𝒫(g, u)`, one span-`u` component per internal band and
`B`-periodic class positions, and is Schur-equal to the source.  A named input. -/
def CoincidentCounterpartBands : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {P Q S : Diagram}
    {κ ρ χS : Chart} {A B g : ℕ}, CoinBandHyp c P Q S κ ρ χS A B g →
      ∃ T : Diagram, cellSchur T = cellSchur S ∧ HasPHeights T g κ.ω.width ∧
        (∀ i, 0 < i → i < span κ.D * A →
          ∃ C, bandComponents T g κ.ω.width i = {C} ∧ span C = κ.ω.width) ∧
        ∀ φ : Lambda, PeriodicCuts B (span κ.D * A) (classCuts T g κ.ω.width (span κ.D * A) φ)

/-- **A class at every seam makes the outer a line** (fourth clause of `CoincidentBandGeometry`;
`lem:one-coincident-entry`, "In a genuine case-(a) gauge its outer is `D_J` for `f = s_W`,
`AT(D_J)` for `f = s_Ŵ`"), a named input. -/
def CoincidentSeamLine : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {P Q S : Diagram}
    {κ ρ χS : Chart} {A B g : ℕ}, CoinBandHyp c P Q S κ ρ χS A B g →
      ∀ φ : Lambda, (∀ t, 1 ≤ t → t < span κ.D →
        t * A ∈ classCuts S g κ.ω.width (span κ.D * A) φ) → IsLine χS.D

/-- **`CoincidentBandGeometry`** from its three remaining clauses; the first clause is
`coin_source_band_single`. -/
theorem coincidentBandGeometry_of (h2 : CoincidentClassPeriodic)
    (h3 : CoincidentCounterpartBands) (h4 : CoincidentSeamLine) : CoincidentBandGeometry := by
  intro n F H χ χ' c P Q S κ ρ χS A B g hside hk hk' hSP hSD cf hA hB hcop hug hPS hspS
  have hyp : CoinBandHyp c P Q S κ ρ χS A B g :=
    ⟨hside, hk, hk', hSP, hSD, cf, hA, hB, hcop, hug, hPS, hspS⟩
  exact ⟨fun i hi0 hiL => coin_source_band_single hk cf hSD hA hug hPS hspS hi0 hiL,
    fun φ i hi hiA hm => h2 c hyp φ i hi hiA hm, h3 c hyp, fun φ h => h4 c hyp φ h⟩

/-- **`OneCoincidentLine`** from the ribbon classification and the three remaining clauses of the
band geometry. -/
theorem oneCoincidentLine_of_clauses (hRC : RibbonClassification) (h2 : CoincidentClassPeriodic)
    (h3 : CoincidentCounterpartBands) (h4 : CoincidentSeamLine) : OneCoincidentLine :=
  oneCoincidentLine_of_indicator hRC topSeamForm (coincidentBandGeometry_of h2 h3 h4)

end SkewRibbonPeriod
