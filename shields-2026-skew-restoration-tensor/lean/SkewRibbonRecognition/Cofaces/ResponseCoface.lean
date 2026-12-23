-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ResponseCoface.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ResponseCoface.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ResponseCoface.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.BaseSupport
import SkewRibbonRecognition.Cofaces.OrdinaryFold
import SkewRibbonRecognition.Completion.LandingMates

/-!
# The response identities at a landing, and the link from the response series to the cofaces

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block`, `ph:first-response`,
`ph:coface-data`, as consumed by the three zero readers `ph:ordinary-zero`, `ph:mixed-native`,
`ph:zero-matrix`.

The first response `F₁` of the actual chart of a landing is `landingF₁`: the coefficient of `u¹` of
the response series (`ordinaryFP`, `ordinaryFG`, `mixedFP`, `mixedFG`) at the outside positions, on
the wave-free alphabet.  The hypotheses of the zero readers split in two kinds.

* **The finite-block identities** (`ph:killing`, `ph:mixed-finite`): `F₁ = A x + b` with `A` skew,
  `b` independent of every outside coordinate; for an ordinary or empty finer `A` is pure `PG`
  (`OrdinaryShape`); for a mixed finer the numerator response vanishes in the one-period reading of
  `ph:mixed-native` and `F_{1,G} = A_{GG} x_G + b` (`MixedShape`).
* **The response-to-coface link** (`ph:coface-data`, `ph:zero-matrix`, `ph:ordinary-zero`): a
  response entry that is independent of every outside coordinate is the intercept `b(ϑ)` of the
  clock alone, and the paper reads it against the coherent coface `Q`: `η Q_{N+δ-i} = -b_i`
  (`MixedColumnLink`), or against the native row and column words (`OrdinaryLink`, `EmptyLink`).

`LandingFirstResponseIdentities` is the conjunction of the five.  The link is the one place where
the series `ordinaryFP`, `mixedTheta` over the rational coordinate field of the landing meet the
cofaces `cofaceP`, `cofaceQcoh` over the coherent field `CohField`; `ResponseCoface` states it and
the zero readers consume it.  This file proves the arithmetic of the consumption: the column of the
contact in the mixed baseline (`exists_contact_column`), and that a vanishing first matrix leaves
every response entry independent of the outside coordinates (`outsideConstant_of_zero_ordinary`,
`outsideConstant_of_zero_mixedG`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-! ### The column of the contact -/

/-- At a mixed landing the contact `s` is a column of the square baseline, so it has an index `σ`
in the chart's own increasing listing. -/
theorem exists_contact_column {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ}
    (hph : L.μ.HasPhases s t) :
    ∃ σ : Fin (landingRows L).card,
      listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s := by
  have hcard : (landingColsMix L s.toNat t.toNat).card = (landingRows L).card := by
    rw [landingColsMix_eq hc hph, landingRows_eq L]
    exact (native_counts L.legal hc hph).1
  have hs : s ∈ landingColsMix L s.toNat t.toNat := by
    obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
    unfold landingColsMix
    exact Finset.mem_insert.mpr (Or.inl (by omega))
  have hlist : listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card =
      fun i => (landingColsMix L s.toNat t.toNat).orderEmbOfFin hcard i := by
    unfold listOf; rw [dite_eq_left hcard]
  obtain ⟨σ, hσ⟩ : ∃ σ, (landingColsMix L s.toNat t.toNat).orderEmbOfFin hcard σ = s := by
    have := Finset.range_orderEmbOfFin (landingColsMix L s.toNat t.toNat) hcard
    have hmem : s ∈ Set.range ((landingColsMix L s.toNat t.toNat).orderEmbOfFin hcard) := by
      rw [this]; exact hs
    exact hmem
  exact ⟨σ, by rw [hlist]; exact hσ⟩

/-! ### The response entries independent of the outside coordinates -/

/-- The response entry at `i` is independent of every outside coordinate. -/
def OutsideConstant (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card)
    (i : OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width) : Prop :=
  ∀ k, outsideDer (landingPC L) (landingGC L) k (landingF₁ L s t σ i) = 0

/-- **`ph:killing`, ordinary and empty half.**  At the phases `(s, t)` the first matrix is pure
`PG` and skew, and `F₁ - A x` is independent of every outside coordinate. -/
def OrdinaryShape (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card) : Prop :=
  (∀ p p' : OutsideP L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inl p') = 0) ∧
    (∀ g g' : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inr g') = 0) ∧
    (∀ i j, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) i j =
      -firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) j i) ∧
    ∀ i k, outsideDer (landingPC L) (landingGC L) k
      (landingF₁ L s t σ i - ∑ j, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) i j *
        outsideCoord (landingPC L) (landingGC L) j) = 0

/-- A vanishing `PG` matrix, with the pure and skew shape, leaves every response entry independent
of the outside coordinates. -/
theorem outsideConstant_of_zero_ordinary {L : LandingData} {s t : ℕ}
    {σ : Fin (landingRows L).card} (hsh : OrdinaryShape L s t σ)
    (hz : ∀ (j : OutsideP L.μ.E L.μ.width) (k : OutsideG L.μ.E L.μ.width),
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl j) (.inr k) = 0)
    (i : OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width) : OutsideConstant L s t σ i := by
  obtain ⟨hPP, hGG, hsk, hrem⟩ := hsh
  intro k
  have hA : ∀ j, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) i j = 0 := by
    intro j
    rcases i with p | g <;> rcases j with p' | g'
    · exact hPP p p'
    · exact hz p g'
    · rw [hsk, hz p' g]; simp
    · exact hGG g g'
  have := hrem i k
  simpa [hA] using this

/-- **`ph:mixed-finite`.**  At the phases `(s, t)` and the column `σ` of the contact: the full
numerator response vanishes at every available outside input, in the one-period reading of
`ph:mixed-native` (`ellResp` on the wave-free alphabet), and `F_{1,G} - A_{GG} x_G` is independent
of every outside coordinate. -/
def MixedShape (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card) : Prop :=
  (∀ i : ℤ, (L.μ.width : ℤ) < i → i < (span L.μ.E : ℤ) → i ∉ betaX L.μ.E →
      i - L.δ < (span L.μ.E : ℤ) →
      ellResp (landingBaseAlphabet L s t) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ (i - L.δ) = 0) ∧
    ∀ (g : OutsideG L.μ.E L.μ.width) k, outsideDer (landingPC L) (landingGC L) k
      (landingF₁ L s t σ (.inr g) - ∑ g' : OutsideG L.μ.E L.μ.width,
        firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inr g') *
          outsideCoord (landingPC L) (landingGC L) (.inr g')) = 0

/-- A vanishing `GG` matrix leaves every mixed `G` response entry independent of the outside
coordinates. -/
theorem outsideConstant_of_zero_mixedG {L : LandingData} {s t : ℕ}
    {σ : Fin (landingRows L).card} (hsh : MixedShape L s t σ)
    (hz : ∀ j k : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr j) (.inr k) = 0)
    (g : OutsideG L.μ.E L.μ.width) : OutsideConstant L s t σ (.inr g) := by
  intro k
  have := hsh.2 g k
  simpa [hz g] using this

/-! ### The response-to-coface link -/

/-- **`ph:zero-matrix`, the column equations.**  At a mixed landing, phases `(s, t)` and the column
`σ` of the contact, a `G` response entry at an available denominator input `g`, with the target
`N + δ - g` in `(v, N)`, that is independent of every outside coordinate is the intercept `b(ϑ)`
of the clock; its coface reading is `η Q_{N+δ-g} = -b`, the equation `ZeroMatrixEquation`. -/
def MixedColumnLink : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.case = .d → 0 < L.w → ∀ s t : ℤ, L.μ.IsPhases s t →
    ∀ σ : Fin (landingRows L).card,
      listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s →
      ∀ g : OutsideG L.μ.E L.μ.width, (L.μ.width : ℤ) < (span L.μ.E : ℤ) + L.δ - g.val →
        (span L.μ.E : ℤ) + L.δ - g.val < span L.μ.E →
        OutsideConstant L s.toNat t.toNat σ (.inr g) →
        ZeroMatrixEquation (cellProfile L.μ.E).2 L.μ.width L.δ g.val

/-- **`ph:ordinary-zero`, the readers.**  At an ordinary case-(a) finer with phases `(s, t)`: if
every response entry is independent of every outside coordinate, a nonreturned actual row cannot
meet an available input (`OrdinaryRowReader`: the absent numerator `i` would have a response that
is not the clock intercept), and the zero `G` response forces the column to be actual
(`OrdinaryColReader`). -/
def OrdinaryLink : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.W.Nonempty → L.μ.case = .a → ∀ s t : ℤ, L.μ.IsPhases s t →
    (∀ σ : Fin (landingRows L).card,
      ∀ i, OutsideConstant L s.toNat t.toNat σ i) →
    OrdinaryRowReader L.μ.E L.μ.width L.δ ∧
      OrdinaryColReader L.μ.E L.μ.period.toNat L.μ.width t.toNat L.δ

/-- **`ph:ordinary-zero`, empty reading.** -/
def EmptyLink : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.W = ∅ →
    (∀ σ : Fin (landingRows L).card, ∀ i, OutsideConstant L 0 0 σ i) →
    OrdinaryRowReader L.μ.E L.μ.width L.δ ∧
      OrdinaryColReader L.μ.E L.μ.period.toNat L.μ.width 0 L.δ

/-- **The response identities at a landing** (`ph:finite-block`, `ph:first-response`,
`ph:coface-data`): the finite-block shapes at every landing in context and the response-to-coface
links.  The consumers are `ordinaryZeroReadersCore_of`, `emptyZeroReadersCore_of`,
`mixedZeroReadersCore_of`. -/
structure LandingFirstResponseIdentities : Prop where
  ordinaryShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.W.Nonempty → L.μ.case = .a → ∀ s t : ℤ, L.μ.IsPhases s t →
      ∀ σ, OrdinaryShape L s.toNat t.toNat σ
  emptyShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.W = ∅ → ∀ σ, OrdinaryShape L 0 0 σ
  mixedShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.case = .d → 0 < L.w → ∀ s t : ℤ, L.μ.IsPhases s t →
      ∀ σ, listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s →
        MixedShape L s.toNat t.toNat σ
  mixedColumn : MixedColumnLink
  ordinaryLink : OrdinaryLink
  emptyLink : EmptyLink

end SkewRibbonRecognition
