-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ZeroReaderProofs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ZeroReaderProofs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ZeroReaderProofs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ResponseCoface
import SkewRibbonRecognition.Completion.ZeroReaders

/-!
# The three zero readers from the response identities

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:mixed-native` and
`ph:zero-matrix` at the landing.

A vanishing first matrix (`¬ landingAct L`) gives, at the phases of the finer and the column of the
contact, a vanishing matrix at those phases; with the finite-block shape of
`LandingFirstResponseIdentities` every response entry is then independent of the outside
coordinates (`outsideConstant_of_zero_ordinary`, `outsideConstant_of_zero_mixedG`).  The mixed row
reader is the one-period vanishing of the numerator response against the support of the wave-free
chart (`landing_base_hsupp_lists`), which holds at every actual row; the mixed column equations and
the ordinary and empty readers are read from the response-to-coface links.

* `ordinaryZeroReadersCore_of`, `emptyZeroReadersCore_of`, `mixedZeroReadersCore_of`: the three
  hypothesis-Props of `LandingMates`, from `LandingFirstResponseIdentities`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

private theorem not_isMixed_of_case_a {c : AttachCase} (h : c = .a) : ¬ c.IsMixed := by
  rintro (h' | h') <;> rw [h] at h' <;> exact absurd h' (by decide)

/-- **`ph:ordinary-zero`, the readers at an ordinary finer**, from the response identities. -/
theorem ordinaryZeroReadersCore_of (h : LandingFirstResponseIdentities) :
    OrdinaryZeroReadersCore := by
  intro n F H χ ψ L s t hc hW hca hph hact
  have hph' : L.μ.HasPhases s t := Or.inr ⟨hW, hph⟩
  refine h.ordinaryLink n F H χ ψ L hc hW hca s t hph ?_
  intro σ i
  refine outsideConstant_of_zero_ordinary (h.ordinaryShape n F H χ ψ L hc hW hca s t hph σ) ?_ i
  intro j k
  by_contra hne
  apply hact
  refine ⟨s, t, hph', ?_⟩
  rw [if_neg (not_isMixed_of_case_a hca)]
  exact ⟨σ, j, k, hne⟩

/-- **`ph:ordinary-zero`, the readers at an empty finer**, from the response identities. -/
theorem emptyZeroReadersCore_of (h : LandingFirstResponseIdentities) :
    EmptyZeroReadersCore := by
  intro n F H χ ψ L hc hW hact
  have hca : L.μ.case = .a := MarkedInner.IsLegalEmpty.case_a ⟨L.legal, hW⟩
  have hph' : L.μ.HasPhases 0 0 := Or.inl ⟨hW, rfl, rfl⟩
  refine h.emptyLink n F H χ ψ L hc hW ?_
  intro σ i
  refine outsideConstant_of_zero_ordinary (h.emptyShape n F H χ ψ L hc hW σ) ?_ i
  intro j k
  by_contra hne
  apply hact
  refine ⟨0, 0, hph', ?_⟩
  rw [if_neg (not_isMixed_of_case_a hca)]
  exact ⟨σ, j, k, hne⟩

/-- **`ph:mixed-native`, `ph:zero-matrix`, at a mixed finer**, from the response identities. -/
theorem mixedZeroReadersCore_of (h : LandingFirstResponseIdentities) :
    MixedZeroReadersCore := by
  intro n F H χ ψ L hc hcd hw hact
  have hWne : L.μ.W.Nonempty := by
    by_contra hne
    have hW : L.μ.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have h1 := MarkedInner.IsLegalEmpty.case_a ⟨L.legal, hW⟩
    rw [hcd] at h1; exact absurd h1 (by decide)
  obtain ⟨s, t, hph⟩ := (show L.μ.IsLegalNonempty from ⟨L.legal, hWne⟩).exists_phases
  have hph' : L.μ.HasPhases s t := Or.inr ⟨hWne, hph⟩
  obtain ⟨σ, hσ⟩ := exists_contact_column hcd hph'
  have hsh := h.mixedShape n F H χ ψ L hc hcd hw s t hph σ hσ
  have hz : ∀ j k : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inr j) (.inr k)
        = 0 := by
    intro j k
    by_contra hne
    apply hact
    refine ⟨s, t, hph', ?_⟩
    rw [if_pos (show L.μ.case.IsMixed from Or.inr hcd)]
    exact ⟨σ, hσ, j, k, hne⟩
  refine ⟨s, t, hph, ⟨CoordField (LandingCoords L), inferInstance,
    ellResp (landingBaseAlphabet L s.toNat t.toNat) L.μ.period.toNat
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card) σ,
    landing_base_hsupp_lists hcd hph' hσ, hsh.1⟩, ?_⟩
  intro i hi hv h1 h2
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hiN : i < (span L.μ.E : ℤ) := by omega
  have hmem : i ∈ availableCols L.μ.E L.μ.width := by
    unfold availableCols
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hv, hiN⟩, hi⟩
  exact h.mixedColumn n F H χ ψ L hc hcd hw s t hph σ hσ ⟨i, hmem⟩ h1 h2
    (outsideConstant_of_zero_mixedG hsh hz ⟨i, hmem⟩)

end SkewRibbonRecognition
