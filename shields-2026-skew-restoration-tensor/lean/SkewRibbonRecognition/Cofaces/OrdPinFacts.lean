-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdPinFacts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdPinFacts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdPinFacts.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryLandingFacts

/-!
# The prelude facts of `ordinary_landing_facts`, exported

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block`, `ph:first-response`: at an
ordinary landing with the hypotheses of `ordinary_landing_facts`, the facts its proof derives and
does not export: the whole lists, the fixed-block unit, the input bound, the mates, the finite
block output (`fb.top`, `fb.mid`, `fb.hess`), the skew-symmetry of the first matrix, and the
vanishing of every non-clock partial of the first matrix.

* `OrdLandingBundle`: the bundle.
* `ordinary_landing_bundle`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData} {s t : ℕ}

/-- The facts an ordinary landing carries, in the form the fine-field lemmas consume. -/
structure OrdLandingBundle (L : LandingData) (s t : ℕ) : Prop where
  lists : WholeLists L s (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsOrd L t) (landingRows L).card)
  hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsOrd L t) (landingRows L).card)).det
  hin : ∀ o' : OutIn L, inKind L o' = false → 0 ≤ (inPos L o' : ℤ) - L.δ
  mates : FineMates L s t
  hs : s ∈ lowPPositions L
  fb : FiniteBlockOut L s t L.δ (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsOrd L t) (landingRows L).card) L.M
  skew : ∀ i j, partialField (inFine L j) (fineF L t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 1 i)
    = -partialField (inFine L i) (fineF L t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 1 j)
  hAvan : ∀ c, c ≠ clockCoord L s → ∀ o j,
    partialField c (fineA t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) o j) = 0
  h0 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s L.δ
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsOrd L t) (landingRows L).card) 0 o) = 0
  hb : ∀ o j, partialField (inFine L j) (fineB t L.μ.period.toNat s L.δ
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsOrd L t) (landingRows L).card) o) = 0

theorem ordinary_landing_bundle (o : OriginalMark L) (hc : L.μ.case = .a)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingWaveCurrents L s t μ) : OrdLandingBundle L s t := by
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have nl := natListFacts hc hph
  obtain ⟨hBe, hCe⟩ := landing_lists_eq hc hph
  have h := finiteBlock_ordinary_landing o hc hph μ hμ hfirst hcur
  rw [hBe, hCe] at h
  obtain ⟨hDu₀, -⟩ := ordinary_fixed_units hc hph s L.M L.μ.period.toNat L.μ.width hrz rfl
    (natRows L) (natCols L t) nl.hBinj nl.hCinj nl.hρ nl.hκ nl.hlo
  have hD := isUnit_fine_fixedBlock L s t L.μ.period.toNat hmix _ _ hDu₀
  rw [hBe, hCe] at hD
  have fb := finiteBlockOut_of_conclusion h
  have hs := phase_mem_lowP hc hph
  have hl := landing_wholeLists hc hph
  have hin : ∀ o' : OutIn L, inKind L o' = false → 0 ≤ (inPos L o' : ℤ) - L.δ := by
    intro o' ho'
    have := (outIn_kindInput o hph hc L.M L.μ.period.toNat L.μ.width hrz rfl
      (natRows L) (natCols L t) nl.hρ nl.hκ o').1
    simp only [inKind] at ho'
    exact this
  have hmates := fineMates_of_hasPhases hc hph
  have hmid : ∀ n : ℤ, 2 ≤ n → n ≤ L.M → ∀ i j,
      partialField (inFine L j) (fineF L t L.μ.period.toNat s L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) n i) = 0 := fun n h2 hn i j => by
    rcases hn.lt_or_eq with h' | h'
    · exact fb.mid n h2 h' i j
    · rw [h', fb.top i, map_zero]
  have hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 2 o) = 0 := fun o j =>
    hmid 2 le_rfl (by have := L.span_ge; exact_mod_cast le_trans (by norm_num) this) o j
  have d := wholeData_ordinary_landing o hc hph μ hμ hfirst hcur
  exact ⟨hl, hD, hin, hmates, hs, fb, h.2.2.1, fun c hc' o j =>
    partialField_fineA_of_ne_clock hl hD hin hmates hF2 (fun o j j' => fb.hess o j j') c hc' o j,
    d.h0, d.hb⟩

end SkewRibbonRecognition.Comparison
