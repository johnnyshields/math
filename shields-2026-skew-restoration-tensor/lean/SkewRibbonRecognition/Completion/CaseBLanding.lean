-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBLanding.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBLanding.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBLanding.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBMates
import SkewRibbonRecognition.Comparison.LandingFirstRespBlock

/-!
# The whole data of a case-(b) landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block`, `ph:killing`.  Source:
`finiteBlock_ordinary_landing`, `landing_lists_eq`, `landing_wholeLists`, `phase_mem_lowP`,
`wholeData_ordinary_landing` and `fineKilling_ordinary_landing` of
`Comparison/LandingFirstRespBlock.lean`, with the case-(a) phase pair `(s, t)` read as `(t, s)` of
the case-(b) phases.  The effective current is `LandingWaveCurrents L t s μ`, the keyed array that
of `keyedArray L t μ`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints
attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgB1 {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

noncomputable local instance fineAlgB1 (L : LandingData) :
    Algebra (CoordField (FineCoords L)) (CoordField (LandingCoords L)) := fineAlgebra L

section LandingB

variable {L : LandingData} {s t : ℕ}

theorem natListFactsB' (hc : L.μ.case = .b) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hW : L.μ.W.Nonempty) : NatListFacts L t s := by
  have h := natListFactsB hc hph hW
  exact ⟨h.hB, h.hC, h.hBinj, h.hCinj, h.hρ, h.hκ, h.hBset, h.hCset, h.hlo⟩

theorem phase_mem_lowPB (hc : L.μ.case = .b) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hW : L.μ.W.Nonempty) : t ∈ lowPPositions L := by
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinaryB_phases L.legal hc hph hW
  obtain ⟨-, hXt, -, -⟩ := ordinaryB_slots L.legal hc hph hW
  simp only [lowPPositions, Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, fun h => ?_⟩
  have := ((mem_betaX_iff_Xw L.legal.1.1 _).mp h).2.2
  omega

/-- **`ph:killing` at the native lists of an ordinary landing.** -/
theorem finiteBlock_ordinary_landingB (o : OriginalMark L) (hc : L.μ.case = .b)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingWaveCurrents L t s μ) :
    (∀ i, fineF L s L.μ.period.toNat t L.δ (fun b => (natRows L b : ℤ))
      (fun c => (natCols L s c : ℤ)) L.M i = 0) ∧
    (∀ n : ℤ, 2 ≤ n → n < L.M → ∀ i j, partialField (inFine L j)
      (fineF L s L.μ.period.toNat t L.δ (fun b => (natRows L b : ℤ))
        (fun c => (natCols L s c : ℤ)) n i) = 0) ∧
    (∀ i j, partialField (inFine L j)
        (fineF L s L.μ.period.toNat t L.δ (fun b => (natRows L b : ℤ))
          (fun c => (natCols L s c : ℤ)) 1 i)
      = -partialField (inFine L i)
        (fineF L s L.μ.period.toNat t L.δ (fun b => (natRows L b : ℤ))
          (fun c => (natCols L s c : ℤ)) 1 j)) ∧
    (∀ i j k, partialField (inFine L k) (partialField (inFine L j)
      (fineF L s L.μ.period.toNat t L.δ (fun b => (natRows L b : ℤ))
        (fun c => (natCols L s c : ℤ)) 1 i)) = 0) ∧
    (∀ i k, partialField (inFine L k)
      (fineF L s L.μ.period.toNat t L.δ (fun b => (natRows L b : ℤ))
          (fun c => (natCols L s c : ℤ)) 1 i -
        ∑ j, partialField (inFine L j)
          (fineF L s L.μ.period.toNat t L.δ (fun b => (natRows L b : ℤ))
            (fun c => (natCols L s c : ℤ)) 1 i) * coordElt (inFine L j)) = 0) := by
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨d, hdT, hd, ha₀, hC1, hC0, hCvan⟩ := keyed_first_grade L t μ hμ hfirst
  have nl := natListFactsB' hc hph hW
  have hM3 : (3 : ℕ) ≤ L.M := L.span_ge
  refine landing_finite_blockB o hph hW hc t L.M L.μ.period.toNat L.μ.width hrz.symm.symm rfl
    (natRows L) (natCols L s) nl.hBinj nl.hCinj nl.hρ nl.hκ nl.hlo
    (m := Fin L.M) (fun j => j.val + 1) (fun k => k.val)
    (fun a b h => Fin.ext (by simpa using h)) (fun j => by omega) (fun j => by omega)
    (fun k => by have := k.2; omega) (fun a b h => Fin.ext h) (landingQ L) landingQ_cast
    (retWeight L) (arrayWeight L) ?_ (keyedArray L t μ) (keyedArray_weighted L t μ)
    (fun j k hj => keyedArray_neg L t μ j k hj) (fun j k hk => keyedArray_big L t μ j k hk)
    ?_ d hdT hd ha₀ hC1 hC0 hCvan hcur
  · intro a ha b hb h
    simp only [arrayWeight] at h
    omega
  · intro j k h
    refine keyedArray_flags L t μ j k ?_
    rcases h with h | h
    · by_contra hn
      push_neg at hn
      obtain ⟨h1, h2, -, -⟩ := hn
      exact h ⟨(j - 1).toNat, by omega⟩ (by simp; omega)
    · by_contra hn
      push_neg at hn
      obtain ⟨-, -, h1, h2⟩ := hn
      exact h ⟨k.toNat, by omega⟩ (by simp; omega)


/-- The native lists of an ordinary landing, in the form `listOf` consumed by `WholeData`. -/
theorem landing_lists_eqB (hc : L.μ.case = .b) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty) :
    (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card ∧
      (fun c => ((natCols L s c : ℕ) : ℤ)) = listOf (landingColsOrd L s) (landingRows L).card :=
  ⟨funext (natListFactsB' hc hph hW).hB, funext (natListFactsB' hc hph hW).hC⟩

theorem landing_wholeListsB (hc : L.μ.case = .b) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty) :
    WholeLists L t (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L s) (landingRows L).card) := by
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have nl := natListFactsB' hc hph hW
  obtain ⟨hB, hC, -, -, -, -, -, -, -⟩ := ordinaryB_flags_of_lists L.legal hc hph hW hrz
    (v := L.μ.width) rfl (natRows L) (natCols L s) nl.hρ nl.hκ
  obtain ⟨hsb1, hsb2, hsb3, hsb4⟩ := ordinaryB_phases L.legal hc hph hW
  have hsw : t ≤ L.μ.width := by omega
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  refine ⟨fun b => ?_, fun b => ?_, fun c => ?_, fun c => ?_, ?_⟩
  · rw [← nl.hB]; exact_mod_cast hB b
  · rw [← nl.hB]; exact Int.natCast_nonneg _
  · rw [← nl.hC]; exact Int.natCast_nonneg _
  · rw [← nl.hC]; exact_mod_cast hC c
  · omega


/-- **The whole data of a case-(a) landing**, from `ph:killing` at the native lists. -/
noncomputable def wholeData_ordinary_landingB (o : OriginalMark L) (hc : L.μ.case = .b)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingWaveCurrents L t s μ) :
    WholeData L t s L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L s) (landingRows L).card) L.M := by
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have nl := natListFactsB' hc hph hW
  obtain ⟨hBe, hCe⟩ := landing_lists_eqB hc hph hW
  have h := finiteBlock_ordinary_landingB o hc hph hW μ hμ hfirst hcur
  rw [hBe, hCe] at h
  obtain ⟨hDu₀, -⟩ := ordinaryB_fixed_units hc hph hW t L.M L.μ.period.toNat L.μ.width hrz rfl
    (natRows L) (natCols L s) nl.hBinj nl.hCinj nl.hρ nl.hκ nl.hlo
  have hD := isUnit_fine_fixedBlock L t s L.μ.period.toNat hmix _ _ hDu₀
  rw [hBe, hCe] at hD
  have fb := finiteBlockOut_of_conclusion h
  have hs := phase_mem_lowPB hc hph hW
  have hr : L.μ.period.toNat ≠ 0 := by omega
  have hl := landing_wholeListsB hc hph hW
  have hin : ∀ o', inKind L o' = false → 0 ≤ (inPos L o' : ℤ) - L.δ := by
    intro o' ho'
    have := (outIn_kindInputB o hph hW hc L.M L.μ.period.toNat L.μ.width hrz rfl
      (natRows L) (natCols L s) nl.hρ nl.hκ o').1
    simp only [inKind] at ho'
    exact this
  have hlo : ∀ b, (listOf (landingRows L) (landingRows L).card b) ≤ (L.μ.width : ℤ) ↔
      (listOf (landingColsOrd L s) (landingRows L).card b) ≤ (L.μ.width : ℤ) := by
    intro b
    rw [← hBe, ← hCe]
    change ((natRows L b : ℕ) : ℤ) ≤ (L.μ.width : ℤ) ↔ ((natCols L s b : ℕ) : ℤ) ≤ (L.μ.width : ℤ)
    exact_mod_cast nl.hlo b
  have hmates := fineMates_of_ordinaryB hc hW hph
  have hmid : ∀ n : ℤ, 2 ≤ n → n ≤ L.M → ∀ i j,
      partialField (inFine L j) (fineF L s L.μ.period.toNat t L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L s) (landingRows L).card) n i) = 0 := fun n h2 hn i j => by
    rcases hn.lt_or_eq with h' | h'
    · exact fb.mid n h2 h' i j
    · rw [h', fb.top i, map_zero]
  have hF2 : ∀ o j, partialField (inFine L j) (fineF L s L.μ.period.toNat t L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L s) (landingRows L).card) 2 o) = 0 := fun o j =>
    hmid 2 le_rfl (by have := L.span_ge; exact_mod_cast le_trans (by norm_num) this) o j
  obtain ⟨hsb1, hsb2, hsb3, hsb4⟩ := ordinaryB_phases L.legal hc hph hW
  have hsw : t ≤ L.μ.width := by omega
  exact
  { hmix := hmix
    hs := hs
    hr := hr
    lists := hl
    hD := hD
    hin := hin
    coh := coherentForm_of_clock_only hs hD (fun c hc' o j =>
      partialField_fineA_of_ne_clock hl hD hin hmates hF2
        (fun o j j' => fb.hess o j j') c hc' o j)
    h0 := fun o j => by
      exact der_coeffZ_zero_kindF (partialField (inFine L j)) L.μ.period.toNat
        (fun m hm => alphabet_neg _ hm) (Int.natCast_nonneg _)
        (fun m hm => partialField_alphabet_outside j m hm) hlo (by omega) hl.hC hD _ L.δ _
        (fun hk => hin o (by simpa using hk))
    hmid := fun m hm2 hmM o j => hmid (m : ℤ) (by exact_mod_cast hm2) (by exact_mod_cast hmM) o j
    hb := fun o j => by
      unfold fineB
      exact fb.affine o j }

/-- The skew symmetry and outside constancy of the fine first matrix at an ordinary landing. -/
theorem fineKilling_ordinary_landingB (o : OriginalMark L) (hc : L.μ.case = .b)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingWaveCurrents L t s μ) :
    FineKilling L t s L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L s) (landingRows L).card) := by
  obtain ⟨hBe, hCe⟩ := landing_lists_eqB hc hph hW
  have h := finiteBlock_ordinary_landingB o hc hph hW μ hμ hfirst hcur
  rw [hBe, hCe] at h
  exact ⟨fun i j => h.2.2.1 i j, fun i j k => h.2.2.2.1 i j k⟩

end LandingB

end SkewRibbonRecognition.Comparison
