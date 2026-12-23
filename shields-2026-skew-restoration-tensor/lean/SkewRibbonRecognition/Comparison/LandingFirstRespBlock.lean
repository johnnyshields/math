-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingFirstRespBlock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingFirstRespBlock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingFirstRespBlock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingFirstRespArray
import SkewRibbonRecognition.Comparison.LandingFiniteBlock
import SkewRibbonRecognition.Comparison.OrdinaryPoint
import SkewRibbonRecognition.Comparison.LandingCurrents
import SkewRibbonRecognition.Comparison.LandingStageC2Whole
import SkewRibbonRecognition.Boundary.ZeroPort

/-!
# The finite block at a concrete ordinary landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block`, `ph:killing`: the
conclusions of `landing_finite_block` at the native lists of an ordinary landing, the keyed
coarse array `keyedArray` at the first nonzero grade of the adjugate difference, and the distance
`d` of `ph:first-grade`.  The one input that is not derived is the effective current on every wave
chart (`LandingWaveCurrents`).

* `LandingWaveCurrents`: the effective current on every wave chart, at the keyed array.
* `finiteBlock_ordinary_landing`: the five conclusions of `ph:killing` at the native lists.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

attribute [local instance] Classical.propDecidable

/-- The algebra structure the coordinate field is written against. -/
noncomputable local instance (priority := 2000) oreAlg8 {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

/-- The chart field as an algebra over the fine field. -/
noncomputable local instance fineAlg8 (L : LandingData) :
    Algebra (CoordField (FineCoords L)) (CoordField (LandingCoords L)) := fineAlgebra L

variable {L : LandingData} {s t : ℕ}

/-- The size of the raising weight, `Q = M r + δ`, as a natural number. -/
noncomputable def landingQ (L : LandingData) : ℕ := (L.M * L.μ.period.toNat + L.δ).toNat

/-- **The effective current on every wave chart of the landing**, at the keyed array of the grade
`μ`: the one input of `ph:finite-block` that is not derived. -/
def LandingWaveCurrents (L : LandingData) (s t μ : ℕ) : Prop :=
  WaveCurrents (L := L) s t s L.M L.μ.period.toNat L.μ.width (natRows L) (natCols L t)
    (fun j : Fin L.M => j.val + 1) (fun k : Fin L.M => k.val) (landingQ L)
    (fun j k => MvPolynomial.aeval (fun c : RetIdx L => (coordElt (c : LandingCoords L) :
      CoordField (LandingCoords L))) (keyedArray L s μ ((j.val + 1 : ℕ) : ℤ) ((k.val : ℕ) : ℤ)))

theorem landingQ_cast : ((landingQ L : ℕ) : ℤ) = (L.M : ℤ) * (L.μ.period.toNat : ℕ) + L.δ := by
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hw := L.w_lt
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have h3 : (3 : ℤ) ≤ L.M := by exact_mod_cast L.span_ge
  unfold landingQ
  rw [Int.toNat_of_nonneg]
  rw [hrz]
  nlinarith

/-- **`ph:killing` at the native lists of an ordinary landing.** -/
theorem finiteBlock_ordinary_landing (o : OriginalMark L) (hc : L.μ.case = .a)
    (hph : L.μ.HasPhases s t) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingWaveCurrents L s t μ) :
    (∀ i, fineF L t L.μ.period.toNat s L.δ (fun b => (natRows L b : ℤ))
      (fun c => (natCols L t c : ℤ)) L.M i = 0) ∧
    (∀ n : ℤ, 2 ≤ n → n < L.M → ∀ i j, partialField (inFine L j)
      (fineF L t L.μ.period.toNat s L.δ (fun b => (natRows L b : ℤ))
        (fun c => (natCols L t c : ℤ)) n i) = 0) ∧
    (∀ i j, partialField (inFine L j)
        (fineF L t L.μ.period.toNat s L.δ (fun b => (natRows L b : ℤ))
          (fun c => (natCols L t c : ℤ)) 1 i)
      = -partialField (inFine L i)
        (fineF L t L.μ.period.toNat s L.δ (fun b => (natRows L b : ℤ))
          (fun c => (natCols L t c : ℤ)) 1 j)) ∧
    (∀ i j k, partialField (inFine L k) (partialField (inFine L j)
      (fineF L t L.μ.period.toNat s L.δ (fun b => (natRows L b : ℤ))
        (fun c => (natCols L t c : ℤ)) 1 i)) = 0) ∧
    (∀ i k, partialField (inFine L k)
      (fineF L t L.μ.period.toNat s L.δ (fun b => (natRows L b : ℤ))
          (fun c => (natCols L t c : ℤ)) 1 i -
        ∑ j, partialField (inFine L j)
          (fineF L t L.μ.period.toNat s L.δ (fun b => (natRows L b : ℤ))
            (fun c => (natCols L t c : ℤ)) 1 i) * coordElt (inFine L j)) = 0) := by
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨d, hdT, hd, ha₀, hC1, hC0, hCvan⟩ := keyed_first_grade L s μ hμ hfirst
  have nl := natListFacts hc hph
  have hM3 : (3 : ℕ) ≤ L.M := L.span_ge
  refine landing_finite_block o hph hc s L.M L.μ.period.toNat L.μ.width hrz.symm.symm rfl
    (natRows L) (natCols L t) nl.hBinj nl.hCinj nl.hρ nl.hκ nl.hlo
    (m := Fin L.M) (fun j => j.val + 1) (fun k => k.val)
    (fun a b h => Fin.ext (by simpa using h)) (fun j => by omega) (fun j => by omega)
    (fun k => by have := k.2; omega) (fun a b h => Fin.ext h) (landingQ L) landingQ_cast
    (retWeight L) (arrayWeight L) ?_ (keyedArray L s μ) (keyedArray_weighted L s μ)
    (fun j k hj => keyedArray_neg L s μ j k hj) (fun j k hk => keyedArray_big L s μ j k hk)
    ?_ d hdT hd ha₀ hC1 hC0 hCvan hcur
  · intro a ha b hb h
    simp only [arrayWeight] at h
    omega
  · intro j k h
    refine keyedArray_flags L s μ j k ?_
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
theorem landing_lists_eq (hc : L.μ.case = .a) (hph : L.μ.HasPhases s t) :
    (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card ∧
      (fun c => ((natCols L t c : ℕ) : ℤ)) = listOf (landingColsOrd L t) (landingRows L).card :=
  ⟨funext (natListFacts hc hph).hB, funext (natListFacts hc hph).hC⟩

theorem landing_wholeLists (hc : L.μ.case = .a) (hph : L.μ.HasPhases s t) :
    WholeLists L s (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) := by
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have nl := natListFacts hc hph
  obtain ⟨hB, hC, -, -, -, -, -, -, -⟩ := ordinary_flags_of_lists L.legal hph hc hrz
    (v := L.μ.width) rfl (natRows L) (natCols L t) nl.hρ nl.hκ
  obtain ⟨-, hsw, -, -⟩ := hasPhases_bounds hph
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  refine ⟨fun b => ?_, fun b => ?_, fun c => ?_, fun c => ?_, ?_⟩
  · rw [← nl.hB]; exact_mod_cast hB b
  · rw [← nl.hB]; exact Int.natCast_nonneg _
  · rw [← nl.hC]; exact Int.natCast_nonneg _
  · rw [← nl.hC]; exact_mod_cast hC c
  · omega

/-- The fine mates of a case-(a) finer.  At an empty finer the width is `0`, so the only low
position is the returned one and no mate is owed. -/
theorem fineMates_of_hasPhases (hc : L.μ.case = .a) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) :
    FineMates L s t := by
  rcases hph with ⟨hW, hs0, ht0⟩ | ⟨hW, hphi⟩
  · have hw : L.μ.width = 0 := SkewRibbonRecognition.width_zero_of_empty hW
    have hs : s = 0 := by exact_mod_cast hs0
    have ht : t = 0 := by exact_mod_cast ht0
    refine ⟨fun k hk hks => ?_, fun k hk => ?_⟩
    · simp only [lowPPositions, Finset.mem_filter, Finset.mem_range] at hk
      exact absurd (by omega) hks
    · simp only [lowGPositions, Finset.mem_filter, Finset.mem_range] at hk
      exact absurd (by omega) hk.2.1
  · exact fineMates_of_ordinary hc hW hphi

theorem phase_mem_lowP (hc : L.μ.case = .a) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) :
    s ∈ lowPPositions L := by
  obtain ⟨-, hsw, -, -⟩ := hasPhases_bounds hph
  simp only [lowPPositions, Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, ?_⟩
  rcases hph with ⟨hW, hs0, ht0⟩ | ⟨hW, hphi⟩
  · have hs : (s : ℤ) = 0 := hs0
    rw [hs]
    intro h
    have := ((mem_betaX_iff_Xw L.legal.1.1 _).mp h).1
    omega
  · exact ordinary_s_not_mem_betaX L.legal (Or.inr ⟨hW, hphi⟩) hc

/-- **The whole data of a case-(a) landing**, from `ph:killing` at the native lists. -/
noncomputable def wholeData_ordinary_landing (o : OriginalMark L) (hc : L.μ.case = .a)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingWaveCurrents L s t μ) :
    WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M := by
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
  have hr : L.μ.period.toNat ≠ 0 := by omega
  have hl := landing_wholeLists hc hph
  have hin : ∀ o', inKind L o' = false → 0 ≤ (inPos L o' : ℤ) - L.δ := by
    intro o' ho'
    have := (outIn_kindInput o hph hc L.M L.μ.period.toNat L.μ.width hrz rfl
      (natRows L) (natCols L t) nl.hρ nl.hκ o').1
    simp only [inKind] at ho'
    exact this
  have hlo : ∀ b, (listOf (landingRows L) (landingRows L).card b) ≤ (L.μ.width : ℤ) ↔
      (listOf (landingColsOrd L t) (landingRows L).card b) ≤ (L.μ.width : ℤ) := by
    intro b
    rw [← hBe, ← hCe]
    change ((natRows L b : ℕ) : ℤ) ≤ (L.μ.width : ℤ) ↔ ((natCols L t b : ℕ) : ℤ) ≤ (L.μ.width : ℤ)
    exact_mod_cast nl.hlo b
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
  obtain ⟨-, hsw, -, -⟩ := hasPhases_bounds hph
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
theorem fineKilling_ordinary_landing (o : OriginalMark L) (hc : L.μ.case = .a)
    (hph : L.μ.HasPhases s t) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingWaveCurrents L s t μ) :
    FineKilling L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) := by
  obtain ⟨hBe, hCe⟩ := landing_lists_eq hc hph
  have h := finiteBlock_ordinary_landing o hc hph μ hμ hfirst hcur
  rw [hBe, hCe] at h
  exact ⟨fun i j => h.2.2.1 i j, fun i j k => h.2.2.2.1 i j k⟩

end SkewRibbonRecognition.Comparison
