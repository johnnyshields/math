-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBFiniteO.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBFiniteO.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBFiniteO.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBCurrentO

/-!
# The finite block and the wave currents of the opposite field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block`, `ph:killing` and
`ph:effective-current` for the opposite field `L.anti` (a finer of case `(b)`, coarse factors
unchanged) over the coarse pair `(V†, V'†)`.  Source: `finiteBlock_ordinary_landingB`,
`wholeData_ordinary_landingB`, `fineKilling_ordinary_landingB` (`Completion/CaseBLanding.lean`) and
`landingWaveCurrents_of_first` (`Completion/LineDeckWaveCur.lean`), with the keyed array, its
weights and its first grade taken over the profile pair `(V†, V'†)` instead of `(V, V')`.  The
conclusions of the finite block do not mention the array, so everything downstream of it is the
case-(b) development unchanged.  The phase `v - t` is not used.

* `oppPair_data`: connectedness, spans, Schur equality and non-translation of `(V†, V'†)`.
* `LandingWaveCurrentsO`: the effective current at the keyed array of a profile pair.
* `landingWaveCurrents_of_firstBO`: the current from the first grade of `(V†, V'†)`.
* `finiteBlock_ordinary_landingBO`, `wholeData_ordinary_landingBO`,
  `fineKilling_ordinary_landingBO`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgFO {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

noncomputable local instance fineAlgFO (L : LandingData) :
    Algebra (CoordField (FineCoords L)) (CoordField (LandingCoords L)) := fineAlgebra L

section Opp

/-- The facts about the opposite coarse pair that the array and the first grade read. -/
theorem oppPair_data (L : LandingData) :
    IsConnectedSkew (antitranspose L.V) ∧ IsConnectedSkew (antitranspose L.V') ∧
    (cellProfile (antitranspose L.V)).2.xi 0 = (L.M : ℤ) ∧
    (cellProfile (antitranspose L.V')).2.xi 0 = (L.M : ℤ) ∧
    (cellProfile (antitranspose L.V)).2.schur = (cellProfile (antitranspose L.V')).2.schur ∧
    ∀ t : ℤ × ℤ, (cellProfile (antitranspose L.V')).2.cells ≠
      translate t (cellProfile (antitranspose L.V)).2.cells := by
  have hAV := oppPair_connected L.connV
  have hAV' := oppPair_connected L.connV'
  refine ⟨hAV, hAV', ?_, ?_, ?_, ?_⟩
  · rw [← span_eq_xi_zero hAV, oppPair_span]; rfl
  · rw [← span_eq_xi_zero hAV', oppPair_span, ← L.span_eq]; rfl
  · have := oppPair_schur L.schur_eq
    rwa [cellSchur_of_isConnectedSkew hAV, cellSchur_of_isConnectedSkew hAV'] at this
  · intro t h
    have h1 : cellProfile (cellProfile (antitranspose L.V')).2.cells = cellProfile (antitranspose L.V') := by
      rw [cellProfile_cells]
    have h2 : cellProfile (translate t (cellProfile (antitranspose L.V)).2.cells) =
        cellProfile (antitranspose L.V) := by
      rw [cellProfile_translate_cells]
    rw [h] at h1
    obtain ⟨v, hv⟩ := exists_translate_of_cellProfile_eq hAV hAV' (h2.symm.trans h1)
    exact oppPair_ne L.ne v hv

end Opp

section FiniteO

variable {L : LandingData} {s t : ℕ}

/-- **The effective current on every wave chart of the opposite field**, at the keyed array of a
profile pair `(P, P')`. -/
def LandingWaveCurrentsO (L : LandingData) {n n' : ℕ} (P : Profile n) (P' : Profile n') (s t μ : ℕ) :
    Prop :=
  WaveCurrents (L := L) s t s L.M L.μ.period.toNat L.μ.width (natRows L) (natCols L t)
    (fun j : Fin L.M => j.val + 1) (fun k : Fin L.M => k.val) (landingQ L)
    (fun j k => MvPolynomial.aeval (fun c : RetIdx L => (coordElt (c : LandingCoords L) :
      CoordField (LandingCoords L))) (keyedArrayO L P P' s μ ((j.val + 1 : ℕ) : ℤ) ((k.val : ℕ) : ℤ)))

theorem landingQ_eq_of_hypB {t s r v : ℕ} {B₀ C₀ : Fin (landingRows L).card → ℕ} {Q β τ : ℕ}
    (Hb : EmptyBaselineHypB L t s r v B₀ C₀ Q β τ) : Q = landingQ L := by
  have hN' : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
    MarkedInner.span_compose L.connV L.legal
  have h1 : L.Q = (span L.E : ℤ) - L.w := rfl
  have hMM : (L.M : ℤ) = span L.V := rfl
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hQM : (Q : ℤ) = L.M * r + L.δ := by
    rw [Hb.hQ, h1, hN', ← hMM, hδ, Hb.hr]; ring
  have hrz : (r : ℤ) = ((L.μ.period.toNat : ℕ) : ℤ) := by
    rw [Hb.hr]; exact (Int.toNat_of_nonneg (by have := (period_span L.legal).1; omega)).symm
  have h2 := landingQ_cast (L := L)
  have : (Q : ℤ) = (landingQ L : ℤ) := by rw [hQM, h2, ← hrz]
  exact_mod_cast this


/-- **`LandingWaveCurrents` at the first grade, derived.**  The effective current on every chart
with two formal waves of arbitrary kinds, at the first grade `μ` of the keyed difference. -/
theorem landingWaveCurrents_of_firstBO {t s r v : ℕ} {Q β τ : ℕ}
    (Hb : EmptyBaselineHypB L t s r v (natRows L) (natCols L s) Q β τ)
    (μ : ℕ) (hlow : ∀ g < μ, ∀ j k : ℤ,
      gradeDiff g (cellProfile (antitranspose L.V)).2 (cellProfile (antitranspose L.V')).2 j k = 0) :
    LandingWaveCurrentsO L ((cellProfile (antitranspose L.V)).2) ((cellProfile (antitranspose L.V')).2) t s μ := by
  have hr : r = L.μ.period.toNat := by
    have := Hb.hr; omega
  have hv : v = L.μ.width := by
    have := Hb.hv; omega
  have hQ := landingQ_eq_of_hypB Hb
  subst hr; subst hv; subst hQ
  intro a a' ha haM ha' haM' i i' Ginv hGinv
  have := landing_keyed_current_okBO Hb (inKind L i) (inKind L i')
    ((L.M - a) * L.μ.period.toNat + inPos L i) ((L.M - a') * L.μ.period.toNat + inPos L i')
    (waveOK_of_inputB Hb.o Hb.hph Hb.hW Hb.hc Hb.hr Hb.hv _ _ Hb.hρ Hb.hκ Hb.hlo a haM i)
    (waveOK_of_inputB Hb.o Hb.hph Hb.hW Hb.hc Hb.hr Hb.hv _ _ Hb.hρ Hb.hκ Hb.hlo a' haM' i') μ hlow
    Ginv hGinv
  refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_) this
  exact congrArg (fun x => waveC x * _) (aeval_graft_eval L t _)


/-- **`ph:killing` at the native lists of an ordinary landing.** -/
theorem finiteBlock_ordinary_landingBO (o : OriginalMark L) (hc : L.μ.case = .b)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile (antitranspose L.V)).2 (cellProfile (antitranspose L.V')).2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile (antitranspose L.V)).2 (cellProfile (antitranspose L.V')).2 j k = 0)
    (hcur : LandingWaveCurrentsO L ((cellProfile (antitranspose L.V)).2) ((cellProfile (antitranspose L.V')).2) t s μ) :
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
  obtain ⟨hAV, hAV', hM, hM', hs, hne⟩ := oppPair_data L
  obtain ⟨d, hdT, hd, ha₀, hC1, hC0, hCvan⟩ :=
    keyed_first_gradeO L hM hM' L.span_ge hs hne t μ hμ hfirst
  have nl := natListFactsB' hc hph hW
  have hM3 : (3 : ℕ) ≤ L.M := L.span_ge
  refine landing_finite_blockB o hph hW hc t L.M L.μ.period.toNat L.μ.width hrz.symm.symm rfl
    (natRows L) (natCols L s) nl.hBinj nl.hCinj nl.hρ nl.hκ nl.hlo
    (m := Fin L.M) (fun j => j.val + 1) (fun k => k.val)
    (fun a b h => Fin.ext (by simpa using h)) (fun j => by omega) (fun j => by omega)
    (fun k => by have := k.2; omega) (fun a b h => Fin.ext h) (landingQ L) landingQ_cast
    (retWeight L) (arrayWeightO (cellProfile (antitranspose L.V)).2) ?_ (keyedArrayO L (cellProfile (antitranspose L.V)).2 (cellProfile (antitranspose L.V')).2 t μ)
    (keyedArrayO_weighted L hs t μ)
    (fun j k hj => keyedArrayO_neg L hM hM' t μ j k hj)
    (fun j k hk => keyedArrayO_big L hM hM' t μ j k hk)
    ?_ d hdT hd ha₀ hC1 hC0 hCvan hcur
  · intro a ha b hb h
    simp only [arrayWeightO] at h
    omega
  · intro j k h
    refine keyedArrayO_flags L hM hM' t μ j k ?_
    rcases h with h | h
    · by_contra hn
      push_neg at hn
      obtain ⟨h1, h2, -, -⟩ := hn
      exact h ⟨(j - 1).toNat, by omega⟩ (by simp; omega)
    · by_contra hn
      push_neg at hn
      obtain ⟨-, -, h1, h2⟩ := hn
      exact h ⟨k.toNat, by omega⟩ (by simp; omega)



/-- **The whole data of the opposite case-(b) landing**, from `ph:killing` at the native lists. -/
noncomputable def wholeData_ordinary_landingBO (o : OriginalMark L) (hc : L.μ.case = .b)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile (antitranspose L.V)).2 (cellProfile (antitranspose L.V')).2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile (antitranspose L.V)).2 (cellProfile (antitranspose L.V')).2 j k = 0)
    (hcur : LandingWaveCurrentsO L ((cellProfile (antitranspose L.V)).2) ((cellProfile (antitranspose L.V')).2) t s μ) :
    WholeData L t s L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L s) (landingRows L).card) L.M := by
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have nl := natListFactsB' hc hph hW
  obtain ⟨hBe, hCe⟩ := landing_lists_eqB hc hph hW
  have h := finiteBlock_ordinary_landingBO o hc hph hW μ hμ hfirst hcur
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
theorem fineKilling_ordinary_landingBO (o : OriginalMark L) (hc : L.μ.case = .b)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile (antitranspose L.V)).2 (cellProfile (antitranspose L.V')).2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile (antitranspose L.V)).2 (cellProfile (antitranspose L.V')).2 j k = 0)
    (hcur : LandingWaveCurrentsO L ((cellProfile (antitranspose L.V)).2) ((cellProfile (antitranspose L.V')).2) t s μ) :
    FineKilling L t s L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L s) (landingRows L).card) := by
  obtain ⟨hBe, hCe⟩ := landing_lists_eqB hc hph hW
  have h := finiteBlock_ordinary_landingBO o hc hph hW μ hμ hfirst hcur
  rw [hBe, hCe] at h
  exact ⟨fun i j => h.2.2.1 i j, fun i j k => h.2.2.2.1 i j k⟩


end FiniteO

end SkewRibbonRecognition.Comparison
