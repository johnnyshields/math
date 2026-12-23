-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveCurrentsMix.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveCurrentsMix.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixedWaveCurrentsMix.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.MixedKeyedCurrentOk
import SkewRibbonRecognition.Comparison.MixedWaveOK
import SkewRibbonRecognition.Comparison.LandingMixed4Currents
import SkewRibbonRecognition.Comparison.LandingMixed4Waves
import SkewRibbonRecognition.Comparison.LandingFirstRespBlock
import SkewRibbonRecognition.Completion.LineDeckMixedEntry

/-!
# The effective current on every wave chart of the mixed landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient` (`ph:mixed-whole-gradient`):
the keyed current of the graded two-wave mixed chart (`mixed_landing_keyed_current_ok`), written
with `mixedEntry` in place of the actual compression, gives `MixedWaveCurrents` at the array
`landingEvMix (ΔA^{[μ]})` of the actual mixed point (`ρ ↦ -G'_s`).

* `mixed_entry_eq_actualCompress`: the entry `mixedEntry` of a wave chart is the actual compression.
* `landingMixedWaveCurrents_ev`: `MixedWaveCurrents` at the evaluated difference array.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix SkewGluing Endpoints

section Bridge

variable {L : LandingData}

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgLMW {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

local notation "F" => CoordField (LandingCoords L)

/-- **The entry of the mixed compression is the actual compression.** -/
theorem mixed_entry_eq_actualCompress {K : Type*} [CommRing K] [Algebra ℚ K] {k' : ℕ}
    {m : Type*} [Fintype m] [DecidableEq m] (H G : K⟦X⟧) (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ)
    (σ : Fin k') (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hσ : C₀ σ ≤ v)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hDp : IsUnit (actualFixed H M r v B₀ C₀).det) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M) (Q : ℕ)
    (hnull : ∀ (p : FixIdx M v B₀) (k : m), hEntry H (p.1.1.val * r + B₀ p.1.2) (ky k * r + t) +
      ∑ q : FixIdx M v B₀, actualFixed H M r v B₀ C₀ p q *
        shiftCoeff G (ky k * r) (q.1.1.val * r + C₀ q.1.2) = 0) (j k : m) :
    mixedEntry H G M r v t B₀ C₀ σ jx ky Q j k
      = mixedActualCompress H M r v t B₀ C₀ σ jx ky Q j k := by
  classical
  rw [mixedEntry_eq_mixedCompress H G M r v t B₀ C₀ σ hB hC hσ hlo hDu hDp jx ky hjx Q hnull]
  have hj : jx j < M + 1 := Nat.lt_succ_of_le (hjx j)
  rw [mixedActualCompress, Matrix.of_apply, dif_pos hj]
  set a : FixIdx M v B₀ := ⟨(⟨jx j, hj⟩, σ), Or.inr ((hlo σ).mpr hσ)⟩ with ha
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · have h1 : (mixedCoarseRow (K := K) M v B₀ σ) ⟨jx j, hj⟩ a = 1 := by
      simp [mixedCoarseRow, ha]
    rw [h1, one_mul]
    have e0 : coarseColsFix H M r v t 0 B₀ ky = mixedCoarseCols H M r v t B₀ ky := by
      ext p k; simp [coarseColsFix, mixedCoarseCols]
    have eQ : coarseColsFix H M r v t Q B₀ ky = mixedCoarseColsQ H M r v t B₀ ky Q := rfl
    have eF : raisedFixed H M r v Q B₀ C₀ = mixedFixedQ H M r v B₀ C₀ Q := rfl
    rw [e0, eQ, eF]
  · intro q _ hq
    simp only [mixedCoarseRow, Matrix.of_apply]
    rw [if_neg (fun h => hq (Subtype.ext h)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ a) h


theorem shiftCoeff_map_cc {A : Type*} [CommRing A] (G : (A⟦X⟧)⟦X⟧) (c y : ℕ) :
    PowerSeries.constantCoeff (shiftCoeff G c y) = shiftCoeff (PowerSeries.map PowerSeries.constantCoeff G) c y := by
  unfold shiftCoeff
  split_ifs <;> simp [PowerSeries.coeff_map]

theorem linear_unique {a b a' b' r : ℕ} (hb : b < r) (hb' : b' < r)
    (h : a * r + b = a' * r + b') : a = a' ∧ b = b' := by
  have hb2 : b = b' := by
    have := congrArg (· % r) h
    simpa [Nat.mul_add_mod_of_lt hb, Nat.mul_add_mod_of_lt hb'] using this
  subst hb2
  refine ⟨?_, rfl⟩
  have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) (by omega : a * r = a' * r)
  exact this

/-- The coarse and fixed column values of a mixed landing are distinct. -/
theorem mixed_colVal_injective {k' M r v t : ℕ} (B₀ C₀ : Fin k' → ℕ) (hC : ∀ c, C₀ c < r)
    (ht : t < r) (hCt : ∀ c, C₀ c ≠ t) (hCinj : Function.Injective C₀) :
    Function.Injective (colVal (fun k : Fin M => k.val * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)) := by
  rintro (k | q) (k' | q') h
  · simp only [colVal, Sum.elim_inl] at h
    obtain ⟨h1, -⟩ := linear_unique ht ht h
    exact congrArg Sum.inl (Fin.ext h1)
  · simp only [colVal, Sum.elim_inl, Sum.elim_inr] at h
    exact absurd (linear_unique ht (hC _) h).2.symm (hCt _)
  · simp only [colVal, Sum.elim_inl, Sum.elim_inr] at h
    exact absurd (linear_unique (hC _) ht h).2 (hCt _)
  · simp only [colVal, Sum.elim_inr] at h
    obtain ⟨h1, h2⟩ := linear_unique (hC _) (hC _) h
    exact congrArg Sum.inr (Subtype.ext (Prod.ext (Fin.ext h1) (hCinj h2)))

set_option maxHeartbeats 4000000 in
/-- **`MixedWaveCurrents` at the evaluated difference array of the actual mixed point.**  For the
first grade `μ` of the keyed difference, the effective current on every two-wave chart at the
native lists, with the array `landingEvMix (ΔA^{[μ]})`. -/
theorem landingMixedWaveCurrents_ev (hM : Mates L.E L.w L.Q) (hc : L.μ.case = .d) {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hcurE : CurrentEq L)
    (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) (μ : ℕ)
    (hlow : ∀ g < μ, ∀ j k : ℤ,
      gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0) :
    MixedWaveCurrents L t L.M L.μ.period.toNat L.μ.width (natRows L) (natColsMix L s t) σ
      (fun j : Fin L.M => j.val + 1) (fun k : Fin L.M => k.val) (landingQ L)
      (fun j k => landingEvMix L s (gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2
        ((j.val + 1 : ℕ) : ℤ) ((k.val : ℕ) : ℤ))) := by
  classical
  intro a a' ha haM ha' haM' i i' Ginv hGinv
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hr : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hv : ((L.μ.width : ℕ) : ℤ) = L.μ.width := rfl
  set r := L.μ.period.toNat with hrdef
  set v := L.μ.width with hvdef
  have mf := mixedListFacts (L := L) (s := s) (t := t) hc hph
  have hσ' : natColsMix L s t σ = s := by
    have := mf.hC σ
    rw [hσ] at this
    exact_mod_cast this
  obtain ⟨hB, hC, hCt, -⟩ := mixed_flags_of_lists hc hph hr hv (natRows L) (natColsMix L s t)
    mf.hρ mf.hκ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hvr : v < r := by omega
  have htr : t < r := by omega
  have hQ : ((landingQ L : ℕ) : ℤ) = L.Q := by
    have hN' : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
      MarkedInner.span_compose L.connV L.legal
    have h1 : L.Q = (span L.E : ℤ) - L.w := rfl
    have hMM : (L.M : ℤ) = span L.V := rfl
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    rw [landingQ_cast, h1, hN', ← hMM, hδ, hr]; ring
  set e := (L.M - a) * r + inPos L i with he
  set e' := (L.M - a') * r + inPos L i' with he'
  have hok := mixedWaveOK_of_input hM hph hc hr hv (natRows L) (natColsMix L s t) mf.hρ mf.hκ
    mf.hlo a haM i
  have hok' := mixedWaveOK_of_input hM hph hc hr hv (natRows L) (natColsMix L s t) mf.hρ mf.hκ
    mf.hlo a' haM' i'
  have h := mixed_landing_keyed_current_ok hc hph hr hv (natRows L) (natColsMix L s t) σ hσ'
    mf.hBinj mf.hCinj mf.hρ mf.hκ mf.hlo hcurE (landingQ L) hQ (inKind L i) (inKind L i') e e'
    hok hok' μ hlow Ginv hGinv
  -- the premises of the bridge
  set κ := inKind L i
  set κ' := inKind L i'
  set G := waveGK ((baseGPoly L (landingX L) t : Polynomial F) : F⟦X⟧) κ κ' e e' with hGdef
  set P := wavePK ((landingNeutralP L : Polynomial F) : F⟦X⟧) κ κ' e e' with hPdef
  have hmapGinv := map_waveEv_GKinv ((baseGPoly L (landingX L) t : Polynomial F) : F⟦X⟧)
    (mixedGinv L t) (mixedGinv_mul t) κ κ' e e' Ginv hGinv
  have hφ : PowerSeries.map waveEv (P * Ginv) = mixedNeutralH L t := by
    rw [map_mul, map_waveEv_wavePK, hmapGinv]; rfl
  obtain ⟨hDu₀, hD₀⟩ := mixed_fixed_units hc hph L.M r v hr hv (natRows L) (natColsMix L s t)
    mf.hBinj mf.hCinj mf.hρ mf.hκ mf.hlo
  have hDu := isUnit_fixedBlock_wave (P * Ginv) r (fun b => ((natRows L b : ℕ) : ℤ))
    (fun c => ((natColsMix L s t c : ℕ) : ℤ)) (by rw [hφ]; exact hDu₀)
  have hD := isUnit_actualFixed_wave (P * Ginv) L.M r v (natRows L) (natColsMix L s t)
    (by rw [hφ]; exact hD₀)
  have hGH : G * (P * Ginv) = P := by
    rw [mul_left_comm, mul_comm G Ginv, hGinv, mul_one]
  have hinj := mixed_colVal_injective (M := L.M) (v := v) (t := t) (r := r) (natRows L)
    (natColsMix L s t) hC htr hCt mf.hCinj
  have hG0 := map_constantCoeff_mEpsG (L := L) L.M r s t κ κ' e e'
  have hP0 := map_constantCoeff_mEpsP (L := L) κ κ' e e'
  have hnull : ∀ (p : FixIdx L.M v (natRows L)) (k : Fin L.M),
      hEntry (P * Ginv) (p.1.1.val * r + natRows L p.1.2) (k.val * r + t) +
      ∑ q : FixIdx L.M v (natRows L), actualFixed (P * Ginv) L.M r v (natRows L)
        (natColsMix L s t) p q *
        shiftCoeff G (k.val * r) (q.1.1.val * r + natColsMix L s t q.1.2) = 0 := by
    intro p k
    have hcoarse : ∀ k' : Fin L.M,
        shiftCoeff G (k.val * r) (k'.val * r + t) = if k' = k then 1 else 0 := by
      intro k'
      have h3 := congrArg PowerSeries.constantCoeff (mEpsG_hcoarse hc hph hr hv (natRows L)
        (natColsMix L s t) mf.hρ mf.hκ κ κ' e e' hok hok' (fun k : Fin L.M => k.val)
        Fin.val_injective k k')
      rw [shiftCoeff_map_cc, hG0] at h3
      split_ifs at h3 ⊢ <;> simpa using h3
    have hY : ∀ m', k.val * r + m' ≤ p.1.1.val * r + natRows L p.1.2 →
        PowerSeries.coeff m' G ≠ 0 →
        ∃ z, colVal (fun k' : Fin L.M => k'.val * r + t)
          (fun q : FixIdx L.M v (natRows L) => q.1.1.val * r + natColsMix L s t q.1.2) z
            = k.val * r + m' := by
      intro m' hle hne
      refine mEpsG_hY hc hph hr hv (natRows L) (natColsMix L s t) mf.hρ mf.hκ mf.hlo σ hσ'
        κ κ' e e' hok hok' (fun k : Fin L.M => k.val) (fun k => k.isLt) k m' ?_
        (le_trans hle (fix_row_le L.M r v (natRows L) hB p))
      intro h0
      apply hne
      rw [hGdef, ← hG0, PowerSeries.coeff_map, h0, map_zero]
    have hfix : k.val * r ≤ p.1.1.val * r + natRows L p.1.2 →
        PowerSeries.coeff (p.1.1.val * r + natRows L p.1.2 - k.val * r) P = 0 := by
      intro hq
      rw [hPdef, ← hP0, PowerSeries.coeff_map, mEpsP_hfix hc hph hr hv (natRows L)
        (natColsMix L s t) mf.hρ mf.hκ κ κ' e e' hok hok' (fun k : Fin L.M => k.val) k p hq,
        map_zero]
    have hsum := sum_columns_shift G (P * Ginv) (fun k' : Fin L.M => k'.val * r + t)
      (fun q : FixIdx L.M v (natRows L) => q.1.1.val * r + natColsMix L s t q.1.2) hinj
      (k.val * r) (p.1.1.val * r + natRows L p.1.2) k hcoarse hY
    rw [hGH] at hsum
    by_cases hle : k.val * r ≤ p.1.1.val * r + natRows L p.1.2
    · rw [if_pos hle, hfix hle] at hsum; exact hsum
    · rw [if_neg hle] at hsum; exact hsum
  refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_) h
  rw [mixed_entry_eq_actualCompress (P * Ginv) G L.M r v t (natRows L) (natColsMix L s t) σ hB hC
    (by rw [hσ']; omega) mf.hlo hDu hD (fun j : Fin L.M => j.val + 1) (fun k : Fin L.M => k.val)
    (fun j => j.isLt) (landingQ L) hnull j k]

end Bridge

end SkewRibbonRecognition.Comparison
