-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/FullImage.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/FullImage.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/FullImage.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.FreshPrimitive
import SkewRibbonPeriod.Aligned.WeightFactor
import SkewRibbonPeriod.Aligned.InvolutionWeight
import SkewRibbonPeriod.Aligned.FullImageMixed2
import SkewRibbonPeriod.Reduction.RibbonNatives
import SkewMarkedFactor.WeightedHomogeneity

/-!
# The full image proposition

Formalizes `shields-2026-skew-ribbon-period.tex`, "Aligned reconstruction before minimality"
(`app:aligned`), `prop:full-image`.

The three compatible pairings of operator types are treated separately: an ordinary source with an
ordinary fine mark (`ratio_identity`), a mixed source with a mixed fine mark, and a mixed source
with an ordinary fine mark (through the read map, which composes the fine row map with the
involution in the vertical case).  An ordinary source with a mixed fine mark is the incompatible
alternative, and it is excluded outright (`ordinary_source_mixed_fine_false`), so
`full_image_data` gives the second alternative unconditionally.  Each pairing gives a terminal
ratio identity `x Φ(T_{M-1}) = r s_E Φ(T_M)` with a weighted-homogeneous coarse word `T_{M-1}`;
reducing `T_{M-1}/T_M = P/G`, `full_image_of_ratio` and primitive rescaling finish.

Sorry-free.

**Differs from the paper's route.**  The mixed source is read in its case-`(d)` form `ω.dForm`
rather than by rotating the whole chart, and the vertical ordinary fine mark is handled by carrying
the reduced pair through the involution rather than by antitransposing `H`.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

/-- The generator span of a polynomial of degree one in `h_R` and free above it. -/
theorem genSpan_eq_of_top {P : Lambda} {R : ℕ+} (h1 : degreeOf R P = 1)
    (hab : ∀ j, R < j → degreeOf j P = 0) : genSpan P = R := by
  apply le_antisymm
  · refine genSpan_le fun k hk => ?_
    by_contra hlt
    have := hab k (by exact_mod_cast (not_le.1 hlt))
    exact (mem_vars_iff_degreeOf_ne_zero.1 hk) this
  · exact le_genSpan (mem_vars_iff_degreeOf_ne_zero.2 (by omega))

/-- The top pivot of a connected inner of span `R q + u`. -/
theorem source_top {η : MarkedInner} (hη : η.IsLegal) {E : Diagram} (hE : IsConnectedSkew E)
    {R : ℕ+} (hR : span E = R * η.period.toNat + η.width) :
    degreeOf (pv (periodPNat η hη) η.width R) (cellSchur E) = 1 ∧
      ∀ j, R < j → degreeOf (pv (periodPNat η hη) η.width j) (cellSchur E) = 0 := by
  have hLn : ((pv (periodPNat η hη) η.width R : ℕ+) : ℕ) = span E := by
    rw [hR, pv_coe, periodPNat_coe]
  refine ⟨degreeOf_cellSchur_span hE _ hLn, fun j hj => ?_⟩
  apply degreeOf_eq_zero_of_notMem_supported (cellSchur_mem_smallGens hE.1)
  intro hmem
  have hmem' : ((pv (periodPNat η hη) η.width j : ℕ+) : ℕ) ≤ span E := hmem
  rw [hR, pv_coe, periodPNat_coe] at hmem'
  have hRj : (R : ℕ) < j := hj
  have hq : 0 < η.period.toNat := by have := hη.period_pos; omega
  have := Nat.mul_lt_mul_of_pos_right hRj hq
  omega

/-- **The closing step of `prop:full-image`.**  From a reduced pair with a terminal ratio identity,
a weighted-homogeneous numerator, and the top pivot of `s_E`, the full-image data follow after
primitive rescaling. -/
theorem fullImageData_of_ratio {χ χ' : Chart} {u : ℕ} (hη : χ'.ω.IsLegal) (hu : χ'.ω.width = u)
    (hE : IsConnectedSkew χ.ω.E) {R : ℕ+} (hR : span χ.ω.E = R * χ'.period.toNat + u)
    {P G x r : Lambda} (hPG : IsRelPrime P G) (hG0 : compositionMap χ'.ω G ≠ 0)
    (hx : ¬ cellSchur χ.ω.E ∣ x) (hr0 : r ≠ 0)
    (hrs : r ∈ supported ℚ {k : ℕ+ | (k : ℕ) < χ'.ω.period.toNat})
    (hid : x * compositionMap χ'.ω P = r * cellSchur χ.ω.E * compositionMap χ'.ω G)
    (hw : ∃ d : ℕ, IsWeightedHomogeneous degWeight P d) :
    ∃ P' L : Lambda, FullImageData χ χ' u P' L R := by
  subst hu
  have he : Prime (cellSchur χ.ω.E) := (irreducible_cellSchur_connected hE).prime
  obtain ⟨heR, hefree⟩ := source_top hη hE hR
  obtain ⟨c, hΦ, hc0, hcs, hP0, hd1, hab, hirr⟩ :=
    full_image_of_ratio hη hPG hG0 he heR hefree hx hr0 hrs hid
  obtain ⟨μ, hμ, hprim⟩ := exists_primitive_smul hP0
  have hCμ : IsUnit (C μ : Lambda) := (isUnit_iff_ne_zero.2 hμ).map C
  have hsm : μ • P = C μ * P := smul_eq_C_mul P μ
  have hdeg : ∀ j, degreeOf j (μ • P) = degreeOf j P := by
    intro j
    rw [hsm, degreeOf_mul_eq (C_ne_zero.2 hμ) hP0, degreeOf_C, zero_add]
  have hΦ' : compositionMap χ'.ω (μ • P) = (μ • c) * cellSchur χ.ω.E := by
    rw [map_smul, hΦ, smul_mul_assoc, mul_comm]
  have hL0 : μ • c ≠ 0 := smul_ne_zero hμ hc0
  obtain ⟨d, hd⟩ := hw
  refine ⟨μ • P, μ • c, hprim, ?_, ?_, ?_, ⟨d, ?_⟩, hL0, ?_, ?_, hΦ'⟩
  · rw [hsm]
    exact (associated_unit_mul_left P (C μ) hCμ).symm.irreducible hirr
  · exact genSpan_eq_of_top (by rw [hdeg]; exact hd1) (fun j hj => by rw [hdeg]; exact hab j hj)
  · rw [hdeg]; exact hd1
  · rw [hsm]; exact hd.C_mul μ
  · exact isPrimitiveIntegral_of_mul (isPrimitiveIntegral_cellSchur hE.1)
      (compositionMap_isPrimitiveIntegral hη hprim) hΦ'.symm
  · exact Subalgebra.smul_mem _ hcs μ

/-- The reduced pair of a ratio identity. -/
theorem reduce_ratio (Φ : Lambda →ₐ[ℚ] Lambda) {A B x r e : Lambda} (hB : Φ B ≠ 0)
    (h : x * Φ A = r * e * Φ B) :
    ∃ P G c : Lambda, IsRelPrime P G ∧ Φ G ≠ 0 ∧ x * Φ P = r * e * Φ G ∧ A = c * P ∧
      B = c * G := by
  have hb : B ≠ 0 := fun h0 => hB (by rw [h0, map_zero])
  obtain ⟨P, G, c, hPG, h1, h2⟩ := UniqueFactorizationMonoid.exists_reduced_factors' A B hb
  rw [← h1, ← h2, map_mul, map_mul] at h
  rw [← h2, map_mul] at hB
  have hc0 : Φ c ≠ 0 := left_ne_zero_of_mul hB
  refine ⟨P, G, c, hPG, right_ne_zero_of_mul hB, ?_, h1.symm, h2.symm⟩
  apply mul_left_cancel₀ hc0
  linear_combination h

/-- A nonzero factor of a weighted-homogeneous nonzero word is weighted homogeneous. -/
theorem factor_weighted {T c P : Lambda} {a : ℕ} (hT : IsWeightedHomogeneous degWeight T a)
    (hTP : T = c * P) (hc0 : c ≠ 0) (hP0 : P ≠ 0) :
    ∃ d : ℕ, IsWeightedHomogeneous degWeight P d :=
  exists_isWeightedHomogeneous_of_mul hP0 hc0 (by rw [mul_comm, ← hTP]; exact hT)

/-- The read map is the fine row map after the carried involution. -/
noncomputable def readCarry (η : MarkedInner) : Lambda ≃ₐ[ℚ] Lambda :=
  if η.case = .b then schurInvolutionEquiv else AlgEquiv.refl

theorem readoutMap_eq (η : MarkedInner) (f : Lambda) :
    readoutMap η f = compositionMap η (readCarry η f) := by
  unfold readoutMap readCarry
  split_ifs <;> rfl

theorem readCarry_weighted (η : MarkedInner) {f : Lambda} {a : ℕ}
    (hf : IsWeightedHomogeneous degWeight f a) :
    IsWeightedHomogeneous degWeight (readCarry η f) a := by
  unfold readCarry
  split_ifs
  · exact isWeightedHomogeneous_schurInvolution hf
  · exact hf

theorem readoutOuter_weighted (η : MarkedInner) {D : Diagram} (hD : IsSkew D) :
    IsWeightedHomogeneous degWeight (readoutOuter η D) D.card := by
  unfold readoutOuter
  split_ifs
  · exact isWeightedHomogeneous_schurInvolution (isWeightedHomogeneous_cellSchur hD)
  · exact isWeightedHomogeneous_cellSchur hD

theorem mixedWord_replicate_weighted (p ρ : ℚ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {f : Lambda} {a : ℕ}
    (hf : IsWeightedHomogeneous degWeight f a) :
    IsWeightedHomogeneous degWeight (mixedWord p ρ (List.replicate n k) f)
      (a - (List.replicate n k).sum) :=
  (mixedWord_homogeneous p ρ (List.replicate n k)
    (fun x hx => by rw [List.eq_of_mem_replicate hx]; omega) hf).1

theorem deltaAt_weighted {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {f : Lambda} {a : ℕ}
    (hf : IsWeightedHomogeneous degWeight f a) :
    IsWeightedHomogeneous degWeight (deltaAt k n f) (a - n * k) := by
  have h := homogeneous_deltaWord hf (List.replicate n (Nat.toPNat k hk))
  have e : (List.replicate n (Nat.toPNat k hk)).map (fun j : ℕ+ => (j : ℕ)) =
      List.replicate n k := by
    simp only [List.map_replicate]
    rfl
  rw [e, List.sum_replicate, smul_eq_mul] at h
  exact h

/-- **Finishing from an unreduced ratio identity.**  A ratio identity
`x Φ(A) = r s_E Φ(B)` with `Φ(B) ≠ 0` and `A` weighted homogeneous gives the full-image data. -/
theorem fullImageData_of_word {χ χ' : Chart} {u : ℕ} (hη : χ'.ω.IsLegal) (hu : χ'.ω.width = u)
    (hE : IsConnectedSkew χ.ω.E) {R : ℕ+} (hR : span χ.ω.E = R * χ'.period.toNat + u)
    {A B x r : Lambda} {a : ℕ} (hA : IsWeightedHomogeneous degWeight A a)
    (hB : compositionMap χ'.ω B ≠ 0) (hx : ¬ cellSchur χ.ω.E ∣ x) (hr0 : r ≠ 0)
    (hrs : r ∈ supported ℚ {k : ℕ+ | (k : ℕ) < χ'.ω.period.toNat})
    (hid : x * compositionMap χ'.ω A = r * cellSchur χ.ω.E * compositionMap χ'.ω B) :
    ∃ P' L : Lambda, FullImageData χ χ' u P' L R := by
  obtain ⟨P, G, c, hPG, hG0, hid', h1, h2⟩ := reduce_ratio (compositionMap χ'.ω) hB hid
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [h2, zero_mul, map_zero] at hB
    exact hB rfl
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_zero] at hid'
    exact mul_ne_zero (mul_ne_zero hr0 (irreducible_cellSchur_connected hE).ne_zero) hG0
      hid'.symm
  exact fullImageData_of_ratio hη hu hE hR hPG hG0 hx hr0 hrs hid'
    (factor_weighted hA h1 hc0 hP0)

/-- **`prop:full-image`, compatible form.**  The incompatible alternative never occurs: the
full-image data exist for every pair of charts in the hypotheses. -/
theorem full_image_data {F H : Diagram} {χ χ' : Chart} {k b u : ℕ}
    (hyp : FullImageHyp F H χ χ' k b u) :
    ∃ (P L : Lambda) (R : ℕ+), (R : ℕ) = k + b ∧ FullImageData χ χ' u P L R := by
  obtain ⟨hχ, hχ', ⟨t, ht⟩, ⟨t', ht'⟩, hFH, hrib, hD2, hk, hp, hw, hu, hbk, huq⟩ := hyp
  obtain ⟨hDc, hDc2, hE2, hωl⟩ := hχ
  obtain ⟨hCc, hCc2, hU2, hηl⟩ := hχ'
  set ω := χ.ω with hωdef
  set η := χ'.ω with hηdef
  have hs : cellSchur (ω.compose χ.D) = cellSchur (η.compose χ'.D) := by
    have := hFH
    rw [ht, ht', cellSchur_translate, cellSchur_translate] at this
    exact this
  have hq0 : 0 < η.period := hηl.period_pos
  have hqpos : 0 < η.period.toNat := by omega
  have hper : ω.period.toNat = k * η.period.toNat := by
    have e : ω.period = (k : ℤ) * η.period := hp
    rw [e, Int.toNat_mul (by positivity) hq0.le]; simp
  have hk1 : 1 ≤ k := by omega
  set R : ℕ+ := ⟨k + b, by omega⟩ with hRdef
  have hspan : span ω.E = R * χ'.period.toNat + u := by
    have h1 := hωl.1.span_eq
    have h2 : (ω.period : ℤ) = (ω.period.toNat : ℤ) := (Int.toNat_of_nonneg hωl.period_pos.le).symm
    have e : ((span ω.E : ℕ) : ℤ) = (k * η.period.toNat + (b * η.period.toNat + u) : ℕ) := by
      rw [h1, h2, hper]
      rw [hw, show χ'.period = η.period from rfl]; push_cast; ring
    have e' : span ω.E = k * η.period.toNat + (b * η.period.toNat + u) := by exact_mod_cast e
    rw [e']
    change k * η.period.toNat + (b * η.period.toNat + u) = (k + b) * η.period.toNat + u
    ring
  have hE : IsConnectedSkew ω.E := hωl.1.1
  have hRk : ((R : ℕ) : ℕ) = k + b := rfl
  by_cases hsm : ω.case.IsMixed
  · -- a mixed source, read in its case-`(d)` form
    have hDrib : Plan.IsRibbon χ.D :=
      ⟨hDc, (interior_eq_empty_iff_card_eq_span hDc.1).1 hrib⟩
    obtain ⟨s, t, hph, hlt⟩ := mixed_rho_exists hωl hsm
    have hn := dForm_legalNonempty hωl hsm
    have hd := dForm_case_d hsm
    obtain ⟨D0, hD0, hcard, -, hP0⟩ := mixed_dForm_outer ω χ.D hDrib
    have hper' : ω.dForm.period.toNat = k * η.period.toNat := by rw [dForm_period]; exact hper
    have hs' : cellSchur (ω.dForm.compose D0) = cellSchur (η.compose χ'.D) := hP0.trans hs
    have hρ : (((s - t : ℤ) : ℚ)) ≠ 0 := by exact_mod_cast (by omega : s - t ≠ 0)
    have hx : ¬ cellSchur ω.E ∣ C (((s - t : ℤ) : ℚ)) * mixedChi ω := not_dvd_mixedChi hωl hρ
    by_cases hfm : η.case.IsMixed
    · obtain ⟨s', t', hph', -⟩ := mixed_rho_exists hηl hfm
      have hid := mixed_source_ratio_mixed hn hd hph hlt hD0 hηl hfm hph' hCc hk1 hper' hs'
      rw [mixedChi_dForm hωl, dForm_E_schur, hcard] at hid
      have hNP : fullNormalizer η χ'.D * cellSchur (ω.dForm.compose D0) =
          compositionMap η (cellSchur χ'.D) := by
        rw [hs']; exact (compositionMap_cellSchur hηl hCc).symm
      have hB := mixed_terminal_image_ne_zero hn hd hph hlt hD0 hk1 hper' (compositionMap η)
        (mixedChi η) (fullNormalizer η χ'.D) (vKilled_mixedChi hηl)
        (vKilled_fullNormalizer hηl χ'.D) (fullNormalizer_ne_zero hηl χ'.D) (η.period : ℚ)
        ((s' - t' : ℤ) : ℚ) (fun j hj f => mixed_covariance hηl hfm hph' hj f) (cellSchur χ'.D) hNP
      rw [hcard] at hB
      obtain ⟨P', L, hdata⟩ := fullImageData_of_word (χ := χ) (χ' := χ') hηl hu hE hspan
        (mixedWord_replicate_weighted _ _ hk1 _ (isWeightedHomogeneous_cellSchur hCc.1)) hB hx
        (pow_ne_zero _ (mixedChi_ne_zero hηl))
        (Subalgebra.pow_mem _ (mixedChi_mem_supported hηl) _) hid
      exact ⟨P', L, R, hRk, hdata⟩
    · have hid := mixed_source_ratio_readout hn hd hph hlt hD0 hηl hfm hCc hk1 hper' hs'
      rw [mixedChi_dForm hωl, dForm_E_schur, hcard, readoutMap_eq, readoutMap_eq] at hid
      have hxk : VKilled η.period.toNat (xi η) := by
        rw [xi_factor_normalizers hηl.readoutLegal hfm]
        obtain ⟨hA, hB, hC'⟩ := vKilled_normalizers hηl
        have hint : VKilled η.period.toNat ((edgeSign η 1 : ℤ) : Lambda) := fun a _ => by simp
        exact ((hint.mul hA).mul hB).mul hC'
      have hNP : fullNormalizer η χ'.D * cellSchur (ω.dForm.compose D0) =
          readoutMap η (readoutOuter η χ'.D) := by
        rw [hs']; exact (readoutMap_outer hηl hCc).symm
      have hB := mixed_terminal_image_ne_zero hn hd hph hlt hD0 hk1 hper' (readoutMap η)
        (xi η) (fullNormalizer η χ'.D) hxk (vKilled_fullNormalizer hηl χ'.D)
        (fullNormalizer_ne_zero hηl χ'.D) (η.period : ℚ) ((readoutOffset η : ℤ) : ℚ)
        (fun j hj f => readout_weighted_covariance hηl hfm hj f) (readoutOuter η χ'.D) hNP
      rw [hcard, readoutMap_eq] at hB
      obtain ⟨P', L, hdata⟩ := fullImageData_of_word (χ := χ) (χ' := χ') hηl hu hE hspan
        (readCarry_weighted η (mixedWord_replicate_weighted _ _ hk1 _
          (readoutOuter_weighted η hCc.1))) hB hx
        (pow_ne_zero _ (xi_ne_zero hηl.readoutLegal hfm))
        (Subalgebra.pow_mem _ (xi_mem_supported hηl hfm) _) hid
      exact ⟨P', L, R, hRk, hdata⟩
  have hχo : χ.IsProperOrdinary := ⟨⟨hDc, hDc2, hE2, Or.inl hωl⟩, hsm⟩
  have hparent : cellSchur χ.parent = cellSchur (η.compose χ'.D) := hs
  by_cases hfm : η.case.IsMixed
  · -- an ordinary source with a mixed fine mark is incompatible
    exact (ordinary_source_mixed_fine_false hχo hηl hfm hCc hk1 hper hparent).elim
  -- ordinary source, ordinary fine mark
  have hid := ratio_identity hχo hηl hfm hCc hk1 hper hparent
  have hB := terminal_image_ne_zero hχo hηl hfm hCc hk1 hper hparent
  have hr0 : ordinarySign η k * xi η ^ k ≠ 0 := by
    have h1 : ordinarySign η k ≠ 0 := by unfold ordinarySign; split_ifs <;> simp
    exact mul_ne_zero h1 (pow_ne_zero _ (xi_ne_zero hηl.readoutLegal hfm))
  have hrs : ordinarySign η k * xi η ^ k ∈ supported ℚ {j : ℕ+ | (j : ℕ) < η.period.toNat} :=
    Subalgebra.mul_mem _ (ordinarySign_mem_supported η k)
      (Subalgebra.pow_mem _ (xi_mem_supported hηl hfm) _)
  obtain ⟨P', L, hdata⟩ := fullImageData_of_word (χ := χ) (χ' := χ') hηl hu hE hspan
    (deltaAt_weighted hk1 (χ.D.card - 1) (isWeightedHomogeneous_cellSchur hCc.1)) hB
    (not_dvd_xi hωl hsm) hr0 hrs hid
  exact ⟨P', L, R, hRk, hdata⟩

/-- **`prop:full-image`.** -/
theorem full_image : FullImage := fun _ _ _ _ _ _ _ hyp => Or.inr (full_image_data hyp)

end SkewRibbonPeriod
