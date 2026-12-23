-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveSectionAssemble.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveSectionAssemble.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveSectionAssemble.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveSectionVanishing
import SkewRibbonPeriod.Aligned.LiftSection.SectionRealization
import SkewRibbonPeriod.Aligned.LiftSection.SectionCoframe
import SkewRibbonPeriod.Aligned.LiftSection.PositiveCalibration
import SkewRibbonPeriod.Aligned.LiftSection.InductionStatement
import SkewRibbonPeriod.Aligned.LiftSection.Reduction

/-!
# The positive-mark branch of the noncell realization

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`, `eq:capped-core-quotient`): for a
positive coincident mark, the offset `ρ = τ` residue class of the source lists is `q` times the
lists of a connected `J` of span `R` plus `τ`, and the section
`G† = g + g_τ z^τ (S(z^q) - 1)`, `H† = L†/G†` calibrates `Φ_η(h_j) = ξ^j Y_j` and kills `s_E`.

Two statements carry the content that is not proved here.  `PositiveResidueLists` is the offset
residue identity of the strengthened induction at a positive coincident mark.
`PositiveCalibrationStatement` is the native cap data at low labels outside a proper
hypersurface (the lower coframe `g`, its image `l`, both with a nonzero contact coefficient at `τ`)
together with the `h`-coordinate calibration of the section.  Everything else, the section
diagram, the vanishing of `s_E`, the weighted-homogeneity step and the cross multiplication, is
proved: `positiveNoncellRealizationH_of_calibration`.

An `e`-type mark calibrates in `e`-coordinates, not `h`-coordinates
(`PositiveCalibration.lean`), so the calibration statement carries `IsHTypeMark` and the final
assembly `positiveNoncellRealization_of_types` takes the `e`-type branch and the type dichotomy
as hypotheses.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing SkewMarkedFactor MvPolynomial

/-- **The offset data of a positive coincident mark.**  The fine mark has width `0 < u < q`, the
phase `τ` lies in `(0, u)`, and the residue class `τ mod q` of the beta lists of `E` is `q` times
the lists of a connected `J` of span `R`, plus `τ`. -/
structure PositivePhaseData (E : Diagram) (q u R τ : ℕ) (J : Diagram) : Prop where
  tau_pos : 0 < τ
  tau_lt : τ < u
  width_lt : u < q
  connJ : IsConnectedSkew J
  spanJ : span J = R
  quot : ResidueQuotient E (q : ℤ) (τ : ℤ) J

/-- **The offset residue identities at a positive coincident mark** (statement;
`eq:capped-core-quotient` and the residue identities after it): the source lists carry the offset
quotient at the phase of the mark. -/
def PositiveResidueLists : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → 0 < u →
    ∃ (τ : ℕ) (J : Diagram), PositivePhaseData χ.ω.E χ'.period.toNat u R τ J

/-- **The native cap data of a positive section** at phase `τ`: the lower coframe `g` and its image
`l` have constant term one, degree below `q`, the support of `g` lies on the lower list of `E`,
the rows of `E` in `(0, q)` are solved by `l`, and the contact coefficients at `τ` are nonzero. -/
structure PositiveNative (q τ : ℕ) (XE YE : Finset ℤ) {K : Type*} [Field K] (g l : K⟦X⟧) :
    Prop where
  g1 : constantCoeff g = 1
  l1 : constantCoeff l = 1
  gdeg : ∀ k, q ≤ k → coeff k g = 0
  ldeg : ∀ k, q ≤ k → coeff k l = 0
  gsupp : ∀ k : ℕ, k ≠ 0 → coeff k g ≠ 0 → (k : ℤ) ∈ YE
  lrows : ∀ x ∈ XE, 0 < x → x < q → coeff x.toNat l = 0
  gtau : coeff τ g ≠ 0
  ltau : coeff τ l ≠ 0

/-- **The `h`-coordinate calibration of the positive section** (statement;
`prop:noncell-realization`, `eq:positive-section`, `eq:phi`).  For an `h`-type positive coincident
mark there is a nonzero polynomial `D` of the low labels such that at every specialization `φ₀` of
`Λ` with `φ₀(D) ≠ 0` the lower native coframe `g` and its image `l = [H₀ g]_{<q}` have the
properties of `PositiveNative`, and for all series `Y`, `S` with constant term one the section
`[z^m] H†` sends `Φ_η(h_j)` to `ξ^j Y_j`, with `ξ ≠ 0` independent of `Y`, `S`. -/
def PositiveCalibrationStatement : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → 0 < u →
    IsHTypeMark χ'.ω → ∀ (τ : ℕ) (J : Diagram),
    PositivePhaseData χ.ω.E χ'.period.toNat u R τ J →
    ∃ D : Lambda, D ≠ 0 ∧ ∀ (K : Type) (_ : Field K) (_ : CharZero K) (φ₀ : Lambda →+* K),
      φ₀ D ≠ 0 → ∃ (g l : K⟦X⟧) (ξ : K), ξ ≠ 0 ∧
        l = sectionLow χ'.period.toNat (rawSeries φ₀) g ∧
        PositiveNative χ'.period.toNat τ (betaX χ.ω.E) (betaY χ.ω.E) g l ∧
        ∀ (hq : χ'.period.toNat ≠ 0) (Y S : K⟦X⟧), constantCoeff Y = 1 → constantCoeff S = 1 →
          ∀ j : ℕ+, evalSeries (positiveSectionH χ'.period.toNat hq τ g l Y S)
            (compositionMap χ'.ω (X j)) = ξ ^ (j : ℕ) * coeff (j : ℕ) Y

/-- **The positive source section** (statement): at an `h`-type positive coincident mark there is a
connected `J` of span `R` such that every specialization `φ` killing `s_J` and not the coefficient
`c` of `h_R` in `s_J = c h_R + r` is the scaling `h_j ↦ ξ^j φ(h_j)`, `ξ ≠ 0`, of `ψ ∘ Φ_η` for a
specialization `ψ` killing `s_E`. -/
def PositiveSourceSectionH : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → 0 < u →
    IsHTypeMark χ'.ω →
    ∃ J : Diagram, IsConnectedSkew J ∧ span J = R ∧
      ∀ (c r : Lambda), c ∈ supported ℚ {k : ℕ+ | k ≠ R} → r ∈ supported ℚ {k : ℕ+ | k ≠ R} →
        cellSchur J = c * X R + r →
        ∀ (K : Type) (_ : Field K) (φ : Lambda →+* K), φ (cellSchur J) = 0 → φ c ≠ 0 →
          ∃ (ψ : Lambda →+* K) (ξ : K), ξ ≠ 0 ∧ ψ (cellSchur χ.ω.E) = 0 ∧
            ∀ j : ℕ+, ψ (compositionMap χ'.ω (X j)) = ξ ^ (j : ℕ) * φ (X j)

/-- **The `h`-type positive branch of `prop:noncell-realization`** (statement). -/
def PositiveNoncellRealizationH : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → 0 < u →
    IsHTypeMark χ'.ω → CanonicalRealization P

/-- **The `e`-type positive branch of `prop:noncell-realization`** (statement). -/
def PositiveNoncellRealizationE : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → 0 < u →
    IsETypeMark χ'.ω → CanonicalRealization P

/-- **The type dichotomy** (statement; `scripts/check_positive_calibration_types.py`): a legal
positive coincident mark is of `e`-type or of `h`-type. -/
def PositiveTypeDichotomy : Prop :=
  ∀ η : MarkedInner, η.IsLegal → 0 < η.width → ¬ DistinctPhases η →
    IsETypeMark η ∨ IsHTypeMark η

/-- The positive realization splits by the type of the mark. -/
theorem positiveNoncellRealization_of_types (hd : PositiveTypeDichotomy)
    (hH : PositiveNoncellRealizationH) (hE : PositiveNoncellRealizationE) :
    PositiveNoncellRealization := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  obtain ⟨-, hχ'p, -, -, -, -, -, -, -, -, hu', -, -⟩ := id hyp
  have hηl : χ'.ω.IsLegal := hχ'p.2.2.2
  have hw : 0 < χ'.ω.width := by rw [hu']; exact hu
  rcases hd χ'.ω hηl hw hdist with he | hh
  · exact hE n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu he
  · exact hH n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hh

/-- **`prop:noncell-realization`, `h`-type positive branch**, from the source section. -/
theorem positive_noncell_realization_of_section (h : PositiveSourceSectionH) :
    PositiveNoncellRealizationH := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hty
  obtain ⟨J, hJ, hspan, hkill⟩ := h n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hty
  obtain ⟨hPprim, hPirr, -, -, ⟨d, hhom⟩, hL0, -, -, hΦP⟩ := hdata
  obtain ⟨c, r, hc, hr, hc0, hs⟩ := cellSchur_top_decomp hJ R hspan.symm
  have hQprim : IsPrimitiveIntegral (cellSchur J) := isPrimitiveIntegral_cellSchur hJ.1
  have hQirr : Irreducible (cellSchur J) := irreducible_cellSchur_connected hJ
  have hQ0 : cellSchur J ≠ 0 := hQirr.ne_zero
  have hdeg : degreeOf R (cellSchur J) = 1 := degreeOf_cellSchur_span hJ R hspan.symm
  have hcR : degreeOf R c = 0 := by
    by_contra h0
    exact SkewGluing.notMem_vars_of_mem_supported hc (mem_vars_iff_degreeOf_ne_zero.mpr h0)
  have hndvd : ¬ cellSchur J ∣ c := by
    rintro ⟨m, hm⟩
    have hm0 : m ≠ 0 := by rintro rfl; exact hc0 (by simpa using hm)
    have := congrArg (degreeOf R) hm
    rw [degreeOf_mul_eq hQ0 hm0, hdeg, hcR] at this
    omega
  refine ⟨J, hJ, ?_⟩
  refine eq_or_eq_neg_of_vanishing hPprim hPirr hQprim hQirr hndvd ?_
  intro K _ φ hφ hφc
  obtain ⟨ψ, ξ, hξ, hψE, hψX⟩ := hkill c r hc hr hs K inferInstance φ hφ hφc
  have h0 : ψ (compositionMap χ'.ω P) = 0 := by rw [hΦP, map_mul, hψE, mul_zero]
  have hθ : ψ.comp (compositionMap χ'.ω).toRingHom = scaleHom ξ φ := by
    refine ringHom_ext (fun q => ?_) (fun j => ?_)
    · have := RingHom.ext_rat ((ψ.comp (compositionMap χ'.ω).toRingHom).comp C)
        ((scaleHom ξ φ).comp C)
      exact congrArg (fun f => f q) this
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hψX, scaleHom_X]
  have h1 : scaleHom ξ φ P = 0 := by
    rw [← hθ]; exact h0
  rw [scaleHom_of_homogeneous ξ φ hhom] at h1
  exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hξ)

/-- **The positive source section from the offset residue identities and the calibration.** -/
theorem positiveSourceSectionH_of_calibration (hA : PositiveResidueLists)
    (hC : PositiveCalibrationStatement) : PositiveSourceSectionH := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hty
  obtain ⟨τ, J, hph⟩ := hA n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  have hJc : IsConnectedSkew J := hph.connJ
  have hRspan : (R : ℕ) = span J := hph.spanJ.symm
  refine ⟨J, hJc, hph.spanJ, ?_⟩
  intro c r hc hr hs K _ φ h0 hφc
  obtain ⟨-, cJ, hlastJ, hrowsJ, htopJ⟩ := exists_section_coframe hJc hRspan hc hr hs φ h0 hφc
  have : CharZero K := charZero_of_injective_ringHom (f := φ.comp (MvPolynomial.C : ℚ →+* Lambda))
    (RingHom.injective _)
  obtain ⟨D, hD, hcal⟩ := hC n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hty τ J hph
  obtain ⟨φ₀, hφ₀⟩ := exists_specialization_ne_zero (K := K) hD
  obtain ⟨g, l, ξ, hξ, -, hnat, hψcal⟩ := hcal K inferInstance inferInstance φ₀ hφ₀
  have hq : 0 < χ'.period.toNat := lt_of_le_of_lt (Nat.zero_le _) (hph.tau_lt.trans hph.width_lt)
  set q : ℕ := χ'.period.toNat with hqdef
  have hE : IsConnectedSkew χ.ω.E := hyp.1.2.2.2.1.1
  have hallJ : ∀ i : Fin ((cellProfile J).1 + 1),
      ∑ j, cJ j * φ (hh ((cellProfile J).2.xi i - (cellProfile J).2.zeta j)) = 0 := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact htopJ
    · exact hrowsJ i
  have hY1 : constantCoeff (rawSeries φ) = 1 := constantCoeff_rawSeries φ
  have hS1 : constantCoeff (coframeSeries (cellProfile J).2 cJ) = 1 :=
    constantCoeff_coframeSeries _ cJ hlastJ
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨evalSeries (positiveSectionH q hq.ne' τ g l (rawSeries φ)
    (coframeSeries (cellProfile J).2 cJ)), ξ, hξ, ?_, ?_⟩
  · rw [cellSchur_of_isConnectedSkew hE]
    refine positive_source_vanishing (PE := (cellProfile χ.ω.E).2) (cellProfile J).2 hq
      hph.tau_pos (hph.tau_lt.trans hph.width_lt) φ cJ hlastJ hallJ hnat.g1 hnat.l1 hnat.ldeg
      hnat.gsupp hnat.lrows ?_ ?_ ?_
    · intro hmem
      obtain ⟨x', hx', hx⟩ := (hph.quot.1 (τ : ℤ)).1 ⟨hmem, by simp⟩
      have h1 := (betaX_bounds hJc hx').1
      have : (q : ℤ) * x' = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact hqZ h
      · omega
    · intro x hx _ hdv
      obtain ⟨x', hx', rfl⟩ := (hph.quot.1 x).1 ⟨hx, hdv⟩
      rw [show (q : ℤ) * x' + τ - τ = q * x' by ring, Int.mul_ediv_cancel_left _ hqZ]
      exact hx'
    · intro y hy
      exact ((hph.quot.2 ((q : ℤ) * y + τ)).2 ⟨y, hy, rfl⟩).1
  · intro j
    rw [hψcal hq.ne' (rawSeries φ) (coframeSeries (cellProfile J).2 cJ) hY1 hS1 j,
      coeff_rawSeries, hh_pnat]

/-- **`prop:noncell-realization`, `h`-type positive branch**, from the offset residue identities
and the `h`-coordinate calibration. -/
theorem positiveNoncellRealizationH_of_calibration (hA : PositiveResidueLists)
    (hC : PositiveCalibrationStatement) : PositiveNoncellRealizationH :=
  positive_noncell_realization_of_section (positiveSourceSectionH_of_calibration hA hC)

/-- **The positive-mark branch of `prop:noncell-realization`** from the offset residue
identities, the `h`-coordinate calibration, the `e`-type branch and the type dichotomy. -/
theorem positiveNoncellRealization_of_calibration (hA : PositiveResidueLists)
    (hC : PositiveCalibrationStatement) (hE : PositiveNoncellRealizationE)
    (hd : PositiveTypeDichotomy) : PositiveNoncellRealization :=
  positiveNoncellRealization_of_types hd (positiveNoncellRealizationH_of_calibration hA hC) hE

end SkewRibbonPeriod
