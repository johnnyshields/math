-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveInnerCalibration.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveInnerCalibration.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveInnerCalibration.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveSectionAssemble
import SkewRibbonPeriod.Aligned.LiftSection.PositiveHeightInner
import SkewRibbonPeriod.Aligned.LiftSection.PositiveInnerPhase

/-!
# The ordinary-(a) positive branch from the fine inner

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`, `eq:capped-core-quotient`).

The native system of the source `E` need not be square (`scripts/check_height_source.py`), so the
native cap data of the positive section is built on the fine inner `U = χ'.ω.E`, whose native system
is square (`nativeSquare_of_legal`) and whose phase `τ` is a column and not a row
(`phase_mem_betaY_inner`, `phase_not_mem_betaX_inner`), and transferred to the lists of `E` by the
window inclusions `PositiveEndWindows`.  `PositiveCalibrationStatementU` is the calibration of the
section against the native data of `U`; the branch is for an ordinary-(a) coincident mark, phases
`(τ, τ)`.  An ordinary-(b) mark is carried to this case by antitransposition
(`positivePhaseData_core_b`).

Statements that carry the content not proved here: `PositivePhasedLists` (the offset residue
identities with the phase of the quotient equal to the phase of the mark),
`PositiveEndWindows` (the two window inclusions), `PositiveCalibrationStatementU`.

**Differs from the paper's route.**  The paper reads the native data off the literal composite;
here it is stated on `U`, with the window inclusions as explicit inputs, and the coordinate type
split of an earlier statement is replaced by the attachment case.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing SkewMarkedFactor MvPolynomial

/-- **The offset data of an ordinary-(a) coincident mark, with its phase** (statement): the phase
of the residue quotient is the common phase `(τ, τ)` of the mark. -/
def PositivePhasedLists : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → 0 < u →
    χ'.ω.case = .a →
    ∃ (τ : ℕ) (J : Diagram), PositivePhaseData χ.ω.E χ'.period.toNat u R τ J ∧
      χ'.ω.IsPhases τ τ

/-- **The window inclusions of the first window of `E` against the fine inner `U = χ'.ω.E`**
(statement): `X_E ∩ (0, q) ⊆ X_U` and `Y_U ∩ [0, q) ⊆ Y_E`. -/
def PositiveEndWindows : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → 0 < u →
    χ'.ω.case = .a → ∀ (τ : ℕ) (J : Diagram),
    PositivePhaseData χ.ω.E χ'.period.toNat u R τ J → χ'.ω.IsPhases τ τ →
      (∀ x ∈ betaX χ.ω.E, 0 < x → x < (χ'.period.toNat : ℤ) → x ∈ betaX χ'.ω.E) ∧
      ∀ y ∈ betaY χ'.ω.E, y < (χ'.period.toNat : ℤ) → y ∈ betaY χ.ω.E

/-- **The `h`-coordinate calibration of the positive section, on the fine inner** (statement): the
native cap data lives on the lists of `U = χ'.ω.E`. -/
def PositiveCalibrationStatementU : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → 0 < u →
    χ'.ω.case = .a → ∀ (τ : ℕ) (J : Diagram),
    PositivePhaseData χ.ω.E χ'.period.toNat u R τ J → χ'.ω.IsPhases τ τ →
    ∃ D : Lambda, D ≠ 0 ∧ ∀ (K : Type) (_ : Field K) (_ : CharZero K) (φ₀ : Lambda →+* K),
      φ₀ D ≠ 0 → ∃ (g l : K⟦X⟧) (ξ : K), ξ ≠ 0 ∧
        l = sectionLow χ'.period.toNat (rawSeries φ₀) g ∧
        PositiveNative χ'.period.toNat τ (betaX χ'.ω.E) (betaY χ'.ω.E) g l ∧
        ∀ (hq : χ'.period.toNat ≠ 0) (Y S : K⟦X⟧), constantCoeff Y = 1 → constantCoeff S = 1 →
          ∀ j : ℕ+, evalSeries (positiveSectionH χ'.period.toNat hq τ g l Y S)
            (compositionMap χ'.ω (X j)) = ξ ^ (j : ℕ) * coeff (j : ℕ) Y

/-- **The positive source section, ordinary-(a) branch** (statement). -/
def PositiveSourceSectionA : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → 0 < u →
    χ'.ω.case = .a →
    ∃ J : Diagram, IsConnectedSkew J ∧ span J = R ∧
      ∀ (c r : Lambda), c ∈ supported ℚ {k : ℕ+ | k ≠ R} → r ∈ supported ℚ {k : ℕ+ | k ≠ R} →
        cellSchur J = c * X R + r →
        ∀ (K : Type) (_ : Field K) (φ : Lambda →+* K), φ (cellSchur J) = 0 → φ c ≠ 0 →
          ∃ (ψ : Lambda →+* K) (ξ : K), ξ ≠ 0 ∧ ψ (cellSchur χ.ω.E) = 0 ∧
            ∀ j : ℕ+, ψ (compositionMap χ'.ω (X j)) = ξ ^ (j : ℕ) * φ (X j)

/-- **The ordinary-(a) positive branch of `prop:noncell-realization`** (statement). -/
def PositiveNoncellRealizationA : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → 0 < u →
    χ'.ω.case = .a → CanonicalRealization P

/-- The native cap data transfers from the inner to `E` along the window inclusions. -/
theorem PositiveNative.of_windows {q τ : ℕ} {XU YU XE YE : Finset ℤ} {K : Type*} [Field K]
    {g l : K⟦X⟧} (hn : PositiveNative q τ XU YU g l)
    (hX : ∀ x ∈ XE, 0 < x → x < (q : ℤ) → x ∈ XU) (hY : ∀ y ∈ YU, y < (q : ℤ) → y ∈ YE) :
    PositiveNative q τ XE YE g l := by
  refine ⟨hn.g1, hn.l1, hn.gdeg, hn.ldeg, fun k hk hne => ?_, fun x hx h0 hlt => ?_, hn.gtau,
    hn.ltau⟩
  · have hkq : k < q := by
      by_contra hc
      exact hne (hn.gdeg k (not_lt.1 hc))
    exact hY k (hn.gsupp k hk hne) (by exact_mod_cast hkq)
  · exact hn.lrows x (hX x hx h0 hlt) h0 hlt

/-- **`prop:noncell-realization`, ordinary-(a) positive branch**, from the source section. -/
theorem positive_noncell_realization_of_sectionA (h : PositiveSourceSectionA) :
    PositiveNoncellRealizationA := by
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

/-- **The ordinary-(a) positive source section** from the offset residue identities with phase,
the window inclusions, and the calibration on the fine inner. -/
theorem positiveSourceSectionA_of_calibrationU (hA : PositivePhasedLists)
    (hW : PositiveEndWindows) (hC : PositiveCalibrationStatementU) : PositiveSourceSectionA := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca
  obtain ⟨τ, J, hph, hphase⟩ := hA n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca
  have hJc : IsConnectedSkew J := hph.connJ
  have hRspan : (R : ℕ) = span J := hph.spanJ.symm
  refine ⟨J, hJc, hph.spanJ, ?_⟩
  intro c r hc hr hs K _ φ h0 hφc
  obtain ⟨-, cJ, hlastJ, hrowsJ, htopJ⟩ := exists_section_coframe hJc hRspan hc hr hs φ h0 hφc
  have : CharZero K := charZero_of_injective_ringHom (f := φ.comp (MvPolynomial.C : ℚ →+* Lambda))
    (RingHom.injective _)
  obtain ⟨D, hD, hcal⟩ := hC n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca τ J hph
    hphase
  obtain ⟨hWX, hWY⟩ := hW n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca τ J hph
    hphase
  obtain ⟨φ₀, hφ₀⟩ := exists_specialization_ne_zero (K := K) hD
  obtain ⟨g, l, ξ, hξ, -, hnatU, hψcal⟩ := hcal K inferInstance inferInstance φ₀ hφ₀
  have hnat := hnatU.of_windows hWX hWY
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

/-- **`prop:noncell-realization`, ordinary-(a) positive branch**, from the offset residue
identities with phase, the window inclusions, and the calibration on the fine inner. -/
theorem positiveNoncellRealizationA_of_calibrationU (hA : PositivePhasedLists)
    (hW : PositiveEndWindows) (hC : PositiveCalibrationStatementU) :
    PositiveNoncellRealizationA :=
  positive_noncell_realization_of_sectionA (positiveSourceSectionA_of_calibrationU hA hW hC)

/-- **The inner's native system for the section** : at an ordinary-(a) coincident mark of the chart
`χ'`, the lower native system of the fine inner is square, and its phase is a column and not a row,
so the contact cofactors exist against the lists of `E` under the window inclusions. -/
theorem positive_contact_of_fine_mark {χ χ' : Chart} (hl : χ'.ω.IsLegalNonempty)
    (hca : χ'.ω.case = .a) {τ : ℕ} (hph : χ'.ω.IsPhases τ τ) (hτ0 : 0 < τ)
    (hτq : τ < χ'.period.toNat) (hper : (χ'.period.toNat : ℤ) = χ'.period)
    (hX : ∀ x ∈ betaX χ.ω.E, 0 < x → x < (χ'.period.toNat : ℤ) → x ∈ betaX χ'.ω.E)
    (hY : ∀ y ∈ betaY χ'.ω.E, y < (χ'.period.toNat : ℤ) → y ∈ betaY χ.ω.E) :
    ∃ D : Lambda, D ≠ 0 ∧ ∀ (K : Type) (_ : Field K) (_ : CharZero K) (φ₀ : Lambda →+* K),
      φ₀ D ≠ 0 → ∃ g : K⟦X⟧,
        PositiveNative χ'.period.toNat τ (betaX χ.ω.E) (betaY χ.ω.E) g
          (sectionLow χ'.period.toNat (rawSeries φ₀) g) :=
  positive_contact_nonzero_of_inner (nativeSquare_of_legal hl hper) hτ0 hτq
    (phase_mem_betaY_inner hl hca hph) (phase_not_mem_betaX_inner hl hca hph) hX hY

end SkewRibbonPeriod
