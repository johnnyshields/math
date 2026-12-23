-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveTransportPhase.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveTransportPhase.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveTransportPhase.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveFinalB
import SkewRibbonPeriod.Aligned.LiftSection.PositiveWindowsTransport
import SkewRibbonPeriod.Reduction.RegroupSlotGeom

/-!
# The positive section against the transported fine mark

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`) and `app:aligned`
(`lem:conormal-caps`).

The end windows of the source `E` hold against the inner of the fine mark `η = χ'.ω` or of its
half-turn `η*` (`positive_endWindowsT`), and every hypothesis is invariant under the half-turn of
the comparison, so the section is assembled with the transported mark `ν ∈ {η, η*}`.  The
half-turn is an ordinary-(a) mark of the same period and width, with the same composition map
(`compositionMap_rotate`) and the phases `(w - τ, w - τ)` (`isPhases_rotate`).

`PositiveTransportPhased` states the transported mark with its phase: a legal ordinary-(a) mark
`ν` of the period and composition map of `η` with coincident phases the residue phase `τ` of `E`,
whose inner carries the window inclusions.  It follows from `positive_endWindowsT` and
`PositivePhaseMatch` (a transport whose windows hold has the residue phase of `E` as its phase), by
`positiveTransportPhased_of_match`.  `PositiveCalibrationStatementT` is the calibration of the
section against the native data of `ν.E`.  The offset residue identities are the unconditional
`positiveResidueLists_ab`.

Checked by `scripts/check_transport_phase.py`.

**Differs from the paper's route.**  The paper fixes the orientation of the comparison; here the
transport is explicit, since the window inclusions hold with a fixed fine mark only up to the
half-turn.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing SkewMarkedFactor MvPolynomial SkewGluing.MarkedInner

/-- **The half-turn of a mark with phases `(s, t)` has phases `(w - t, w - s)`.** -/
theorem isPhases_rotate {ω : MarkedInner} (h : ω.IsLegalNonempty) {s t : ℤ}
    (hp : ω.IsPhases s t) : ω.rotate.IsPhases (ω.widthZ - t) (ω.widthZ - s) := by
  have hw := h.width_pos
  have hwr := widthZ_rotate ω
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  · intro a ha0 ha1
    rw [hwr] at ha1
    rw [← show ω.widthZ - 1 - (ω.widthZ - 1 - a) = a by ring, ← h.tailUpper_iff]
    rw [h6 _ (by omega) (by omega)]
    omega
  · intro a ha0 ha1
    rw [hwr] at ha1
    have e1 := h.dLo_rotate (ω.widthZ - 1 - a)
    have e2 := h.dHi_rotate (ω.widthZ - 1 - a)
    rw [show ω.widthZ - 1 - (ω.widthZ - 1 - a) = a by ring] at e1 e2
    unfold TailUpper
    rw [e1, e2]
    have := h5 (ω.widthZ - 1 - a) (by omega) (by omega)
    unfold TailLower at this
    omega

/-- **The transported fine mark with its phase** (statement): a legal ordinary-(a) mark `ν` of the
period and composition map of the fine mark, with coincident phases the residue phase `τ` of the
source, whose inner carries the window inclusions of `E`. -/
def PositiveTransportPhased : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → 0 < u →
    χ'.ω.case = .a → ∀ (τ : ℕ) (J : Diagram),
    PositivePhaseData χ.ω.E χ'.period.toNat u R τ J →
      ∃ ν : MarkedInner, ν.IsLegalNonempty ∧ ν.period = χ'.ω.period ∧
        compositionMap ν = compositionMap χ'.ω ∧ ν.case = .a ∧ ν.IsPhases τ τ ∧
        (∀ x ∈ betaX χ.ω.E, 0 < x → x < (χ'.period.toNat : ℤ) → x ∈ betaX ν.E) ∧
        ∀ y ∈ betaY ν.E, y < (χ'.period.toNat : ℤ) → y ∈ betaY χ.ω.E

/-- **A transport whose windows hold has the residue phase of the source as its phase**
(statement): the orientation of the comparison is selected by the residue phase of `E`.  Checked
by `scripts/check_transport_phase.py`. -/
def PositivePhaseMatch : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → 0 < u →
    χ'.ω.case = .a → ∀ (τ : ℕ) (J : Diagram),
    PositivePhaseData χ.ω.E χ'.period.toNat u R τ J →
      ∀ ν : MarkedInner, (ν = χ'.ω ∨ ν = χ'.ω.rotate) → ν.IsLegal → ν.period = χ'.ω.period →
        (∀ x ∈ betaX χ.ω.E, 0 < x → x < (χ'.period.toNat : ℤ) → x ∈ betaX ν.E) →
        (∀ y ∈ betaY ν.E, y < (χ'.period.toNat : ℤ) → y ∈ betaY χ.ω.E) → ν.IsPhases τ τ

/-- The fine mark of a positive width is legal with a nonempty lower copy. -/
theorem fine_isLegalNonempty {F H : Diagram} {χ χ' : Chart} {k b u : ℕ}
    (hyp : FullImageHyp F H χ χ' k b u) (hu : 0 < u) : χ'.ω.IsLegalNonempty := by
  obtain ⟨-, hχ', -, -, -, -, -, -, -, -, hw, -⟩ := hyp
  refine ⟨hχ'.2.2.2, ?_⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have : χ'.ω.width = 0 := by
    unfold MarkedInner.width; rw [hne]; simp [span, contents]
  omega

/-- **The transported fine mark with its phase**, from the end windows and the phase match. -/
theorem positiveTransportPhased_of_match (hM : PositivePhaseMatch) : PositiveTransportPhased := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca τ J hph
  obtain ⟨ν, hν, hνl, hνp, hX, hY⟩ :=
    positive_endWindowsT n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  have hη := fine_isLegalNonempty hyp hu
  have hphν := hM n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca τ J hph ν hν hνl hνp
    hX hY
  rcases hν with rfl | rfl
  · exact ⟨_, hη, rfl, rfl, hca, hphν, hX, hY⟩
  · exact ⟨_, hη.rotate, rfl, compositionMap_rotate _, by rw [rotate_case, hca]; rfl, hphν,
      hX, hY⟩

/-- **The `h`-coordinate calibration of the positive section against the transported fine mark**
(statement): the calibration of `PositiveCalibrationStatementU` with the inner of `ν` in place of
the inner of the fine mark. -/
def PositiveCalibrationStatementT : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → 0 < u →
    χ'.ω.case = .a → ∀ (τ : ℕ) (J : Diagram),
    PositivePhaseData χ.ω.E χ'.period.toNat u R τ J →
    ∀ ν : MarkedInner, ν.IsLegalNonempty → ν.period = χ'.ω.period →
      compositionMap ν = compositionMap χ'.ω → ν.case = .a → ν.IsPhases τ τ →
    ∃ D : Lambda, D ≠ 0 ∧ ∀ (K : Type) (_ : Field K) (_ : CharZero K) (φ₀ : Lambda →+* K),
      φ₀ D ≠ 0 → ∃ (g l : K⟦X⟧) (ξ : K), ξ ≠ 0 ∧
        l = sectionLow χ'.period.toNat (rawSeries φ₀) g ∧
        PositiveNative χ'.period.toNat τ (betaX ν.E) (betaY ν.E) g l ∧
        ∀ (hq : χ'.period.toNat ≠ 0) (Y S : K⟦X⟧), constantCoeff Y = 1 → constantCoeff S = 1 →
          ∀ j : ℕ+, evalSeries (positiveSectionH χ'.period.toNat hq τ g l Y S)
            (compositionMap ν (X j)) = ξ ^ (j : ℕ) * coeff (j : ℕ) Y

/-- **The ordinary-(a) positive source section**, against the transported fine mark. -/
theorem positiveSourceSectionA_of_calibrationT (hW : PositiveTransportPhased)
    (hC : PositiveCalibrationStatementT) : PositiveSourceSectionA := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca
  obtain ⟨τ, J, hph⟩ := positiveResidueLists_ab n F H χ χ' k b u P L R hset hyp hR hdata hdist
    hnc hu
  have hJc : IsConnectedSkew J := hph.connJ
  have hRspan : (R : ℕ) = span J := hph.spanJ.symm
  refine ⟨J, hJc, hph.spanJ, ?_⟩
  intro c r hc hr hs K _ φ h0 hφc
  obtain ⟨-, cJ, hlastJ, hrowsJ, htopJ⟩ := exists_section_coframe hJc hRspan hc hr hs φ h0 hφc
  have : CharZero K := charZero_of_injective_ringHom (f := φ.comp (MvPolynomial.C : ℚ →+* Lambda))
    (RingHom.injective _)
  obtain ⟨ν, hνl, hνp, hνc, hνa, hνph, hWX, hWY⟩ :=
    hW n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca τ J hph
  obtain ⟨D, hD, hcal⟩ := hC n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca τ J hph
    ν hνl hνp hνc hνa hνph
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
    rw [← hνc, hψcal hq.ne' (rawSeries φ) (coframeSeries (cellProfile J).2 cJ) hY1 hS1 j,
      coeff_rawSeries, hh_pnat]

/-- **`prop:noncell-realization`, ordinary-(a) positive branch**, against the transported fine
mark. -/
theorem positiveNoncellRealizationA_of_calibrationT (hW : PositiveTransportPhased)
    (hC : PositiveCalibrationStatementT) : PositiveNoncellRealizationA :=
  positive_noncell_realization_of_sectionA (positiveSourceSectionA_of_calibrationT hW hC)

/-- **The positive-mark branch**, against the transported fine mark. -/
theorem positiveNoncellRealization_finalT (hW : PositiveTransportPhased)
    (hC : PositiveCalibrationStatementT) : PositiveNoncellRealization :=
  positiveCaseBReduction (positiveNoncellRealizationA_of_calibrationT hW hC)

/-- **The core lift**, from the transported fine mark with its phase and the calibration on its
inner. -/
theorem noncellCoreLift_finalT (hW : PositiveTransportPhased)
    (hC : PositiveCalibrationStatementT) : NoncellCoreLift :=
  noncellCoreLift_of_branches emptyNoncellRealization (positiveNoncellRealization_finalT hW hC)

/-- **The core lift**, from the phase match and the calibration. -/
theorem noncellCoreLift_finalT' (hM : PositivePhaseMatch)
    (hC : PositiveCalibrationStatementT) : NoncellCoreLift :=
  noncellCoreLift_finalT (positiveTransportPhased_of_match hM) hC

end SkewRibbonPeriod
