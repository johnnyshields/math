/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.SectionAssemble
import SkewRibbonPeriod.Aligned.LiftSection.WindowCompose
import SkewRibbonPeriod.ClassQuotient.ClassQuotient

/-!
# The empty source section from a literal composite

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:empty-section`, `lem:conormal-caps`).

The empty-mark section sees the source `E` only through its Schur function.  If
`s_E = s_{η ∘ J}` for a connected `J` of span `R = k + b`, with `η` the empty fine mark, the
section is built from the literal composite `η ∘ J`, whose end windows against the inner `η.E`
hold by `window_compose_self` and whose residue lists are `q` times those of `J`.
`SubstituteSource` is that Schur equality; `emptySourceSection_of_substitute` derives
`EmptySourceSection` from it, and `substituteSource_of_fullFibers` derives it from the class
quotient when the class of the source parent has full source-minimal fibers.

**Differs from the paper's route.**  The paper applies the section to the lists of the original
source `E` (with its common betas); here `E` is replaced by `η ∘ J` of the same Schur function.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing SkewMarkedFactor MvPolynomial

/-- **The source is Schur-equal to a literal composite of the fine mark** (statement;
`prop:class-quotient` for the source chart itself). -/
def SubstituteSource : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → u = 0 →
    ∃ J : Diagram, IsConnectedSkew J ∧ span J = R ∧
      cellSchur χ.ω.E = cellSchur (χ'.ω.compose J)

/-- **The substitute source from the class quotient.**  If the Schur class of the source parent
has full source-minimal fibers, the class quotient applies to the source chart itself. -/
theorem substituteSource_of_fullFibers
    (hfull : ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ),
      AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → ¬ DistinctPhases χ'.ω →
      u = 0 → FullFibers (cellSchur χ.parent)) : SubstituteSource := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  have hfull' := hfull n F H χ χ' k b u hset hyp hdist hu
  obtain ⟨hJ, -, hn, -⟩ := hset
  obtain ⟨hχ, hχ', hF, hH, hs, -, -, hk, hp, hw, hu', hbk, -⟩ := hyp
  have hJB : JointBelow n := hJ.toJointBelow
  have hpar : ∀ {X : Diagram} {φ : Chart}, φ.IsChartOf X → cellSchur φ.parent = cellSchur X := by
    intro X φ hφ
    obtain ⟨t, rfl⟩ := hφ
    rw [cellSchur_translate]
  have hcardF : χ.parent.card = n := by
    obtain ⟨t, ht⟩ := hF
    have h1 := congrArg Finset.card ht
    rw [SkewGluing.card_translate] at h1
    omega
  have hq0 : 0 < χ'.period := hχ'.2.2.2.period_pos
  obtain ⟨J, hJc, hJs, hSch⟩ := class_quotient hJB hχ hχ' hcardF.le
    (by rw [hpar hF, hpar hH]; exact hs) hfull' hk hp hbk (by
      rw [hw]
      change ((b * χ'.period.toNat + u : ℕ) : ℤ) = b * χ'.period + (χ'.ω.width : ℤ)
      rw [hu', hu]
      push_cast
      rw [Int.toNat_of_nonneg hq0.le])
  exact ⟨J, hJc, by rw [hJs, ← hR], hSch⟩

/-- **The empty source section from a literal composite.** -/
theorem emptySourceSection_of_substitute (hS : SubstituteSource) : EmptySourceSection := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  obtain ⟨J', hJ'c, hJ'span, hSch⟩ := hS n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  have hRspan : (R : ℕ) = span J' := hJ'span.symm
  refine ⟨J', hJ'c, hJ'span, ?_⟩
  intro c r hc hr hs K _ φ h0 hφc
  obtain ⟨hdetJ, cJ, hlastJ, hrowsJ, htopJ⟩ :=
    exists_section_coframe hJ'c hRspan hc hr hs φ h0 hφc
  have : CharZero K := charZero_of_injective_ringHom (f := φ.comp (MvPolynomial.C : ℚ →+* Lambda))
    (RingHom.injective _)
  obtain ⟨hχp, hχ'p, hFc, hHc, -, -, -, -, -, -, hu', -, -⟩ := hyp
  have hηl : χ'.ω.IsLegal := hχ'p.2.2.2
  have hemp : χ'.ω.IsEmptyMark := isEmptyMark_of_width hηl.1 (by rw [hu', hu])
  have hLE : χ'.ω.IsLegalEmpty := ⟨hηl, hemp.1⟩
  obtain ⟨hq, hPU0, -⟩ := probeShape_rowProbe hηl hemp (j := 1) le_rfl
  set q : ℕ := χ'.ω.period.toNat with hqdef
  have hpc : ((q : ℕ) : ℤ) = χ'.ω.period := hηl.period_toNat_cast
  have hU : IsConnectedSkew χ'.ω.E := hηl.1.1
  have hE' : IsConnectedSkew (χ'.ω.compose J') := hηl.isConnectedSkew_compose hJ'c
  have hspU : (span χ'.ω.E : ℤ) = χ'.ω.period := (MarkedInner.IsLegalEmpty.span_eq hLE)
  obtain ⟨hW1, hW2⟩ := window_compose_self hLE hJ'c hspU
  set PU := (cellProfile χ'.ω.E).2 with hPU
  set PJ := (cellProfile J').2 with hPJ
  have hdetne : (properMatrix PU).det ≠ 0 :=
    det_jtMatrix_ne_zero PU.minor_strictAnti.1 PU.minor_strictAnti.2
      (fun i => PU.zeta_le_xi_succ i)
  obtain ⟨φ₀, hφ₀⟩ := exists_specialization_ne_zero (K := K) hdetne
  have hdet0 : ((properMatrix PU).map φ₀).det ≠ 0 := by
    have : ((properMatrix PU).map φ₀).det = φ₀ (properMatrix PU).det :=
      (RingHom.map_det φ₀ _).symm
    rw [this]; exact hφ₀
  have hY : constantCoeff (rawSeries φ) = 1 := constantCoeff_rawSeries φ
  have hS' : constantCoeff (coframeSeries PJ cJ) = 1 := constantCoeff_coframeSeries PJ cJ hlastJ
  obtain ⟨c, hlast, hd, hlow, hprobe⟩ :=
    empty_section_explicit hq hPU0 φ₀ hdet0 (rawSeries φ) (coframeSeries PJ cJ) hY hS'
  have hξ : ((-1 : K) ^ (cellProfile χ'.ω.E).1 * ((properMatrix PU).map φ₀).det) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hdet0
  refine ⟨evalSeries (emptySectionH q hq.ne' (coframeSeries PU c)
    (sectionLow q (rawSeries φ₀) (coframeSeries PU c)) (rawSeries φ) (coframeSeries PJ cJ)),
    _, hξ, ?_, ?_⟩
  · rw [hSch, cellSchur_of_isConnectedSkew hE']
    have hPE0 : (cellProfile (χ'.ω.compose J')).2.xi 0 = (R : ℤ) * (q : ℤ) := by
      rw [xi_zero_eq_span hE', span_compose_empty_int hLE hJ'c, ← hpc, ← hRspan]
    refine source_vanishing (PE := (cellProfile (χ'.ω.compose J')).2) PJ hq R.pos hPE0
      (by rw [hPJ, xi_zero_eq_span hJ'c, hRspan]) φ cJ hlastJ hrowsJ htopJ hd
      (fun x hx h0 hlt => hW1 x hx h0 (by rw [← hpc]; exact hlt)) hW2 ?_ ?_
    · intro x hx hdv
      obtain ⟨x', hx', rfl⟩ := (residue_betaX_compose hLE hJ'c x).1 ⟨hx, by rw [← hpc]; exact hdv⟩
      rw [← hpc, Int.mul_ediv_cancel_left _ (by exact_mod_cast hq.ne')]
      exact hx'
    · intro y hy
      have := ((residue_betaY_compose hLE hJ'c _).2 ⟨y, hy, rfl⟩).1
      rw [← hpc] at this
      exact this
  · intro j
    obtain ⟨-, -, hs⟩ := probeShape_rowProbe hηl hemp (j := (j : ℕ)) j.pos
    have hD : IsConnectedSkew (rowCells 0 ((j : ℕ) : ℤ)) :=
      isConnectedSkew_rowCells (by exact_mod_cast j.pos)
    rw [compositionMap_X_of_empty hemp.1,
      cellSchur_of_isConnectedSkew (hηl.isConnectedSkew_compose hD),
      hprobe _ j.pos hs, coeff_rawSeries, hh_pnat]

/-- **`prop:noncell-realization`, empty-mark branch**, from the literal-composite source. -/
theorem emptyNoncellRealization_of_substitute (hS : SubstituteSource) :
    EmptyNoncellRealization :=
  empty_noncell_realization_of_section (emptySourceSection_of_substitute hS)

end SkewRibbonPeriod
