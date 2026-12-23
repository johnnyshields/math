-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/TransportAssemble.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/TransportAssemble.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/TransportAssemble.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.SectionAssemble

/-!
# The empty source section from transported end windows

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:empty-section`, `lem:conormal-caps`).

`EndWindowListsT` states the end windows of `lem:conormal-caps` against one permitted transport
`U*` of the marked inner: a connected `U*` of the period of the fine mark whose empty mark has the
same row map `Φ_η`.  The windows hold for the original `U` only up to the half-turn of a factor of
`U`, since every hypothesis is invariant under the half-turn of the source chart while the windows
of the half-turn are not those of `U`.  `emptySourceSection_of_transport` derives
`EmptySourceSection` from it: the section needs `E` only through its lists and `s_E`, and the fine
mark only through the row map `Φ_η` and the lists of its inner.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing SkewMarkedFactor MvPolynomial

/-- **The end windows against a transported inner** (statement; `lem:conormal-caps`).  In the
empty-mark branch of the noncell realization there is a connected `U*` of span the period `q` of
the fine mark, with the same row map as the fine mark, whose upper list contains the entries of
the upper list of the source `E` strictly between `0` and `q` and whose lower list lies in that
of `E`. -/
def EndWindowListsT : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → u = 0 →
    ∃ U : Diagram, IsConnectedSkew U ∧ (span U : ℤ) = χ'.period ∧
      (∀ j : ℕ+, cellSchur ((emptyMarkH U).compose (rowCells 0 ((j : ℕ) : ℤ))) =
        cellSchur (χ'.ω.compose (rowCells 0 ((j : ℕ) : ℤ)))) ∧
      (∀ x ∈ betaX χ.ω.E, 0 < x → x < (χ'.period.toNat : ℤ) → x ∈ betaX U) ∧
      (∀ y ∈ betaY U, y ∈ betaY χ.ω.E)

/-- **The empty source section from the transported end windows.** -/
theorem emptySourceSection_of_transport (hW : EndWindowListsT) : EmptySourceSection := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  obtain ⟨J, hJc, hJs, hRes⟩ := empty_source_residueData hset hyp hdist hu
  obtain ⟨J', hJ'c, hJ'span, -, -, hXJ, hYJ⟩ := exists_section_diagram hRes
  have hRspan : (R : ℕ) = span J' := by rw [hJ'span, hR]
  refine ⟨J', hJ'c, hJ'span.trans hR.symm, ?_⟩
  intro c r hc hr hs K _ φ h0 hφc
  obtain ⟨hdetJ, cJ, hlastJ, hrowsJ, htopJ⟩ :=
    exists_section_coframe hJ'c hRspan hc hr hs φ h0 hφc
  haveI : CharZero K := charZero_of_injective_ringHom (f := φ.comp (MvPolynomial.C : ℚ →+* Lambda))
    (RingHom.injective _)
  obtain ⟨U, hU, hUspan, hUrow, hW1, hW2⟩ :=
    hW n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  obtain ⟨hχp, hχ'p, hFc, hHc, -, -, -, -, -, -, hu', -, -⟩ := hyp
  have hηl : χ'.ω.IsLegal := hχ'p.2.2.2
  have hη'l : (emptyMarkH U).IsLegal := emptyMarkH_isLegal hU
  have hemp' : (emptyMarkH U).IsEmptyMark := ⟨rfl, rfl, rfl⟩
  have hqU : (emptyMarkH U).period.toNat = χ'.period.toNat := by
    have h1 : (emptyMarkH U).period = (span U : ℤ) := (MarkedInner.IsLegalEmpty.span_eq (ω := emptyMarkH U) ⟨emptyMarkH_isLegal hU, rfl⟩).symm
    rw [h1, hUspan]
  obtain ⟨hq0, hPU00, -⟩ := probeShape_rowProbe hη'l hemp' (j := 1) le_rfl
  set q : ℕ := χ'.period.toNat with hqdef
  have hq : 0 < q := by rw [← hqU]; exact hq0
  have hPU0 : (cellProfile U).2.xi 0 = (q : ℤ) := by
    have h := hPU00
    rw [hqU] at h
    exact h
  rw [hqdef] at hRes
  rw [hqdef] at hXJ hYJ
  have hE : IsConnectedSkew χ.ω.E := hχp.2.2.2.1.1
  set PU := (cellProfile U).2 with hPU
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
  have hS : constantCoeff (coframeSeries PJ cJ) = 1 := constantCoeff_coframeSeries PJ cJ hlastJ
  obtain ⟨c, hlast, hd, hlow, hprobe⟩ :=
    empty_section_explicit hq hPU0 φ₀ hdet0 (rawSeries φ) (coframeSeries PJ cJ) hY hS
  have hξ : ((-1 : K) ^ (cellProfile U).1 * ((properMatrix PU).map φ₀).det) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hdet0
  refine ⟨evalSeries (emptySectionH q hq.ne' (coframeSeries PU c)
    (sectionLow q (rawSeries φ₀) (coframeSeries PU c)) (rawSeries φ) (coframeSeries PJ cJ)),
    _, hξ, ?_, ?_⟩
  · rw [cellSchur_of_isConnectedSkew hE]
    have hPE0 : (cellProfile χ.ω.E).2.xi 0 = (R : ℤ) * (q : ℤ) := by
      rw [xi_zero_eq_span hE, hRes.spanE, ← hR]
      push_cast
      ring
    refine source_vanishing (PE := (cellProfile χ.ω.E).2) PJ hq R.pos hPE0
      (by rw [hPJ, xi_zero_eq_span hJ'c, hRspan]) φ cJ hlastJ hrowsJ htopJ hd
      (fun x hx h0 hlt => hW1 x hx h0 hlt) hW2 ?_ ?_
    · intro x hx hdv
      exact (hXJ (x / (χ'.period.toNat : ℤ))).2 ⟨x, hx, hdv, rfl⟩
    · intro y hy
      obtain ⟨w, hw, hdv, rfl⟩ := (hYJ y).1 hy
      rw [Int.mul_ediv_cancel' hdv]; exact hw
  · intro j
    obtain ⟨-, -, hs⟩ := probeShape_rowProbe hη'l hemp' (j := (j : ℕ)) j.pos
    have hD : IsConnectedSkew (rowCells 0 ((j : ℕ) : ℤ)) :=
      isConnectedSkew_rowCells (by exact_mod_cast j.pos)
    have hemp : χ'.ω.IsEmptyMark := isEmptyMark_of_width hηl.1 (by rw [hu', hu])
    rw [compositionMap_X_of_empty hemp.1, ← hUrow j,
      cellSchur_of_isConnectedSkew (hη'l.isConnectedSkew_compose hD)]
    rw [hqU] at hs
    have hs' : ProbeShape (cellProfile ((emptyMarkH U).compose (rowCells 0 ((j : ℕ) : ℤ)))).2 q
        (j : ℕ) (Finset.univ.image (cellProfile U).2.xi)
        (Finset.univ.image (cellProfile U).2.zeta) := hs
    rw [hprobe _ j.pos hs', coeff_rawSeries, hh_pnat]

/-- **`prop:noncell-realization`, empty-mark branch**, from the transported end windows. -/
theorem emptyNoncellRealization_of_transport (hW : EndWindowListsT) : EmptyNoncellRealization :=
  empty_noncell_realization_of_section (emptySourceSection_of_transport hW)

end SkewRibbonPeriod
