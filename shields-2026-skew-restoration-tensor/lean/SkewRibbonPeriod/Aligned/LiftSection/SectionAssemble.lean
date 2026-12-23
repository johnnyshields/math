-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionAssemble.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionAssemble.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionAssemble.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.SectionRealization
import SkewRibbonPeriod.Aligned.LiftSection.SectionResidue
import SkewRibbonPeriod.Aligned.LiftSection.SectionCoframe

/-!
# The empty source section

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:empty-section`): the section `G† = g - 1 + S(z^q)`,
`H† = (l - 1 + Y(z^q) S(z^q))/G†` with `S` the complete coframe of the section diagram `J` and `Y`
the raw labels of `φ` has `ψ = [z^m] H†` killing the source Schur function `s_E`, and carries
`Φ_η(h_j)` to `ξ^j φ(h_j)`.

`EndWindowLists` is the list-level content of `lem:conormal-caps` that the section consumes: the
source lists of `E` below `q` lie in those of `U` and the lower list of `U` lies in that of `E`.
`emptySourceSection_of_windows` derives `EmptySourceSection` from it.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing SkewMarkedFactor MvPolynomial

/-- **The end windows at list level** (statement; `lem:conormal-caps`).  In the empty-mark branch of
the noncell realization, the entries of the upper list of the source `E` strictly between `0` and
`q` are entries of the upper list of the fine inner `U`, and the lower list of `U` is contained in
that of `E`. -/
def EndWindowLists : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → u = 0 →
    (∀ x ∈ betaX χ.ω.E, 0 < x → x < (χ'.period.toNat : ℤ) → x ∈ betaX χ'.ω.E) ∧
      (∀ y ∈ betaY χ'.ω.E, y ∈ betaY χ.ω.E)

section Explicit

variable {K : Type*} [Field K] [Algebra ℚ K] {nE q : ℕ} {PE : Profile nE}

/-- **The empty section with its coframe exposed.**  The lower coframe `c` of `E` at the low labels
`φ₀` gives a section whose low labels are `φ₀`, whose coframe data satisfy `SectionData`, and which
sends the source determinant of each row probe to `ξ^j Y_j`. -/
theorem empty_section_explicit (hq : 0 < q) (hPE0 : PE.xi 0 = q) (φ₀ : Lambda →+* K)
    (hdet : ((properMatrix PE).map φ₀).det ≠ 0) (Y S : K⟦X⟧) (hY : constantCoeff Y = 1)
    (hS : constantCoeff S = 1) :
    ∃ c : Fin (nE + 1) → K, c (Fin.last nE) = 1 ∧
      SectionData q (Finset.univ.image PE.xi) (Finset.univ.image PE.zeta)
        (coframeSeries PE c) (sectionLow q (rawSeries φ₀) (coframeSeries PE c)) ∧
      (∀ m : ℕ, m < q → coeff m (emptySectionH q hq.ne' (coframeSeries PE c)
        (sectionLow q (rawSeries φ₀) (coframeSeries PE c)) Y S) = φ₀ (hh m)) ∧
      ∀ {n j : ℕ} (P : Profile n), 1 ≤ j →
        ProbeShape P q j (Finset.univ.image PE.xi) (Finset.univ.image PE.zeta) →
        evalSeries (emptySectionH q hq.ne' (coframeSeries PE c)
          (sectionLow q (rawSeries φ₀) (coframeSeries PE c)) Y S) P.schur =
          ((-1) ^ nE * ((properMatrix PE).map φ₀).det) ^ j * coeff j Y := by
  obtain ⟨c, hlast, hrows⟩ := exists_coframe PE φ₀ hdet
  have hd := sectionData_of_solution hq hPE0 φ₀ c hlast hrows
  set g := coframeSeries PE c
  set l := sectionLow q (rawSeries φ₀) g
  set H := emptySectionH q hq.ne' g l Y S with hH
  have hq' : q ≠ 0 := hq.ne'
  have hlow : ∀ m : ℕ, m < q → coeff m H = φ₀ (hh m) := by
    intro m hm
    rw [hH, emptySectionH_low hq' hd.g1 hd.l1 hY hS hm, coeff_rawSeries]
  have hH0 : constantCoeff H = 1 := emptySectionH_const hq' hd.g1 hd.l1 hY hS
  have hψ : ∀ m : ℤ, m < q → evalSeries H (hh m) = φ₀ (hh m) := by
    intro m hm
    rw [evalSeries_hh hH0]
    by_cases h0 : m < 0
    · rw [if_pos h0, hh_of_neg h0, map_zero]
    · rw [if_neg h0]
      have hm' : m.toNat < q := by omega
      have : m = (m.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      rw [hlow _ hm']
      conv_rhs => rw [this]
  refine ⟨c, hlast, hd, hlow, fun {n j} P hj hs => ?_⟩
  have key := eval_schur_probe (P := P) hq' hs hd hj hY hS
  obtain ⟨hn, hdet2⟩ := det_probe_eq hq hj hPE0 hs (evalSeries H)
  have hAE : (properMatrix PE).map (evalSeries H) = (properMatrix PE).map φ₀ := by
    ext i i'
    simp only [properMatrix, Matrix.map_apply, jtMatrix, Matrix.of_apply, Function.comp]
    refine hψ _ ?_
    have h1 : PE.xi i.succ < q := by
      have := PE.xi_strictAnti (Fin.succ_pos i); rw [hPE0] at this; exact this
    have h2 := PE.zeta_nonneg i'.castSucc
    omega
  rw [key, hdet2, hAE]
  have hpow : ((-1 : K)) ^ n = ((-1) ^ nE) ^ j := by
    rw [hn, ← pow_mul, mul_comm]
  rw [hpow, mul_pow]

end Explicit

/-- **The empty source section from the end windows.** -/
theorem emptySourceSection_of_windows (hW : EndWindowLists) : EmptySourceSection := by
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
  obtain ⟨hW1, hW2⟩ := hW n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  obtain ⟨hχp, hχ'p, hFc, hHc, -, -, -, -, -, -, hu', -, -⟩ := hyp
  have hηl : χ'.ω.IsLegal := hχ'p.2.2.2
  have hemp : χ'.ω.IsEmptyMark := isEmptyMark_of_width hηl.1 (by rw [hu', hu])
  obtain ⟨hq, hPU0, -⟩ := probeShape_rowProbe hηl hemp (j := 1) le_rfl
  set q : ℕ := χ'.ω.period.toNat with hqdef
  have hqc : χ'.period.toNat = q := rfl
  rw [hqc] at hRes hW1
  rw [hqc] at hXJ hYJ
  have hE : IsConnectedSkew χ.ω.E := hχp.2.2.2.1.1
  have hU : IsConnectedSkew χ'.ω.E := hηl.1.1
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
  have hS : constantCoeff (coframeSeries PJ cJ) = 1 := constantCoeff_coframeSeries PJ cJ hlastJ
  obtain ⟨c, hlast, hd, hlow, hprobe⟩ :=
    empty_section_explicit hq hPU0 φ₀ hdet0 (rawSeries φ) (coframeSeries PJ cJ) hY hS
  have hξ : ((-1 : K) ^ (cellProfile χ'.ω.E).1 * ((properMatrix PU).map φ₀).det) ≠ 0 :=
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
    obtain ⟨-, -, hs⟩ := probeShape_rowProbe hηl hemp (j := (j : ℕ)) j.pos
    have hD : IsConnectedSkew (rowCells 0 ((j : ℕ) : ℤ)) :=
      isConnectedSkew_rowCells (by exact_mod_cast j.pos)
    rw [compositionMap_X_of_empty hemp.1,
      cellSchur_of_isConnectedSkew (hηl.isConnectedSkew_compose hD),
      hprobe _ j.pos hs, coeff_rawSeries, hh_pnat]

/-- **`prop:noncell-realization`, empty-mark branch**, from the end windows. -/
theorem emptyNoncellRealization_of_windows (hW : EndWindowLists) : EmptyNoncellRealization :=
  empty_noncell_realization_of_section (emptySourceSection_of_windows hW)

end SkewRibbonPeriod
