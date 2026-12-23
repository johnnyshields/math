-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/ProbeSmall.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/ProbeSmall.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/ProbeSmall.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.ProbeNormalizer
import SkewRibbonRecognition.Reduction.DominoProbeProof

/-!
# Proof of the domino probe, outer with two cells

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "Why the remaining original outer has two cells" (`sec:reduction`,
`rt:domino-probe`): "For a two-cell original outer, it also holds when the opposite domino probe is
strictly smaller than the original parent."

At two cells the recovered outer and the full normalizer are determined by the parent; the image of
the opposite domino is then `Φ(p₁²) - Φ(Q)`, the same for both charts, and the argument of the
three-cell case applies to the opposite domino probe.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod MvPolynomial

theorem isDomino_row2 : IsDomino Comparison.row2 := by
  refine ⟨0, Or.inl ?_⟩
  rw [SkewGluing.translate_zero, rowTwo_eq]; rfl

theorem isDomino_col2 : IsDomino col2 := by
  refine ⟨(1, 0), Or.inr ?_⟩
  ext ⟨a, b⟩
  rw [mem_translate, antitranspose_rowTwo]
  simp only [col2, Finset.mem_insert, Finset.mem_singleton, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

/-- A domino of a ribbon of two cells is the ribbon. -/
theorem ribbon_two_isDomino {D : Diagram} (hD : IsRibbon D) (h2 : D.card = 2) : IsDomino D := by
  have h := prefix_domino hD (by omega)
  have hspan : (span D : ℤ) = maxContent D - minContent D + 1 := span_eq_of_isConnectedSkew hD.1
  have hcard : (D.card : ℤ) = span D := by rw [hD.2]
  have hfil : D.filter (fun x => content x ≤ minContent D + 1) = D := by
    refine Finset.filter_true_of_mem fun x hx => ?_
    have := le_maxContent (mem_contents_of_mem hx : content x ∈ contents D)
    omega
  rw [hfil] at h
  exact h

/-- The complementary domino: the two dominoes' functions add up to `h₁²`. -/
theorem oppositeDomino_spec {D : Diagram} (hD : IsDomino D) :
    IsDomino (oppositeDomino D) ∧
      cellSchur D + cellSchur (oppositeDomino D) = hPos 1 ^ 2 := by
  have h2 : (elem 2 : Lambda) = hPos 1 ^ 2 - hPos 2 := by
    rw [elem_two_eq, pPoly_one]
  have hc2 : cellSchur col2 = elem 2 := by
    obtain ⟨t, h⟩ := isDomino_col2
    rcases h with h | h
    · exfalso
      have h0 : ((0 : ℤ), (0 : ℤ)) ∈ col2 := by simp [col2]
      have h1 : ((1 : ℤ), (0 : ℤ)) ∈ col2 := by simp [col2]
      rw [h, mem_translate, rowTwo_eq] at h0 h1
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub,
        Prod.snd_sub] at h0 h1
      omega
    · rw [h, cellSchur_translate, cellSchur_antitranspose, cellSchur_rowTwo', schurInvolution_hPos]
  have hr2 : cellSchur Comparison.row2 = hPos 2 := by
    rw [show Comparison.row2 = rowCells 0 2 from by rw [rowTwo_eq]; rfl]
    exact cellSchur_rowTwo'
  unfold oppositeDomino
  by_cases hrow : IsRowDiagram D
  · rw [if_pos hrow]
    refine ⟨isDomino_col2, ?_⟩
    obtain ⟨t, h | h⟩ := hD
    · rw [h, cellSchur_translate, cellSchur_rowTwo', hc2, h2]; ring
    · exfalso
      obtain ⟨r, hr⟩ := hrow
      have h0 : (t.1, t.2) ∈ D := by
        rw [h, mem_translate, antitranspose_rowTwo]
        simp [Prod.ext_iff]
      have h1 : (t.1 - 1, t.2) ∈ D := by
        rw [h, mem_translate, antitranspose_rowTwo]
        simp [Prod.ext_iff]
      have e0 := hr _ h0
      have e1 := hr _ h1
      simp only at e0 e1
      omega
  · rw [if_neg hrow]
    refine ⟨isDomino_row2, ?_⟩
    obtain ⟨t, h | h⟩ := hD
    · exfalso
      apply hrow
      refine ⟨t.1, fun x hx => ?_⟩
      rw [h, mem_translate, rowTwo_eq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub,
        Prod.snd_sub] at hx
      omega
    · rw [h, cellSchur_translate, cellSchur_antitranspose, cellSchur_rowTwo', hr2,
        schurInvolution_hPos]
      rw [h2]; ring

theorem finish_ordinary_marks {χ ψ : Chart} {H : Diagram} (hψ : ψ.IsProperLegal)
    (cH : ψ.IsChartOf H) (hQ : adjustedOuter χ = adjustedOuter ψ) {ω' : MarkedInner}
    {δ : ℤ × ℤ} (hω' : ω' = χ.ω ∨ ω' = χ.ω.rotate) (hE : ω'.E = translate δ ψ.ω.E)
    (hr : ω' = ψ.ω.translate δ ∨
      (0 < ψ.ω.width ∧
        ((ψ.ω.case = .a ∧ ω'.case = .b ∧ ψ.ω.v = ω'.v + eCell) ∨
          (ψ.ω.case = .b ∧ ω'.case = .a ∧ ω'.v = ψ.ω.v + eCell))))
    (hoχ : χ.ω.IsOrdinary) (hoψ : ψ.ω.IsOrdinary) : MainFiber H χ := by
  obtain ⟨ha1, hb1⟩ := case_of_marks hω'
  unfold adjustedOuter at hQ
  refine mainFiber_of_marks hψ cH hω' hE hr (fun hA => ?_) (fun hn => ?_)
  · have hcase : ψ.ω.case = χ.ω.case := by
      rw [hA] at ha1 hb1
      have h1 : (ψ.ω.translate δ).case = ψ.ω.case := rfl
      rw [h1] at ha1 hb1
      cases hc : χ.ω.case <;> cases hc' : ψ.ω.case <;> simp_all [AttachCase.IsMixed, MarkedInner.IsOrdinary]
    rw [hcase] at hQ
    split_ifs at hQ
    · exact (schurInvolution_involutive.injective hQ).symm
    · exact hQ.symm
  · obtain ⟨-, ⟨ha, hb, -⟩ | ⟨ha, hb, -⟩⟩ := hr.resolve_left hn
    · have hχb : χ.ω.case = .b := hb1.mp hb
      have hψb : ψ.ω.case ≠ .b := by rw [ha]; simp
      rw [if_pos hχb, if_neg hψb] at hQ
      rw [← hQ]
    · have hχa : χ.ω.case = .a := ha1.mp hb
      have hχb : χ.ω.case ≠ .b := by rw [hχa]; simp
      rw [if_neg hχb, if_pos ha] at hQ
      rw [hQ, schurInvolution_involutive]

theorem finish_mixed_marks {χ ψ : Chart} {H : Diagram} (hψ : ψ.IsProperLegal)
    (cH : ψ.IsChartOf H) (hmψ : ψ.ω.case.IsMixed) (hDs : cellSchur χ.D = cellSchur ψ.D)
    {ω' : MarkedInner} {δ : ℤ × ℤ} (hω' : ω' = χ.ω ∨ ω' = χ.ω.rotate)
    (hE : ω'.E = translate δ ψ.ω.E)
    (hr : ω' = ψ.ω.translate δ ∨
      (0 < ψ.ω.width ∧
        ((ψ.ω.case = .a ∧ ω'.case = .b ∧ ψ.ω.v = ω'.v + eCell) ∨
          (ψ.ω.case = .b ∧ ω'.case = .a ∧ ω'.v = ψ.ω.v + eCell)))) : MainFiber H χ := by
  refine mainFiber_of_marks hψ cH hω' hE hr (fun _ => hDs.symm) (fun hn => ?_)
  exfalso
  rcases hr.resolve_left hn with ⟨-, ⟨ha, -⟩ | ⟨ha, -⟩⟩
  · simp [AttachCase.IsMixed, ha] at hmψ
  · simp [AttachCase.IsMixed, ha] at hmψ

theorem schurInvolution_hPos_one_sq : schurInvolution (hPos 1 ^ 2) = hPos 1 ^ 2 := by
  rw [map_pow, schurInvolution_hPos, elem_one, hPos_one]

/-- **`rt:domino-probe`, second clause.** -/
theorem dominoProbeSmall : DominoProbeSmall := by
  intro n F H χ ψ h hp hc2 harea
  have hχ := h.properF
  have hψ := h.properH
  have cF := h.minF.2.1
  have cH := h.minH.2.1
  have hP : cellSchur χ.parent = cellSchur ψ.parent := by
    obtain ⟨t, ht⟩ := cF
    obtain ⟨t', ht'⟩ := cH
    have := h.schur
    rw [ht, ht', cellSchur_translate, cellSchur_translate] at this
    exact this
  have hcat := same_category hχ hψ cF cH h.schur hp
  have hψrib : IsRibbon ψ.D := by
    have := equal_width_ribbon hχ hψ cF cH h.schur hp (ribbon_interior_empty h.ribbon)
    exact isRibbon_of_interior_empty hψ.1 this.2.2
  have hDdom : IsDomino χ.D := ribbon_two_isDomino h.ribbon hc2
  obtain ⟨hDom', hsum⟩ := oppositeDomino_spec hDdom
  have hlt : (χ.ω.compose (oppositeDomino χ.D)).card < n := h.area ▸ harea
  by_cases hm : χ.ω.case.IsMixed
  · have hmψ := hcat.mp hm
    obtain ⟨hE, hDs⟩ := mixed_readout hχ hψ hm hmψ h.ribbon hψrib hp hP
    have hN := mixed_normalizer_eq hχ hψ hm hmψ h.ribbon hψrib hp hP
    have hΦ : compositionMap χ.ω (cellSchur χ.D) = compositionMap ψ.ω (cellSchur χ.D) := by
      rw [compositionMap_cellSchur hχ.2.2.2 hχ.1, hDs,
        compositionMap_cellSchur hψ.2.2.2 hψ.1, hN]
      congr 1
    have h1 : compositionMap χ.ω (hPos 1) = compositionMap ψ.ω (hPos 1) := by
      rw [compositionMap_h_one, compositionMap_h_one, hE]
    have hΦ' : compositionMap χ.ω (cellSchur (oppositeDomino χ.D)) =
        compositionMap ψ.ω (cellSchur (oppositeDomino χ.D)) := by
      have e : ∀ M : Lambda →ₐ[ℚ] Lambda, M (cellSchur (oppositeDomino χ.D)) =
          M (hPos 1) ^ 2 - M (cellSchur χ.D) := by
        intro M
        rw [← map_pow, ← map_sub, ← hsum]; ring_nf
      rw [e, e, h1, hΦ]
    have key : fullNormalizer χ.ω (oppositeDomino χ.D) *
        cellSchur (χ.ω.compose (oppositeDomino χ.D)) =
        fullNormalizer ψ.ω (oppositeDomino χ.D) *
          cellSchur (ψ.ω.compose (oppositeDomino χ.D)) := by
      rw [← compositionMap_cellSchur hχ.2.2.2 hDom'.connected,
        ← compositionMap_cellSchur hψ.2.2.2 hDom'.connected]
      exact hΦ'
    have hmatch := probe_functions_eq hχ.2.2.2 hψ.2.2.2 hp hDom' hDom' key
    obtain ⟨ω', δ, hω', hEm, hr⟩ :=
      probe_marks_of_area h hp hDom' hlt hDom'.connected hmatch
    exact finish_mixed_marks hψ cH hmψ hDs hω' hEm hr
  · have hoψ : ψ.ω.IsOrdinary := fun hh => hm (hcat.mpr hh)
    have hoχ : χ.ω.IsOrdinary := hm
    obtain ⟨hN, hQ, hE⟩ := ordinary_normalizer_eq hχ hψ hoχ hoψ hp hP
    have hQ' : readoutOuter ψ.ω ψ.D = readoutOuter χ.ω χ.D := hQ.symm
    have e1 := readoutMap_outer hχ.2.2.2 hχ.1
    have e2 := readoutMap_outer hψ.2.2.2 hψ.1
    rw [hQ'] at e2
    have hΦ : readoutMap χ.ω (readoutOuter χ.ω χ.D) = readoutMap ψ.ω (readoutOuter χ.ω χ.D) := by
      rw [e1, e2, hN]; congr 1
    have h1 : readoutMap χ.ω (hPos 1) = readoutMap ψ.ω (hPos 1) := by
      rw [← pPoly_one, readoutMap_pPoly_one, readoutMap_pPoly_one, hE]
    have hsum' : readoutOuter χ.ω χ.D + readoutOuter χ.ω (oppositeDomino χ.D) = hPos 1 ^ 2 := by
      unfold readoutOuter
      split_ifs
      · rw [← map_add, hsum, schurInvolution_hPos_one_sq]
      · exact hsum
    have hrmem : readoutOuter χ.ω (oppositeDomino χ.D) = hPos 2 ∨
        readoutOuter χ.ω (oppositeDomino χ.D) = elem 2 := by
      unfold readoutOuter
      split_ifs
      · exact schurInvolution_pair hDom'.cellSchur
      · exact hDom'.cellSchur
    set r := readoutOuter χ.ω (oppositeDomino χ.D) with hrdef
    have hr'mem : (if ψ.ω.case = .b then schurInvolution r else r) = hPos 2 ∨
        (if ψ.ω.case = .b then schurInvolution r else r) = elem 2 := by
      split_ifs
      · exact schurInvolution_pair hrmem
      · exact hrmem
    obtain ⟨DH, hDH, hDHs⟩ := exists_domino_cellSchur _ hr'mem
    have hroutψ : readoutOuter ψ.ω DH = r := by
      unfold readoutOuter
      split_ifs with hb
      · rw [hb] at hDHs; simp only [if_true] at hDHs
        rw [hDHs, schurInvolution_involutive]
      · simp only [hb, if_false] at hDHs
        exact hDHs
    have hΦ' : readoutMap χ.ω r = readoutMap ψ.ω r := by
      have e : ∀ M : Lambda →ₐ[ℚ] Lambda, M r = M (hPos 1) ^ 2 - M (readoutOuter χ.ω χ.D) := by
        intro M
        rw [← map_pow, ← map_sub, ← hsum']; ring_nf
      rw [e, e, h1, hΦ]
    have key : fullNormalizer χ.ω (oppositeDomino χ.D) *
        cellSchur (χ.ω.compose (oppositeDomino χ.D)) =
        fullNormalizer ψ.ω DH * cellSchur (ψ.ω.compose DH) := by
      rw [← readoutMap_outer hχ.2.2.2 hDom'.connected, ← readoutMap_outer hψ.2.2.2 hDH.connected,
        hroutψ]
      exact hΦ'
    have hmatch := probe_functions_eq hχ.2.2.2 hψ.2.2.2 hp hDom' hDH key
    obtain ⟨ω', δ, hω', hEm, hr⟩ :=
      probe_marks_of_area h hp hDom' hlt hDH.connected hmatch
    exact finish_ordinary_marks hψ cH hQ hω' hEm hr hoχ hoψ

end SkewRibbonRecognition
