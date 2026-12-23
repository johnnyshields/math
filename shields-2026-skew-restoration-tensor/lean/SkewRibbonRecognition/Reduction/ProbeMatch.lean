-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/ProbeMatch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/ProbeMatch.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/ProbeMatch.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.ProbeFactor
import SkewRibbonRecognition.Reduction.ProbeMarks
import SkewRibbonRecognition.Reduction.ProbeAgreeMixed
import SkewRibbonPeriod.Faithful.Faithful

/-!
# Matching probes

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "Why the remaining original outer has two cells" (`sec:reduction`,
`rt:domino-probe`): "Newton's identity reads \\(\\Phi(h_2)\\) and \\(\\Phi(e_2)\\) ... Thus both
original parents read the same two probe functions."

From the equality of the images of `p₂` and `p₁²` under the two read-outer maps, the two probe images
`Φ(h₂)`, `Φ(e₂)` agree; each is the product of a low-span normalizer and the function of the
actual domino probe, a connected diagram of span `2p + w`, so the probe functions agree.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod MvPolynomial

/-- **Equal probe images give equal probe functions.** -/
theorem probe_functions_eq {η η' : MarkedInner} (hl : η.IsLegal) (hl' : η'.IsLegal)
    (hper : η.period = η'.period) {D D' : Diagram} (hD : IsDomino D) (hD' : IsDomino D')
    (h : fullNormalizer η D * cellSchur (η.compose D) =
      fullNormalizer η' D' * cellSchur (η'.compose D')) :
    cellSchur (η.compose D) = cellSchur (η'.compose D') := by
  have hp := hl.period_pos
  have hpt : 0 < η.period.toNat := by omega
  have hsX : η.period.toNat ≤ span (η.compose D) := by
    have := MarkedInner.span_compose hD.connected hl
    rw [hD.span] at this
    have hw : 0 ≤ η.width := by exact_mod_cast Nat.zero_le _
    have h1 : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg hp.le
    zify
    omega
  have hsX' : η.period.toNat ≤ span (η'.compose D') := by
    have := MarkedInner.span_compose hD'.connected hl'
    rw [hD'.span] at this
    have hp' := hl'.period_pos
    have hw : 0 ≤ η'.width := by exact_mod_cast Nat.zero_le _
    have h1 : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg hp.le
    rw [← hper] at this
    zify
    omega
  refine connected_factor_eq (hl.isConnectedSkew_compose hD.connected)
    (hl'.isConnectedSkew_compose hD'.connected) hpt hsX hsX'
    (fullNormalizer_mem_supported hl D) ?_ (SkewMarkedFactor.fullNormalizer_ne_zero hl' D') h
  have := fullNormalizer_mem_supported hl' D'
  rwa [← hper] at this

theorem hPos_two_eq : hPos 2 = C (1 / 2 : ℚ) * (pPoly 2 + pPoly 1 ^ 2) := by
  have h2 : pPoly 2 = 2 * hPos 2 - hPos 1 ^ 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, pPoly]
    simp [pPoly_one, pow_two]
  have h3 : (C (1 / 2 : ℚ) : Lambda) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  rw [h2, pPoly_one]
  calc hPos 2 = (C (1 / 2 : ℚ) * 2) * hPos 2 := by rw [h3, one_mul]
    _ = _ := by ring

theorem elem_two_eq : elem 2 = pPoly 1 ^ 2 - hPos 2 := by
  rw [elem_two, pPoly_one, hPos_one, hPos_two]

theorem schurInvolution_pair {r : Lambda} (hr : r = hPos 2 ∨ r = elem 2) :
    schurInvolution r = hPos 2 ∨ schurInvolution r = elem 2 := by
  rcases hr with rfl | rfl
  · right; exact schurInvolution_hPos 2
  · left; exact schurInvolution_elem 2

/-- **Both original parents read the same probe function** (ordinary case). -/
theorem ordinary_probe_match {χ ψ : Chart} (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hoχ : χ.ω.IsOrdinary) (hoψ : ψ.ω.IsOrdinary) (hp : χ.period = ψ.period)
    (hP : cellSchur χ.parent = cellSchur ψ.parent) (hD : IsRibbon χ.D) (h3 : 3 ≤ χ.D.card) :
    ∃ DH : Diagram, IsDomino DH ∧
      cellSchur (χ.ω.compose (probeDomino χ)) = cellSchur (ψ.ω.compose DH) := by
  have hk : 0 < χ.D.card - 2 := by omega
  have agree := ordinary_probe_agree hχ hψ hoχ hoψ hp hP hk hD (by omega)
  have hχo : χ.IsProperOrdinary := ⟨properReadoutLegal_of_properLegal hχ, hoχ⟩
  have hψo : ψ.IsProperOrdinary := ⟨properReadoutLegal_of_properLegal hψ, hoψ⟩
  have hp' : χ.period.toNat = ψ.period.toNat := by rw [hp]
  have rχ := factor_recovery hχo
  have rψ := factor_recovery hψo
  rw [← hP, ← hp'] at rψ
  have hE : cellSchur χ.ω.E = cellSchur ψ.ω.E := rχ.2.1.symm.trans rψ.2.1
  have h1 : readoutMap χ.ω (pPoly 1) = readoutMap ψ.ω (pPoly 1) := by
    rw [readoutMap_pPoly_one, readoutMap_pPoly_one, hE]
  have e : ∀ M : Lambda →ₐ[ℚ] Lambda, M (hPos 2) =
      C (1 / 2 : ℚ) * (M (pPoly 2) + M (pPoly 1) ^ 2) := by
    intro M
    conv_lhs => rw [hPos_two_eq]
    rw [map_mul, map_add, map_pow, MvPolynomial.algHom_C]
    rfl
  have e' : ∀ M : Lambda →ₐ[ℚ] Lambda, M (elem 2) = M (pPoly 1) ^ 2 - M (hPos 2) := by
    intro M
    conv_lhs => rw [elem_two_eq]
    rw [map_sub, map_pow]
  have hh2 : readoutMap χ.ω (hPos 2) = readoutMap ψ.ω (hPos 2) := by
    rw [e, e, agree, h1]
  have hr : ∀ r : Lambda, (r = hPos 2 ∨ r = elem 2) → readoutMap χ.ω r = readoutMap ψ.ω r := by
    intro r hr
    rcases hr with rfl | rfl
    · exact hh2
    · rw [e', e', h1, hh2]
  have hDom : IsDomino (probeDomino χ) := prefix_domino hD (by omega)
  have hrmem : readoutOuter χ.ω (probeDomino χ) = hPos 2 ∨
      readoutOuter χ.ω (probeDomino χ) = elem 2 := by
    unfold readoutOuter
    split_ifs
    · exact schurInvolution_pair hDom.cellSchur
    · exact hDom.cellSchur
  set r := readoutOuter χ.ω (probeDomino χ) with hrdef
  have hr'mem : (if ψ.ω.case = .b then schurInvolution r else r) = hPos 2 ∨
      (if ψ.ω.case = .b then schurInvolution r else r) = elem 2 := by
    split_ifs
    · exact schurInvolution_pair hrmem
    · exact hrmem
  obtain ⟨DH, hDH, hDHs⟩ := exists_domino_cellSchur _ hr'mem
  refine ⟨DH, hDH, ?_⟩
  have hroutψ : readoutOuter ψ.ω DH = r := by
    unfold readoutOuter
    split_ifs with hb
    · rw [hb] at hDHs; simp only [if_true] at hDHs
      rw [hDHs, schurInvolution_involutive]
    · simp only [hb, if_false] at hDHs
      exact hDHs
  have key : fullNormalizer χ.ω (probeDomino χ) * cellSchur (χ.ω.compose (probeDomino χ)) =
      fullNormalizer ψ.ω DH * cellSchur (ψ.ω.compose DH) := by
    rw [← readoutMap_outer hχ.2.2.2 hDom.connected, ← readoutMap_outer hψ.2.2.2 hDH.connected,
      hroutψ]
    exact hr r hrmem
  exact probe_functions_eq hχ.2.2.2 hψ.2.2.2 hp hDom hDH key

/-- **Both original parents read the same probe function** (mixed case). -/
theorem mixed_probe_match {χ ψ : Chart} (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hmχ : χ.ω.case.IsMixed) (hmψ : ψ.ω.case.IsMixed) (hp : χ.period = ψ.period)
    (hP : cellSchur χ.parent = cellSchur ψ.parent) (hD : IsRibbon χ.D) (hDψ : IsRibbon ψ.D)
    (h3 : 3 ≤ χ.D.card) :
    ∃ DH : Diagram, IsDomino DH ∧
      cellSchur (χ.ω.compose (probeDomino χ)) = cellSchur (ψ.ω.compose DH) := by
  have hk : 0 < χ.D.card - 2 := by omega
  have agree := mixed_probe_agree hχ hψ hmχ hmψ hD hDψ hp hP hk (by omega)
  obtain ⟨hE, -⟩ := mixed_readout hχ hψ hmχ hmψ hD hDψ hp hP
  have h1 : compositionMap χ.ω (pPoly 1) = compositionMap ψ.ω (pPoly 1) := by
    rw [compositionMap_pPoly_one, compositionMap_pPoly_one, hE]
  have e : ∀ M : Lambda →ₐ[ℚ] Lambda, M (hPos 2) =
      C (1 / 2 : ℚ) * (M (pPoly 2) + M (pPoly 1) ^ 2) := by
    intro M
    conv_lhs => rw [hPos_two_eq]
    rw [map_mul, map_add, map_pow, MvPolynomial.algHom_C]
    rfl
  have e' : ∀ M : Lambda →ₐ[ℚ] Lambda, M (elem 2) = M (pPoly 1) ^ 2 - M (hPos 2) := by
    intro M
    conv_lhs => rw [elem_two_eq]
    rw [map_sub, map_pow]
  have hh2 : compositionMap χ.ω (hPos 2) = compositionMap ψ.ω (hPos 2) := by
    rw [e, e, agree, h1]
  have hDom : IsDomino (probeDomino χ) := prefix_domino hD (by omega)
  have hr : compositionMap χ.ω (cellSchur (probeDomino χ)) =
      compositionMap ψ.ω (cellSchur (probeDomino χ)) := by
    rcases hDom.cellSchur with h | h
    · rw [h]; exact hh2
    · rw [h, e', e', h1, hh2]
  refine ⟨probeDomino χ, hDom, ?_⟩
  have key : fullNormalizer χ.ω (probeDomino χ) * cellSchur (χ.ω.compose (probeDomino χ)) =
      fullNormalizer ψ.ω (probeDomino χ) * cellSchur (ψ.ω.compose (probeDomino χ)) := by
    rw [← compositionMap_cellSchur hχ.2.2.2 hDom.connected,
      ← compositionMap_cellSchur hψ.2.2.2 hDom.connected]
    exact hr
  exact probe_functions_eq hχ.2.2.2 hψ.2.2.2 hp hDom hDom key

end SkewRibbonRecognition
