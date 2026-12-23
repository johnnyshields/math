-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ReadoutDominoEq.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ReadoutDominoEq.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ReadoutDominoEq.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SecondMark
import SkewRibbonRecognition.Reduction.ProbeSmall

/-!
# The readout maps of the two original marks agree on the two dominoes

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:preprocessing` ("Equal whole functions
thus force the same selector") and `rt:domino-probe`: for original charts `χ`, `ψ` of equal period
with ordinary marks and a domino outer on `χ`, the readout maps `Φ_{χ.ω}` and `Φ_{ψ.ω}` agree on
both dominoes' readout outers, `h₂` and `e₂`.

* `ordinary_readoutMap_domino_eq`: `Φ_{χ.ω}(r) = Φ_{ψ.ω}(r)` for `r ∈ {h₂, e₂}`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod MvPolynomial

theorem ordinary_readoutMap_domino_eq {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) (hp : χ.period = ψ.period) (hDdom : IsDomino χ.D)
    (hoχ : χ.ω.IsOrdinary) (hoψ : ψ.ω.IsOrdinary) (r : Lambda)
    (hr : r = hPos 2 ∨ r = elem 2) : readoutMap χ.ω r = readoutMap ψ.ω r := by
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
  have hψrib : IsRibbon ψ.D := by
    have := equal_width_ribbon hχ hψ cF cH h.schur hp (ribbon_interior_empty h.ribbon)
    exact isRibbon_of_interior_empty hψ.1 this.2.2
  obtain ⟨hN, hQ, hE⟩ := ordinary_normalizer_eq hχ hψ hoχ hoψ hp hP
  have hQ' : readoutOuter ψ.ω ψ.D = readoutOuter χ.ω χ.D := hQ.symm
  have e1 := readoutMap_outer hχ.2.2.2 hχ.1
  have e2 := readoutMap_outer hψ.2.2.2 hψ.1
  rw [hQ'] at e2
  have hΦ : readoutMap χ.ω (readoutOuter χ.ω χ.D) = readoutMap ψ.ω (readoutOuter χ.ω χ.D) := by
    rw [e1, e2, hN]; congr 1
  have h1 : readoutMap χ.ω (hPos 1) = readoutMap ψ.ω (hPos 1) := by
    rw [← pPoly_one, readoutMap_pPoly_one, readoutMap_pPoly_one, hE]
  obtain ⟨hDom', hsum⟩ := oppositeDomino_spec hDdom
  have hsum' : readoutOuter χ.ω χ.D + readoutOuter χ.ω (oppositeDomino χ.D) = hPos 1 ^ 2 := by
    unfold readoutOuter
    split_ifs
    · rw [← map_add, hsum, schurInvolution_hPos_one_sq]
    · exact hsum
  have h2 : (elem 2 : Lambda) = hPos 1 ^ 2 - hPos 2 := by
    rw [elem_two_eq, pPoly_one]
  have hr0 : readoutOuter χ.ω χ.D = hPos 2 ∨ readoutOuter χ.ω χ.D = elem 2 := by
    unfold readoutOuter
    split_ifs
    · exact schurInvolution_pair hDdom.cellSchur
    · exact hDdom.cellSchur
  have hrel : hPos 1 ^ 2 = hPos 2 + elem 2 := by rw [h2]; ring
  have other : ∀ r', readoutMap χ.ω (hPos 1 ^ 2 - r') = readoutMap ψ.ω (hPos 1 ^ 2 - r') ↔
      readoutMap χ.ω r' = readoutMap ψ.ω r' := by
    intro r'
    simp only [map_sub, map_pow, h1]
    constructor
    · intro h'; exact sub_right_injective h'
    · intro h'; rw [h']
  rcases hr0 with h0 | h0 <;> rcases hr with hr | hr
  · rw [hr, ← h0]; exact hΦ
  · have : r = hPos 1 ^ 2 - readoutOuter χ.ω χ.D := by rw [hr, h0, hrel]; ring
    rw [this]; exact (other _).mpr hΦ
  · have : r = hPos 1 ^ 2 - readoutOuter χ.ω χ.D := by rw [hr, h0, hrel]; ring
    rw [this]; exact (other _).mpr hΦ
  · rw [hr, ← h0]; exact hΦ

set_option maxHeartbeats 800000 in
-- the readout lemmas elaborate slowly
/-- **The two-copy parent of `χ.ω` equals the parent of `ψ.ω` over the matching domino.**  The
domino `DH` has the same readout outer on `ψ.ω` as `Row₂` has on `χ.ω`; it is `Row₂` or `Col₂`
according to the cases of the two marks. -/
theorem ordinary_twoCopy_pair {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) (hp : χ.period = ψ.period) (hDdom : IsDomino χ.D)
    (hoχ : χ.ω.IsOrdinary) (hoψ : ψ.ω.IsOrdinary) :
    ∃ DH : Diagram, IsDomino DH ∧ readoutOuter ψ.ω DH = readoutOuter χ.ω Comparison.row2 ∧
      cellSchur (Comparison.twoCopy χ.ω) = cellSchur (ψ.ω.compose DH) := by
  have hχ := h.properF
  have hψ := h.properH
  have hrow : IsDomino Comparison.row2 := isDomino_row2
  set r := readoutOuter χ.ω Comparison.row2 with hrdef
  have hrmem : r = hPos 2 ∨ r = elem 2 := by
    rw [hrdef]
    unfold readoutOuter
    split_ifs
    · exact schurInvolution_pair hrow.cellSchur
    · exact hrow.cellSchur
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
  have hΦ := ordinary_readoutMap_domino_eq h hp hDdom hoχ hoψ r hrmem
  have key : fullNormalizer χ.ω Comparison.row2 * cellSchur (χ.ω.compose Comparison.row2) =
      fullNormalizer ψ.ω DH * cellSchur (ψ.ω.compose DH) := by
    rw [← readoutMap_outer hχ.2.2.2 hrow.connected, ← readoutMap_outer hψ.2.2.2 hDH.connected,
      hroutψ]
    exact hΦ
  exact ⟨DH, hDH, hroutψ, probe_functions_eq hχ.2.2.2 hψ.2.2.2 hp hrow hDH key⟩

end SkewRibbonRecognition
