-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryDBoardH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryDBoardH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryDBoardH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryEBoardH
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH
import SkewRibbonRecognition.Cofaces.JtThresholdDet

/-!
# The private block and the Schur block of the ordinary residual board

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:source-chart`: the
board `D = det JT(X_J ∪ (r + B₋), Y_J ∪ (r + C₋))` factors at the threshold `N + 1` as
`Π · s_J`.  This file proves the two factors' properties over the coherent letters.

* `ordinary_priv_interlaceH`: the private rows and columns have equal size and interlace.
* `ordinary_PiH`: `Π = det JT(B₋, C₋)` is nonzero and lies in `ℚ(h_0, …, h_{r-1})`.
* `ordinary_S_topH`: `s_J = κ h_N + d` with `κ ≠ 0` and `κ`, `d` in `ℚ(h_0, …, h_{N-1})`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hca : μ.case = .a) {s t : ℤ}
  (hph : μ.HasPhases s t)
include hl hca hph

/-- **The private rows and columns have equal size and interlace.** -/
theorem ordinary_priv_interlaceH :
    (privY μ).card = (privX μ).card ∧ ∀ θ, cnt (privY μ) θ ≤ cnt (privX μ) θ := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -, -, -, -, -, -, -, -, hhv, hr, hhpos⟩ :=
    ordWordsH hl hca hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  set r := μ.period
  set v : ℤ := (μ.width : ℤ) with hvdef
  set N : ℤ := (span μ.E : ℤ)
  have hX : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ N ∧ Xw μ.E x = 1 := mem_betaX_iff_Xw hJ
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < N ∧ Yw μ.E y = 1 := mem_betaY_iff_Yw hJ
  have hpos : ∀ z : ℤ, 0 ≤ z → z < span μ.E → 1 ≤ hwd μ.E z := fun z h1 h2 =>
    hhpos z h1 (by omega)
  have hcardp : (privY μ).card = (privX μ).card := by
    have hmid := legal_mid_card hl
    have eX : (privX μ).card = ((Finset.Ioo v r).filter fun i => Xw μ.E i = 1).card := by
      congr 1; ext x
      simp only [privX, Finset.mem_filter, Finset.mem_Ioo, hX]
      constructor
      · rintro ⟨⟨-, -, h⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, h⟩
      · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨by omega, by omega, h⟩, h1, h2⟩
    have eY : (privY μ).card = ((Finset.Ioo v r).filter fun i => Yw μ.E i = 1).card := by
      congr 1; ext x
      simp only [privY, Finset.mem_filter, Finset.mem_Ioo, hY]
      constructor
      · rintro ⟨⟨-, -, h⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, h⟩
      · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨by omega, by omega, h⟩, h1, h2⟩
    rw [← eX, ← eY] at hmid; exact_mod_cast hmid
  refine ⟨hcardp, fun θ => ?_⟩
  by_cases hθ : θ ≤ v + 1
  · have f1 : cnt (privX μ) θ = (privX μ).card := by
      unfold cnt; congr 1; exact Finset.filter_true_of_mem fun x hx => by
        have := (Finset.mem_filter.mp hx).2; omega
    have f2 : cnt (privY μ) θ = (privY μ).card := by
      unfold cnt; congr 1; exact Finset.filter_true_of_mem fun x hx => by
        have := (Finset.mem_filter.mp hx).2; omega
    rw [f1, f2, hcardp]
  · by_cases hθr : r < θ
    · have : cnt (privY μ) θ = 0 := by
        unfold cnt; rw [Finset.card_eq_zero]
        exact Finset.filter_false_of_mem fun x hx => by
          have := (Finset.mem_filter.mp hx).2; omega
      omega
    have hk := tail_count hJ (r := r) (θ := θ) (by omega) (by omega) (by omega)
    have e1 : ((betaX μ.E).filter (· < r)).filter (fun x => θ ≤ x) =
        (privX μ).filter (fun x => θ ≤ x) := by
      ext x; simp only [privX, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega, h2⟩, h3⟩
      · rintro ⟨⟨h1, -, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    have e2 : ((betaY μ.E).filter (· < r)).filter (fun x => θ ≤ x) =
        (privY μ).filter (fun x => θ ≤ x) := by
      ext x; simp only [privY, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega, h2⟩, h3⟩
      · rintro ⟨⟨h1, -, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    rw [e1, e2, hr] at hk
    have := hpos (θ - 1) (by omega) (by omega)
    unfold cnt; omega

/-- **The private block `Π = det JT(B₋, C₋)` is nonzero and lies below `r`.** -/
theorem ordinary_PiH {L : ℕ} (hL : μ.period ≤ (L : ℤ)) :
    (jtG cohH (decEnum (privX μ) rfl) (decEnum (privY μ) (ordinary_priv_interlaceH hl hca hph).1)).det ≠ 0 ∧
    (jtG cohH (decEnum (privX μ) rfl) (decEnum (privY μ) (ordinary_priv_interlaceH hl hca hph).1)).det ∈
      letterField L := by
  obtain ⟨hcard, hint⟩ := ordinary_priv_interlaceH hl hca hph
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -⟩ := ordWordsH hl hca hph
  refine ⟨coh_jtK_det_ne_zero (decEnum_strictAnti _ _) (decEnum_strictAnti _ _)
    (decEnum_le_of_count rfl hcard hint), det_mem_subfield _ _ fun i j => ?_⟩
  refine cohH_mem_letterField ?_
  have h1 := Finset.mem_filter.mp (decEnum_mem (privX μ) rfl i)
  have h2 := Finset.mem_filter.mp (decEnum_mem (privY μ) hcard j)
  change decEnum (privX μ) rfl i - decEnum (privY μ) hcard j < (L : ℤ)
  have := h1.2; have := h2.2
  omega

/-- **The Schur block `s_J = κ h_N + d`.** -/
theorem ordinary_S_topH :
    ∃ κ d : CohField, κ ≠ 0 ∧ κ ∈ letterField (span μ.E) ∧ d ∈ letterField (span μ.E) ∧
      (jtG cohH (cellProfile μ.E).2.xi (cellProfile μ.E).2.zeta).det =
        κ * cohH (span μ.E) + d := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  set P := (cellProfile μ.E).2 with hP
  have hN : (span μ.E : ℤ) = P.xi 0 := span_eq_xi_zero hJ
  have hM : ((span μ.E : ℕ) : ℤ) = P.xi 0 - P.zeta (Fin.last _) := by
    rw [Profile.zeta_last]; omega
  obtain ⟨hcornerMem, d, hdMem, hsplit⟩ := jtG_top_split P.xi_strictAnti P.zeta_strictAnti hM
  have hcorner0 : (jtG cohH (fun i => P.xi i.succ) (fun j => P.zeta j.castSucc)).det ≠ 0 :=
    det_jtG_cohH_ne_zero (fun i j hij => P.xi_strictAnti (Fin.succ_lt_succ_iff.mpr hij))
      (fun i j hij => P.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr hij))
      P.zeta_le_xi_succ
  refine ⟨(-1) ^ (cellProfile μ.E).1 *
      (jtG cohH (fun i => P.xi i.succ) (fun j => P.zeta j.castSucc)).det, d,
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hcorner0, ?_, hdMem, ?_⟩
  · exact Subfield.mul_mem _ (Subfield.pow_mem _ (Subfield.neg_mem _ (Subfield.one_mem _)) _)
      hcornerMem
  · rw [hsplit]; ring

end Actual

end SkewRibbonRecognition
