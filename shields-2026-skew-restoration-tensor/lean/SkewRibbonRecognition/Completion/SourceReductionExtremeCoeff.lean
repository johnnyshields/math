-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionExtremeCoeff.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionExtremeCoeff.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionExtremeCoeff.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionEndTop
import SkewRibbonRecognition.Completion.SourceReductionLabelInj
import SkewRibbonRecognition.Completion.SourceReductionNativeTight
import SkewRibbonRecognition.Completion.SourceReductionMainExtreme

/-!
# The weight-zero coefficient of the differentiated kernel at the extreme

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): at the extreme `q = -d`, for marked positions `p`, `q` carrying the labels `v` and `0`,
the weight-zero part of `∂_{t_*}` of the cleared kernel entry `(x, y)` of the actual source is
`(Top₀ det N)² L_W(p) R_W(q)` (`e_extreme_top`): the tight-pair sum collapses to the one pair
labeled `r X + v`, `r Y`, and each end factor is a marked Cramer ratio.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section extremeCoeff

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hW hV in
/-- **The extreme coefficient of the differentiated kernel.** -/
theorem e_extreme_top {w : ℤ} (hw0 : 0 ≤ w) (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w) (x y : Fin (betaX V).card)
    (hXY : (portXs V x : ℤ) - portYs V y = L0 - span V)
    (p q : Fin (cutBp μ).card ⊕ Unit)
    (hp : markRowLab (Bp := cutBp μ) s p = μ.width)
    (hq : markColLab (ordinaryNativeData hl hc hph hW).hcp t q = 0) :
    algebraMap Lambda (FractionRing Lambda)
        (ztop (pivW μ.period μ.width) 0
          (dh n (eKernelNum hl hc hph hW (V := V) (μ.period * span V + μ.width - w) x y))) =
      algebraMap Lambda (FractionRing Lambda)
          (ztop (pivW μ.period μ.width) 0
            (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det) ^ 2 *
        markLW (ordinaryNativeData hl hc hph hW).hcp (s := s) p *
        markRW (ordinaryNativeData hl hc hph hW).hcp (t := t) q := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  obtain ⟨hs0, hs, hsB, ht0, ht, htC⟩ := eHyps hl hc hph hW
  have d := ordinaryNativeData hl hc hph hW
  have hpos := pot_orderEmb_eq d hr (2 * span V + 1) (k := (eIM μ V).card) rfl
    (eCM_card hl hc hph hW V)
  have hIb := chain_labels_bounds_gen hv0 hv hr d.hp d.hm (span V)
  have hCb := chain_labels_bounds_gen hv0 hv hr d.hp' d.hm' (span V)
  have G := nativeGraded (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) (portXs V) (portYs V)
    hr hv0 hv hs0 hs ht0 ht hw0 hwv (span V) hIb hCb (fun x => portXs_le hV x)
    (fun y => portYs_le hV y) hpos n L0 hL hn
  have h0 : 2 * ((span V : ℕ) : ℤ) + 2 * (portXs V x : ℤ) - 2 * (portYs V y : ℤ) - 2 * L0 = 0 := by
    linarith
  have hext := G.ztop_dh_kernelNum_zero x y h0
  have hrow := native_port_label_injective hr hv d.hp d.hm (n := 2 * span V + 1)
    (k := (eIM μ V).card) rfl (portXs V) (portXs_injective hV) hs0 hs hsB
  have hcol := native_port_label_injective hr hv d.hp' d.hm' (n := 2 * span V + 1)
    (k := (eIM μ V).card) (eCM_card hl hc hph hW V) (portYs V) (portYs_injective hV) ht0 ht htC
  have hX := portXs_le hV x
  have hY := portYs_le hV y
  have hrv : ∃ p0 : Fin (eIM μ V).card ⊕ Fin (betaX V).card,
      Sum.elim (fun i => pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl i))
        (fun x' => 2 * (portXs V x' : ℤ)) p0 = 2 * (portXs V x : ℤ) ∧
      Sum.elim (fun i => (eIM μ V).orderEmbOfFin rfl i)
        (fun x' => μ.period * (portXs V x' : ℤ) + s) p0 =
        μ.period * (portXs V x : ℤ) + μ.width ∧
      algebraMap Lambda (FractionRing Lambda) (ztop (pivW μ.period μ.width) 0
        (ellNum (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V))
          (nativePΛ μ.period s (eCM μ t V) (eCM_card hl hc hph hW V) (portXs V))
          (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det x p0)) =
        algebraMap Lambda (FractionRing Lambda) (ztop (pivW μ.period μ.width) 0
          (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det) *
        markLW d.hcp (s := s) p := by
    rcases p with a | u
    · obtain ⟨qq, hqq, hlab, hpot⟩ := native_row_vertex d hr hX (k := (eIM μ V).card) rfl a
      have hpa : (cutBp μ).orderEmbOfFin rfl a = μ.width := by simpa [markRowLab] using hp
      refine ⟨Sum.inl qq, hpot, ?_, ?_⟩
      · show (eIM μ V).orderEmbOfFin rfl qq = _
        rw [hlab]; simp only [hpa]; ring
      · exact e_ellNum_top_marked hl hc hph hW x hX a qq hqq
    · have hs' : s = μ.width := by simpa [markRowLab] using hp
      refine ⟨Sum.inr x, by simp, by simp [hs'], ?_⟩
      exact e_ellNum_top_port hl hc hph hW x
  have hcv : ∃ q0 : Fin (eIM μ V).card ⊕ Fin (betaX V).card,
      Sum.elim (fun i => pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl i))
        (fun y' => 2 * (portYs V y' : ℤ)) q0 = 2 * (portYs V y : ℤ) ∧
      Sum.elim (fun i => (eCM μ t V).orderEmbOfFin (eCM_card hl hc hph hW V) i)
        (fun y' => μ.period * (portYs V y' : ℤ) + t) q0 = μ.period * (portYs V y : ℤ) ∧
      algebraMap Lambda (FractionRing Lambda) (ztop (pivW μ.period μ.width) 0
        (uNum (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V))
          (nativeQΛ μ.period t (eIM μ V) rfl (portYs V))
          (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det y q0)) =
        algebraMap Lambda (FractionRing Lambda) (ztop (pivW μ.period μ.width) 0
          (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det) *
        markRW d.hcp (t := t) q := by
    rcases q with a | u
    · obtain ⟨qq, hqq, hlab, hpot⟩ := native_col_vertex d hr hY (k := (eIM μ V).card)
        (eCM_card hl hc hph hW V) (Fin.cast d.hcp a)
      have hq0 : (cutCp μ t).orderEmbOfFin d.hcp.symm a = 0 := by simpa [markColLab] using hq
      refine ⟨Sum.inl qq, (hpos qq).trans hpot, ?_, ?_⟩
      · show (eCM μ t V).orderEmbOfFin (eCM_card hl hc hph hW V) qq = _
        rw [hlab, ← orderEmb_cast (cutCp μ t) d.hcp.symm a, hq0]; ring
      · exact e_uNum_top_marked hl hc hph hW y hY a qq (by simpa using hqq)
    · have ht' : t = 0 := by simpa [markColLab] using hq
      refine ⟨Sum.inr y, by simp, by simp [ht'], ?_⟩
      exact e_uNum_top_port hl hc hph hW y
  obtain ⟨p0, hp0t, hp0l, hp0F⟩ := hrv
  obtain ⟨q0, hq0t, hq0l, hq0G⟩ := hcv
  unfold eKernelNum
  rw [hext]
  have hcoll := (native_tight_collapse (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) (portXs V)
    (portYs V) hr hv hs0 hs ht0 ht hn x y hXY hpos hrow hcol
    (fun a => ztop (pivW μ.period μ.width) 0
      (ellNum (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V))
        (nativePΛ μ.period s (eCM μ t V) (eCM_card hl hc hph hW V) (portXs V))
        (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det x a))
    (fun b => ztop (pivW μ.period μ.width) 0
      (uNum (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V))
        (nativeQΛ μ.period t (eIM μ V) rfl (portYs V))
        (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det y b))
    p0 q0 hp0t hq0t hp0l hq0l)
  beta_reduce
  rw [hcoll, map_mul, hp0F, hq0G]
  ring

end extremeCoeff

end SkewRibbonRecognition
