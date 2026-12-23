/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveCapSourceProduct
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.OrdinaryOneTailCapReturn
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHeadSchur

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/LiveCapSourceProduct.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The product of the source cap gauges at the pole (`lem:ordinary-live-cap`)

For the source `F` of a one-tail chart with literal omitted-row flags `I`, `I'` of the mark `W`, the
two source cap gauges at the pole have the coefficients of the two coframes of `W`
(`ordinary_one_tail_source_center_at_live_root`), so their product agrees through degree `w` with
the paired product of `W`, that is with `S₀`.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowSet colSet)

theorem tt_source_gauge_product_eq {F W : Diagram} {w : ℕ}
    (hW : IsConnectedSkew W) (hw : span W = w)
    (α : markedCapLowerField w)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile W).2)
    (hα' : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile (rotate W)).2)
    (A : OneTailActualCap F w) (B : OneTailActualCap (rotate F) w)
    (I : OneTailClosedFlags W w) (I' : OneTailClosedFlags (rotate W) w) (a : Fin (w + 1))
    (hI₀ : I.OmitsRow A.physicalBoard a)
    (b₀ : Fin (w + 1)) (hI₁ : I'.OmitsRow B.physicalBoard b₀)
    (S₀ : PowerSeries (markedCapLowerField w))
    (hS0 : ∀ i ≤ w, algebraMap (markedCapLowerField w) PhysicalCoframeField
      (PowerSeries.coeff i S₀) = (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff i) :
    PowerSeries.trunc (w + 1)
      ((liveCapGaugeResidue α A.lowerInverse A.no_zero : PowerSeries (markedCapLowerField w)) *
        (liveCapGaugeResidue α B.lowerInverse B.no_zero : PowerSeries (markedCapLowerField w))) =
      PowerSeries.trunc (w + 1) S₀ := by
  have hWr : span (rotate W) = w := span_rotate.trans hw
  have hm : A.rows.map Fin.valEmbedding ⊆
      insert w (rowSet (profileBetaDiagram (cellProfile W).2)) := by
    rw [← I.full_row_labels hW hw, show A.rows = I.rows.erase a from hI₀.2.1]
    intro x hx
    obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨i, Finset.mem_of_mem_erase hi, he⟩
  have hc : colSet (profileBetaDiagram (cellProfile W).2) ⊆ A.cols.map Fin.valEmbedding := by
    rw [← I.proper_column_labels, show A.cols = I.cols.erase 0 from hI₀.2.2]
  have hm' : B.rows.map Fin.valEmbedding ⊆
      insert w (rowSet (profileBetaDiagram (cellProfile (rotate W)).2)) := by
    rw [← I'.full_row_labels (isConnectedSkew_rotate hW) hWr,
      show B.rows = I'.rows.erase b₀ from hI₁.2.1]
    intro x hx
    obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨i, Finset.mem_of_mem_erase hi, he⟩
  have hc' : colSet (profileBetaDiagram (cellProfile (rotate W)).2) ⊆
      B.cols.map Fin.valEmbedding := by
    rw [← I'.proper_column_labels, show B.cols = I'.cols.erase 0 from hI₁.2.2]
  have hA := ordinary_one_tail_source_center_at_live_root A hW hw α
    (ordinary_one_tail_physical_root (cellProfile W).2 α hα) hm hc
  have hB := ordinary_one_tail_source_center_at_live_root B (isConnectedSkew_rotate hW) hWr α
    (ordinary_one_tail_physical_root (cellProfile (rotate W)).2 α hα') hm' hc'
  have hprod := coeff_mul_of_agree (w := w) (algebraMap (markedCapLowerField w) PhysicalCoframeField)
    (cellPhysicalCoframe W) (cellPhysicalCoframe (rotate W))
    (liveCapGaugeResidue α A.lowerInverse A.no_zero : PowerSeries (markedCapLowerField w))
    (liveCapGaugeResidue α B.lowerInverse B.no_zero : PowerSeries (markedCapLowerField w))
    (fun i hi => hA ⟨i, by omega⟩) (fun i hi => hB ⟨i, by omega⟩)
  apply Polynomial.ext
  intro k
  by_cases hk : k ≤ w
  · simp only [PowerSeries.coeff_trunc, show k < w + 1 by omega, if_true]
    apply (algebraMap (markedCapLowerField w) PhysicalCoframeField).injective
    rw [← hprod k hk, hS0 k hk]
  · simp only [PowerSeries.coeff_trunc, show ¬ k < w + 1 by omega, if_false]

end SkewRestorationBash
