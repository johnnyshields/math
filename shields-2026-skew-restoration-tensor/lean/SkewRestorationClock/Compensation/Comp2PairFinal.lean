/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairResidue
import SkewRestorationClock.Compensation.Comp2PairProdCond
import SkewRestorationClock.Compensation.Comp2PairLemma

/-!
# `lem:native-pair` on a chart source: the product condition is a theorem

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`).

* `twoSpanningProd`: `TwoSpanningProd` holds, from `prodCondition_of_spanning` and the end cuts of
  the chart source.
* `nativePairResidue_of_choice`: `Cell.NativePairResidue` from the fixed-mark choice and the
  covered-opposite clause alone.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows SkewRestorationClock.Grid

/-- The product condition for `w = 0` is trivial. -/
theorem prodCondition_zero {r : ℕ} (PH : Profile (r + 1)) (a : ℕ) : ProdCondition PH a 0 := by
  intro α u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h1 h2
  refine Polynomial.ext fun k => ?_
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  by_cases hk : k < 0 + 1
  · rw [if_pos hk, if_pos hk]
    have : k = 0 := by omega
    subst this
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hu₁, hv₁, hu₂, hv₂]
  · rw [if_neg hk, if_neg hk]

/-- **`TwoSpanningProd` holds**: the product condition for two spanning readings at a doubly free
head of a mate of a chart source. -/
theorem twoSpanningProd : TwoSpanningProd := by
  classical
  intro F χ p hχ hF hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 m1 m2 hcor hcor2
  subst hwid
  by_cases hw0 : χ.ω.width = 0
  · rw [hw0]; exact prodCondition_zero _ _
  have hw : 0 < χ.ω.width := Nat.pos_of_ne_zero hw0
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  have hch : χ.IsChartOf PF.cells := by
    obtain ⟨t', ht⟩ := hF
    refine ⟨-u + t', ?_⟩
    rw [eq_translate_symm hu, ht, SkewGluing.translate_translate]
  have hN : SkewGluing.span PF.cells = (M' + 1) * p + χ.ω.width := by
    rw [← SkewGluing.span_translate u, ← hu, hspF, hM']
  obtain ⟨⟨c0H, c0Ha⟩, -⟩ := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PH) hS' hχ.1 hch
    hχ.2 rfl hp2 (by omega) hwp hN
  have hjp : (M' + 1 - j) * p + j * p = (M' + 1) * p := by
    rw [← Nat.add_mul]; congr 1; omega
  have hjp1 : (j + 1) * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
  have hjp2 : (j + 1) * p = j * p + p := by ring
  have hwinB : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
  have cHa : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p) := by
    refine Ribbon.isCut_antiT_of _ (by omega) ?_
    have : Prof.span PH + 1 - j * p = (M' + 1 - j) * p + (χ.ω.width + 1) := by omega
    rw [this]; exact m2
  have cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p + (χ.ω.width + 1)) := by
    refine Ribbon.isCut_antiT_of _ (by omega) ?_
    have : Prof.span PH + 1 - (j * p + (χ.ω.width + 1)) = (M' + 1 - j) * p := by omega
    rw [this]; exact m1
  exact prodCondition_of_spanning PH hw hwinB c1 c2 cHa cHa' c0H c0Ha hcor hcor2

/-- **`lem:native-pair` on a chart source, with the product condition proved**: as
`lem_native_pair_chart`, with no `hprod`. -/
theorem lem_native_pair_chart_prod {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1)) (hS : PF.schur = PH.schur)
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) (hwinE : WindowsAgree p χ.ω.E PH.cells)
    {t w a : ℕ} (hwid : χ.ω.width = w) (hat : a = t * p) (ht1 : 1 ≤ t) (htM : t < span χ.D)
    (hw : 0 < w)
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1))) :
    ∃ (cs : SkewGluing.AttachCase) (s t' : ℕ) (R Cb : Finset ℕ), IsBase cs s t' R Cb ∧
      (blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0 →
        (∃ e : ℤ, (e = 0 ∨ e = 1) ∧
          ((winSel a w (window_le_span_of_chart hχ hF PF PH hS v hFeq hwid hat htM)
              (properBoardPair PH).I).image Fin.val,
            (winSel a w (window_le_span_of_chart hχ hF PF PH hS v hFeq hwid hat htM)
              (properBoardPair PH).C).image Fin.val) = slotHead cs s t' R Cb e e ∧
          ∀ (Ln : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
            (Cn In : Finset (Fin (w + 1))),
            IsPaddedInverse (mulMat w jtSeries) Ln Cn In →
            In.image Fin.val = (slotHead cs s t' R Cb e e).1 →
            Cn.image Fin.val = (slotHead cs s t' R Cb e e).2 →
            blk (Prof.properPaddedInverse PH) a a (w + 1) = Ln ∧ ∀ g : PhysicalCoframeField⟦X⟧,
              gaugedHead jtSeries g (blk (Prof.properPaddedInverse PH) a a (w + 1)) =
                gaugedHead jtSeries g Ln) ∧
        ∃ e' : ℤ, (e' = 0 ∨ e' = 1) ∧
          ∀ (Zn : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
            (Cn In : Finset (Fin (w + 1))),
            IsPaddedInverse (mulMat w jtSeries) Zn Cn In →
            (In.image Fin.val, Cn.image Fin.val) = slotHead cs s t' R Cb e' e' →
            blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) = antiT Zn ∧
              ∀ g : PhysicalCoframeField⟦X⟧,
                gaugedHead jtSeries g (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1)) =
                  gaugedHead jtSeries g (antiT Zn)) ∧
      (∀ {x : ℤ}, (x = 0 ∨ x = 1) →
        ∀ {Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
          {CZ IZ : Finset (Fin (w + 1))},
          IsPaddedInverse (mulMat w jtSeries) Z CZ IZ →
          (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb x x →
          Z 0 (Fin.last w) = 0 →
          blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) = 0 →
          blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) = 0 →
          ∃ Xm : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField,
            blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) a a (w + 1) =
                twoSided w (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) Z *
                  mulMat w jtSeries + Xm ∧
              blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries) a a
                  (w + 1) =
                twoSided w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
                    (antiT Z) * mulMat w jtSeries - Xm ∧
              Xm 0 (Fin.last w) = 0) := by
  have hw1 : 0 < w := hw
  subst hwid
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hN : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [← SkewGluing.span_translate v, ← hFeq, hspanF]
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF v hFeq
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  have hN' : SkewGluing.span PF.cells = (M' + 1) * p + χ.ω.width := by rw [hN, hM']
  obtain ⟨⟨c0H, c0Ha⟩, -⟩ := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PH) hS hχ.1 hch
    hχ.2 rfl hp (by omega) hwp hN'
  subst hat
  exact lem_native_pair_chart hχ hF PF PH hS v hFeq hwinE rfl rfl ht1 htM hw cH cH' cHa cHa'
    (fun h1 h2 => prodCondition_of_spanning PH hw1
      (window_le_span_of_chart hχ hF PF PH hS v hFeq rfl rfl htM) cH cH' cHa cHa' c0H c0Ha h1 h2)

/-- **`NativePairResidue` from the fixed-mark choice and the covered-opposite clause.**  The product
condition for two spanning readings is a theorem (`twoSpanningProd`). -/
theorem nativePairResidue_of_choice (hMC : MateMarkChoice) (hC : CoveredOppositeDev) :
    Cell.NativePairResidue :=
  nativePairResidue_of_inputs hMC twoSpanningProd hC

end SkewRestorationClock.Compensation
