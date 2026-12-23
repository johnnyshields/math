/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairOne.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairChart

/-!
# `lem:native-pair` at a chart source: exactly one spanning member

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`): for `k = 1` actual occurrences at the pole (the other reading has zero corner,
hence no pole), the product condition `hprod` of `native_pair_chart` is vacuous
(`hprod_of_corner_zero`), so `native_pair_chart_one` has no product input.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes

/-- **The product condition is vacuous when the turned head has zero corner.**  Its `-K` has no pole
(`nonspanning_K_residue_zero'`), so it cannot carry the residue tensor `coframeTensor w u v`. -/
theorem hprod_of_corner_zero {w : ℕ} (hw : 0 < w)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset) (hz : Lwin 0 (Fin.last w) = 0)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1))
    {m' : ℕ} {Lb' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) PhysicalCoframeField}
    {C' I' : Finset (Fin (m' + 1))} (hLb' : IsPaddedInverse (mulMat m' jtSeries) Lb' C' I')
    (h0' : (0 : Fin (m' + 1)) ∉ C') (hwm' : w + 1 ≤ m' + 1) (hcut' : IsCut Lb' (w + 1))
    (α : markedCapLowerField w) (u v : PowerSeries (markedCapLowerField w))
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1)
    (h : HasClearedLiveMatrix (markedCapRawEval w) α
      (kHead w (unitU m Lb jtSeries) (unitU m' Lb' jtSeries) Lwin) (-coframeTensor w u v)) :
    False := by
  have h0z := nonspanning_K_residue_zero' hw hL (Or.inl hz) hLb h0 hwm hcut hLb' h0' hwm' hcut' α
  have := cleared_live_matrix_unique (markedCapRawEval w) (marked_cap_raw_eval_injective hw) α h
    h0z
  exact coframeTensor_ne_zero hu hv (neg_eq_zero.mp this)

/-- **`lem:native-pair` at a chart source, one spanning member.**  As `native_pair_chart`, with the
product condition replaced by the zero corner of the turned head at the same window. -/
theorem native_pair_chart_one {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1)) (hS : PF.schur = PH.schur)
    (hm : Prof.span PH = Prof.span PF) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    {t w a : ℕ} (hwid : χ.ω.width = w) (hat : a = t * p) (ht1 : 1 ≤ t) (htM : t < span χ.D)
    (hw : 0 < w)
    (hD1 : heightB χ.D (t - 1) = 1) (hD2 : heightB χ.D t = 1)
    (hD3 : heightB χ.D (span χ.D - t - 1) = 1) (hD4 : heightB χ.D (span χ.D - t) = 1)
    (hini : ∀ j ≤ w, wordX PF.cells j = wordX PH.cells j ∧ wordY PF.cells j = wordY PH.cells j)
    (hterm : ∀ j ≤ w, wordX PF.cells (Prof.span PF - j) = wordX PH.cells (Prof.span PH - j) ∧
      wordY PF.cells (Prof.span PF - j) = wordY PH.cells (Prof.span PH - j))
    (hwle : w ≤ Prof.span PH) (hwinH : a + (w + 1) ≤ Prof.span PH + 1)
    (hcorner : blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0)
    (hcorner2 : blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) = 0)
    {CA IA CJ IJ : Finset (Fin (w + 1))}
    (hCA : ∀ k : Fin (w + 1), k ∈ CA ↔
      (⟨k, by have := k.2; omega⟩ : Fin (Prof.span PH + 1)) ∈ (properBoardPair PH).C)
    (hIA : ∀ k : Fin (w + 1), k ∈ IA ↔
      (⟨k, by have := k.2; omega⟩ : Fin (Prof.span PH + 1)) ∈ (properBoardPair PH).I)
    (hCJ : ∀ k : Fin (w + 1), k ∈ CJ ↔
      (⟨k, by have := k.2; omega⟩ : Fin (Prof.span PH + 1)) ∈ (properBoardPair PH).turn.C)
    (hIJ : ∀ k : Fin (w + 1), k ∈ IJ ↔
      (⟨k, by have := k.2; omega⟩ : Fin (Prof.span PH + 1)) ∈ (properBoardPair PH).turn.I)
    {cs : SkewGluing.AttachCase} {s t' : ℕ} {R Cb : Finset ℕ} (hbase : IsBase cs s t' R Cb)
    (hbal : R.card = Cb.card)
    (hI : slotHead cs s t' R Cb 0 1 = (IA.image Fin.val, insert 0 (CA.image Fin.val)))
    (hT : slotHead cs s t' R Cb 1 0 = turnFlags w (IJ.image Fin.val, insert 0 (CJ.image Fin.val)))
    (hZ0 : ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
      (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb 0 0)
    (hZ1 : ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
      (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb 1 1) :
    (∃ e : ℤ, (e = 0 ∨ e = 1) ∧
      ((winSel a w (by omega : a + (w + 1) ≤ Prof.span PH + 1) (properBoardPair PH).I).image
          Fin.val,
        (winSel a w (by omega : a + (w + 1) ≤ Prof.span PH + 1) (properBoardPair PH).C).image
          Fin.val) = slotHead cs s t' R Cb e e ∧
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
              gaugedHead jtSeries g (antiT Zn) := by
  classical
  refine native_pair_chart hχ hF PF PH hS hm v hFeq hwid hat ht1 htM hw hD1 hD2 hD3 hD4 hini hterm
    hwle hwinH hcorner ?_ hCA hIA hCJ hIJ hbase hbal hI hT hZ0 hZ1
  intro α u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h1 h2
  exfalso
  subst hwid hat
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hN : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [← SkewGluing.span_translate v, ← hFeq, hspanF]
  have hsp : Prof.span PF = span χ.D * p + χ.ω.width := (Prof.span_cells (P := PF)).symm.trans hN
  obtain ⟨-, ⟨cH, cH', c0H, cHa, cHa', c0Ha⟩⟩ :=
    cuts_of_chart hχ hF PF PH hS v hFeq ht1 htM hD1 hD2 hD3 hD4
  have hH2 := isPaddedInverse_blk (properBoardPair PH).turn.hL hwinH cHa cHa'
  have hw1 : χ.ω.width + 1 ≤ Prof.span PH + 1 := by omega
  exact hprod_of_corner_zero hw hH2 hcorner2 (properBoardPair PH).turn.hL
    (properBoardPair PH).turn.h0 hw1 c0Ha (properBoardPair PH).hL (properBoardPair PH).h0 hw1 c0H
    α u₂ v₂ hu₂ hv₂ h2

end SkewRestorationClock.Compensation
