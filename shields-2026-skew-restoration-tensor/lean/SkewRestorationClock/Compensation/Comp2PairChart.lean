/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairChart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairNativeFree
import SkewRestorationClock.Domino.ThinBranchA
import SkewRestorationClock.Cell.TwoStartsPaperAux
import SkewRestorationClock.Grid.EndCutsLt
import SkewRestorationClock.Compensation.Comp2FlagLayout
import SkewRestorationClock.Cell.Pair20Cells

/-!
# `lem:native-pair` at a chart source: the cuts, the source inclusions and the first windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`) with «Whole components and the two end windows» (`lem:windows`) and
`lem:include`.

* `cuts_of_chart`: the twelve cuts of `native_pair_spanning` at the heads `t p` and `(M - t) p` of a
  proper legal chart source of pitch `p` and width `w < p`, from four heights of the outer `D`: the
  outer is cut before and after the head `t` and its mirror.  The cuts of the source and of every
  Schur mate (both readings) come from the same source heights (`mate_cuts_of_heights`).
* `first_window_blocks_eq_of_words`: the first window blocks of two profiles agree in both readings
  when the words agree on the first and on the last `w + 1` positions (`lem:windows`).
* `native_pair_chart`: `native_pair_both_free` with the four source inclusions from `chart_hsrcIncl`,
  the twelve cuts from `cuts_of_chart` and the first windows from the words.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes

/-- **The cuts of a source and of a mate at a boundary `d`, in both readings, from two heights of
the source.** -/
theorem cuts_pair_of_heights {r : ℕ} (PF PH : Profile (r + 1)) (hS : PF.schur = PH.schur) {d : ℕ}
    (hd1 : 1 ≤ d) (hd : d ≤ Prof.span PF) (hh1 : heightB PF.cells (d - 1) = 1)
    (hh2 : heightB PF.cells (Prof.span PF - d) = 1) :
    (IsCut (Prof.properPaddedInverse PF) d ∧ IsCut (antiT (Prof.properPaddedInverse PF)) d) ∧
      (IsCut (Prof.properPaddedInverse PH) d ∧ IsCut (antiT (Prof.properPaddedInverse PH)) d) :=
  ⟨mate_cuts_of_heights PF PF rfl hd1 hd hh1 hh2, mate_cuts_of_heights PF PH hS hd1 hd hh1 hh2⟩

/-- **The twelve cuts at the heads `t p` and `(M - t) p` of a chart source and a Schur mate.**  The
outer `D` of span `M` is cut before and after `t` and before and after `M - t` (heights `1`). -/
theorem cuts_of_chart {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1)) (hS : PF.schur = PH.schur)
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) {t : ℕ} (ht1 : 1 ≤ t) (htM : t < span χ.D)
    (hD1 : heightB χ.D (t - 1) = 1) (hD2 : heightB χ.D t = 1)
    (hD3 : heightB χ.D (span χ.D - t - 1) = 1) (hD4 : heightB χ.D (span χ.D - t) = 1) :
    let w := χ.ω.width
    let a := t * p
    let a' := (span χ.D - t) * p
    (IsCut (Prof.properPaddedInverse PF) a ∧ IsCut (Prof.properPaddedInverse PF) (a + (w + 1)) ∧
        IsCut (Prof.properPaddedInverse PF) (w + 1) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) a ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (a + (w + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1)) ∧
      (IsCut (Prof.properPaddedInverse PH) a ∧ IsCut (Prof.properPaddedInverse PH) (a + (w + 1)) ∧
        IsCut (Prof.properPaddedInverse PH) (w + 1) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) a ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) (w + 1)) := by
  intro w a a'
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF v hFeq
  have hN : SkewGluing.span PF.cells = span χ.D * p + w := by
    rw [← SkewGluing.span_translate v, ← hFeq, hspanF]
  have hsp : Prof.span PF = span χ.D * p + w := (Prof.span_cells (P := PF)).symm.trans hN
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts PF.isConnectedSkew_cells hχ.1 hch hχ.2 rfl hp
    (by omega : 2 ≤ span χ.D) hwp hN
  have z1 : heightB PF.cells w = 1 := by
    have := (hfacts 0 (by omega)).1.symm.trans (SkewRestorationClock.Strip.heightB_zero _)
    simpa using this
  have z2 : heightB PF.cells (span χ.D * p - 1) = 1 := by
    have h1 := (hfacts (span χ.D - 1) (by omega))
    have h2 : heightB χ.D (span χ.D - 1) = 1 := heightB_pred hχ.1.1
    have e : (span χ.D - 1 + 1) * p - 1 = span χ.D * p - 1 := by
      congr 2; omega
    rw [e] at h1
    exact h1.2.1.symm.trans (h1.1.symm.trans h2)
  have g1 : heightB PF.cells (t * p - 1) = 1 := by
    have h1 := hfacts (t - 1) (by omega)
    rw [show (t - 1 + 1) * p - 1 = t * p - 1 by congr 2; omega] at h1
    exact h1.2.1.symm.trans (h1.1.symm.trans hD1)
  have g2 : heightB PF.cells (span χ.D * p + w - t * p) = 1 := by
    have h1 := hfacts (span χ.D - t) (by omega)
    rw [show span χ.D * p + w - t * p = (span χ.D - t) * p + w by
      have : (span χ.D - t) * p + t * p = span χ.D * p := by
        rw [← Nat.add_mul]; congr 1; omega
      omega]
    exact h1.1.symm.trans hD4
  have g3 : heightB PF.cells (t * p + w) = 1 := (hfacts t htM).1.symm.trans hD2
  have g4 : heightB PF.cells (span χ.D * p + w - (t * p + w + 1)) = 1 := by
    have h1 := hfacts (span χ.D - t - 1) (by omega)
    have e : span χ.D * p + w - (t * p + w + 1) = (span χ.D - t - 1 + 1) * p - 1 := by
      have : (span χ.D - t) * p + t * p = span χ.D * p := by
        rw [← Nat.add_mul]; congr 1; omega
      have h2 : span χ.D - t - 1 + 1 = span χ.D - t := by omega
      rw [h2]; omega
    rw [e]
    exact h1.2.1.symm.trans (h1.1.symm.trans hD3)
  have htp : t * p + p ≤ span χ.D * p := by
    have := Nat.mul_le_mul_right p (show t + 1 ≤ span χ.D by omega)
    rw [Nat.succ_mul] at this
    exact this
  have ht0 : 0 < t * p := Nat.mul_pos (by omega) (by omega)
  have hspw : Prof.span PF - (w + 1) = span χ.D * p - 1 := by omega
  obtain ⟨⟨s1, s2⟩, m1, m2⟩ := cuts_pair_of_heights PF PH hS (d := w + 1) (by omega) (by omega)
    (by simpa using z1) (by rw [hspw]; exact z2)
  obtain ⟨⟨s3, s4⟩, m3, m4⟩ := cuts_pair_of_heights PF PH hS (d := a) ht0 (by omega)
    g1 (by rw [hsp]; exact g2)
  obtain ⟨⟨s5, s6⟩, m5, m6⟩ := cuts_pair_of_heights PF PH hS (d := a + (w + 1)) (by omega)
    (by omega) (by rw [show a + (w + 1) - 1 = t * p + w by omega]; exact g3)
    (by rw [hsp]; exact g4)
  exact ⟨⟨s3, s5, s1, s4, s6, s2⟩, ⟨m3, m5, m1, m4, m6, m2⟩⟩

section Words

/-- Membership in the image of a first window selection. -/
theorem mem_image_winSel_zero {m w : ℕ} (hw : 0 + (w + 1) ≤ m + 1) (S : Finset (Fin (m + 1)))
    (y : ℕ) :
    y ∈ (winSel 0 w hw S).image Fin.val ↔ ∃ h : y ≤ w, (⟨y, by omega⟩ : Fin (m + 1)) ∈ S := by
  unfold winSel
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨by have := j.2; omega, ?_⟩
    have : winEmb 0 w hw j = (⟨j, by have := j.2; omega⟩ : Fin (m + 1)) := Fin.ext (by simp [winEmb])
    rwa [this] at hj
  · rintro ⟨h, hy⟩
    refine ⟨⟨y, by omega⟩, ?_, rfl⟩
    have : winEmb 0 w hw ⟨y, by omega⟩ = (⟨y, by omega⟩ : Fin (m + 1)) :=
      Fin.ext (by simp [winEmb])
    rwa [this]

/-- Row and column membership of a proper board in terms of the words. -/
theorem properBoardPair_mem_I {n : ℕ} (P : Profile n) {x : ℕ} (hx : x ≤ Prof.span P) :
    (⟨x, by omega⟩ : Fin (Prof.span P + 1)) ∈ (properBoardPair P).I ↔
      (wordX P.cells x = 1 ∧ x ≠ Prof.span P) := by
  rw [row_iff_flags P hx]
  exact Cell.mem_imgRow P ⟨x, by omega⟩

theorem properBoardPair_mem_C {n : ℕ} (P : Profile n) {x : ℕ} (hx : x ≤ Prof.span P) :
    (⟨x, by omega⟩ : Fin (Prof.span P + 1)) ∈ (properBoardPair P).C ↔
      (wordY P.cells x = 1 ∧ x ≠ 0) := by
  rw [col_iff_flags P hx]
  exact Cell.mem_imgCol P ⟨x, by omega⟩

/-- **The first window blocks of two profiles agree in both readings when their words agree on the
first and on the last `w + 1` positions** (`lem:windows`). -/
theorem first_window_blocks_eq_of_words {n n' : ℕ} (PF : Profile n) (PH : Profile n')
    (hm : Prof.span PH = Prof.span PF) {w : ℕ} (hw : w ≤ Prof.span PF)
    (c0 : IsCut (Prof.properPaddedInverse PF) (w + 1))
    (c0a : IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1))
    (c0H : IsCut (Prof.properPaddedInverse PH) (w + 1))
    (c0Ha : IsCut (antiT (Prof.properPaddedInverse PH)) (w + 1))
    (hini : ∀ j ≤ w, wordX PF.cells j = wordX PH.cells j ∧ wordY PF.cells j = wordY PH.cells j)
    (hterm : ∀ j ≤ w, wordX PF.cells (Prof.span PF - j) = wordX PH.cells (Prof.span PH - j) ∧
      wordY PF.cells (Prof.span PF - j) = wordY PH.cells (Prof.span PH - j)) :
    blk (Prof.properPaddedInverse PF) 0 0 (w + 1) = blk (Prof.properPaddedInverse PH) 0 0 (w + 1) ∧
      blk (antiT (Prof.properPaddedInverse PF)) 0 0 (w + 1) =
        blk (antiT (Prof.properPaddedInverse PH)) 0 0 (w + 1) := by
  have hw1F : 0 + (w + 1) ≤ Prof.span PF + 1 := by omega
  have hw1H : 0 + (w + 1) ≤ Prof.span PH + 1 := by omega
  obtain ⟨hF, -⟩ := first_window_data (properBoardPair PF) hw1F c0
  obtain ⟨hH, -⟩ := first_window_data (properBoardPair PH) hw1H c0H
  obtain ⟨hFt, -⟩ := first_window_data (properBoardPair PF).turn hw1F c0a
  obtain ⟨hHt, -⟩ := first_window_data (properBoardPair PH).turn hw1H c0Ha
  have rev_val : ∀ {m : ℕ} (x : Fin (m + 1)), ((Fin.rev x : Fin (m + 1)) : ℕ) = m - x := by
    intro m x; simp [Fin.val_rev]
  have memT : ∀ {m : ℕ} (S : Finset (Fin (m + 1))) (x : ℕ) (hx : x ≤ m),
      (⟨x, by omega⟩ : Fin (m + 1)) ∈ S.map Fin.revPerm.toEmbedding ↔
        (⟨m - x, by omega⟩ : Fin (m + 1)) ∈ S := by
    intro m S x hx
    rw [Finset.mem_map_equiv, Fin.revPerm_symm, Fin.revPerm_apply]
    have : Fin.rev (⟨x, by omega⟩ : Fin (m + 1)) = ⟨m - x, by omega⟩ :=
      Fin.ext (by rw [rev_val])
    rw [this]
  refine ⟨padded_eq_of_flags hF hH ?_ ?_, padded_eq_of_flags hFt hHt ?_ ?_⟩
  · ext y
    rw [mem_image_winSel_zero, mem_image_winSel_zero]
    refine exists_congr fun h => ?_
    rw [properBoardPair_mem_I PF (by omega), properBoardPair_mem_I PH (by omega), (hini y h).1, hm]
  · ext y
    rw [mem_image_winSel_zero, mem_image_winSel_zero]
    refine exists_congr fun h => ?_
    rw [properBoardPair_mem_C PF (by omega), properBoardPair_mem_C PH (by omega), (hini y h).2]
  · ext y
    rw [mem_image_winSel_zero, mem_image_winSel_zero]
    change (∃ h : y ≤ w, (⟨y, by omega⟩ : Fin (Prof.span PF + 1)) ∈
        (properBoardPair PF).C.map Fin.revPerm.toEmbedding) ↔
      ∃ h : y ≤ w, (⟨y, by omega⟩ : Fin (Prof.span PH + 1)) ∈
        (properBoardPair PH).C.map Fin.revPerm.toEmbedding
    refine exists_congr fun h => ?_
    rw [memT _ y (by omega), memT _ y (by omega), properBoardPair_mem_C PF (by omega),
      properBoardPair_mem_C PH (by omega), (hterm y h).2, hm]
  · ext y
    rw [mem_image_winSel_zero, mem_image_winSel_zero]
    change (∃ h : y ≤ w, (⟨y, by omega⟩ : Fin (Prof.span PF + 1)) ∈
        (properBoardPair PF).I.map Fin.revPerm.toEmbedding) ↔
      ∃ h : y ≤ w, (⟨y, by omega⟩ : Fin (Prof.span PH + 1)) ∈
        (properBoardPair PH).I.map Fin.revPerm.toEmbedding
    refine exists_congr fun h => ?_
    rw [memT _ y (by omega), memT _ y (by omega), properBoardPair_mem_I PF (by omega),
      properBoardPair_mem_I PH (by omega), (hterm y h).1, hm]

end Words

/-- **`lem:native-pair`, first sentence for a spanning member, at a chart source.**  `F` is a chart
source of pitch `p` and width `w` with outer `D` of span `M`, `PF` its profile and `PH` the profile of
a Schur mate.  At the head `a = t p` (`1 ≤ t < M`) the outer is cut before and after `t` and `M - t`
(`hD1`-`hD4`), the words of source and mate agree on the first and on the last `w + 1` positions
(`lem:windows`), the mate head of the plain reading at `a` has nonzero corner, and the cap table
and the padded inverses of the two neutral choices are given.  Then the head of the plain reading and
the head of the turned reading are native.  The four source inclusions are `chart_hsrcIncl`, the
twelve cuts `cuts_of_chart`, the first windows `first_window_blocks_eq_of_words`. -/
theorem native_pair_chart {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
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
    (hprod : ∀ (α : markedCapLowerField w) (u₁ v₁ u₂ v₂ : PowerSeries (markedCapLowerField w)),
      PowerSeries.constantCoeff u₁ = 1 → PowerSeries.constantCoeff v₁ = 1 →
      PowerSeries.constantCoeff u₂ = 1 → PowerSeries.constantCoeff v₂ = 1 →
      HasClearedLiveMatrix (markedCapRawEval w) α
        (kHead w (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          (blk (Prof.properPaddedInverse PH) a a (w + 1))) (-coframeTensor w u₁ v₁) →
      HasClearedLiveMatrix (markedCapRawEval w) α
        (kHead w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1))) (-coframeTensor w u₂ v₂) →
      PowerSeries.trunc (w + 1) (u₁ * v₁) = PowerSeries.trunc (w + 1) (u₂ * v₂))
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
  subst hwid hat
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hN : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [← SkewGluing.span_translate v, ← hFeq, hspanF]
  have hsp : Prof.span PF = span χ.D * p + χ.ω.width := (Prof.span_cells (P := PF)).symm.trans hN
  have htp : t * p + p ≤ span χ.D * p := by
    have := Nat.mul_le_mul_right p (show t + 1 ≤ span χ.D by omega)
    rw [Nat.succ_mul] at this
    exact this
  have hsub : (span χ.D - t) * p + t * p = span χ.D * p := by
    rw [← Nat.add_mul]; congr 1; omega
  have hw0 : 0 < Prof.span PF := by omega
  have hwin : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by omega
  have ha : t * p + (χ.ω.width + 1) + (Prof.span PF + 1 - (t * p + (χ.ω.width + 1))) =
      Prof.span PF + 1 := by omega
  obtain ⟨⟨cF, cF', c0, cFa, cFa', c0a⟩, ⟨cH, cH', c0H, cHa, cHa', c0Ha⟩⟩ :=
    cuts_of_chart hχ hF PF PH hS v hFeq ht1 htM hD1 hD2 hD3 hD4
  obtain ⟨hIp, hIp', hIm, hIm'⟩ := Domino.chart_hsrcIncl hχ hF PF v hFeq ht1 htM hsp hwin
    (properBoardPair PF).C (properBoardPair PF).I (properBoardPair PF).hL
  obtain ⟨hF0, hF0t⟩ := first_window_blocks_eq_of_words PF PH hm (w := χ.ω.width) (by omega)
    c0 c0a c0H c0Ha hini hterm
  exact native_pair_both_free PF PH hm hS hw0 hw ha cF cF' c0 cFa cFa' c0a cH cH' c0H cHa cHa'
    c0Ha hIp hIp' hIm hIm' hcorner hprod hF0 hF0t hCA hIA hCJ hIJ hbase hbal hI hT hZ0 hZ1

/-- **The two neutral padded inverses exist, in the form of `hZ0`, `hZ1`.**  For a base whose lists
fit in the window, with the cardinality and prefix facts of the initial cap (`exists_native_padded`). -/
theorem exists_neutral_padded_images {w : ℕ} {cs : SkewGluing.AttachCase} {s t : ℕ} {R C : Finset ℕ}
    (hb : IsBase cs s t R C) (hR : ∀ r ∈ R, r < w + 1) (hC : ∀ c ∈ C, c < w + 1) (hs : s < w + 1)
    (ht : t < w + 1)
    (hcI : (slotHead cs s t R C 0 1).2.card = (slotHead cs s t R C 0 1).1.card + 1)
    (hfI : ∀ x, Grid.prefixCount (slotHead cs s t R C 0 1).1 x + 1 ≤
      Grid.prefixCount (slotHead cs s t R C 0 1).2 x) :
    (∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
      (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R C 0 0) ∧
    (∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
      (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R C 1 1) := by
  obtain ⟨⟨L₀, h₀⟩, ⟨L₁, h₁⟩⟩ := Grid.exists_native_padded hb hR hC hs ht hcI hfI
  obtain ⟨b0r, b0c⟩ := Grid.slotHead_lt (cs := cs) (x := 0) (y := 0) hR hC hs ht
  obtain ⟨b1r, b1c⟩ := Grid.slotHead_lt (cs := cs) (x := 1) (y := 1) hR hC hs ht
  refine ⟨⟨L₀, _, _, h₀, ?_⟩, ⟨L₁, _, _, h₁, ?_⟩⟩
  · exact Prod.ext (by simpa [Finset.map_eq_image] using Grid.map_filter_val _ b0r)
      (by simpa [Finset.map_eq_image] using Grid.map_filter_val _ b0c)
  · exact Prod.ext (by simpa [Finset.map_eq_image] using Grid.map_filter_val _ b1r)
      (by simpa [Finset.map_eq_image] using Grid.map_filter_val _ b1c)

/-- The initial inclusion of a neutral head between the caps, in flag form. -/
theorem neutral_nesting_initial {w : ℕ} {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ}
    (hbase : IsBase cs s t R C) {IA CA : Finset (Fin (w + 1))}
    (hI : slotHead cs s t R C 0 1 = (IA.image Fin.val, insert 0 (CA.image Fin.val)))
    {e : ℤ} (he : e = 0 ∨ e = 1) {IX CX : Finset (Fin (w + 1))}
    (hX : (IX.image Fin.val, CX.image Fin.val) = slotHead cs s t R C e e) :
    IA ⊆ IX ∧ CX ⊆ insert 0 CA := by
  obtain ⟨hb0, hb1⟩ := neutral_between hbase
  have hB : BetweenCaps (slotHead cs s t R C 0 1) (slotHead cs s t R C 1 0)
      (slotHead cs s t R C e e) := by
    rcases he with rfl | rfl
    · exact hb0
    · exact hb1
  rw [hI, ← hX] at hB
  obtain ⟨h1, -, -, h4⟩ := hB
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain ⟨i', hi', hv⟩ := Finset.mem_image.mp (h1 (Finset.mem_image_of_mem Fin.val hi))
    rwa [← Fin.ext hv]
  · intro c hc
    have := h4 (Finset.mem_image_of_mem Fin.val hc)
    rcases Finset.mem_insert.mp this with h | h
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h))
    · obtain ⟨c', hc', hv⟩ := Finset.mem_image.mp h
      exact Finset.mem_insert_of_mem (by rwa [← Fin.ext hv])

/-- **A native plain head between the caps has zero deviation.**  The flags of the window of the
board are those of a neutral choice (`lem:native-pair`, first sentence), the cap table is that of the
board: `Incl` holds (`neutral_nesting_initial`) and `headDev = 0` follows (`headDev_zero_of_incl`). -/
theorem headDev_zero_of_native_window {m w p j : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField} (B : BoardPair m L)
    (hw0 : 0 + (w + 1) ≤ m + 1) (hwin : j * p + (w + 1) ≤ m + 1) (hc1 : IsCut L (w + 1))
    (hca : IsCut L (j * p)) (hcb : IsCut L (j * p + (w + 1)))
    {cs : SkewGluing.AttachCase} {s t : ℕ} {R Cb : Finset ℕ} (hbase : IsBase cs s t R Cb)
    {CA IA : Finset (Fin (w + 1))}
    (hCA : ∀ k : Fin (w + 1), k ∈ CA ↔ (⟨k, by have := k.2; omega⟩ : Fin (m + 1)) ∈ B.C)
    (hIA : ∀ k : Fin (w + 1), k ∈ IA ↔ (⟨k, by have := k.2; omega⟩ : Fin (m + 1)) ∈ B.I)
    (hI : slotHead cs s t R Cb 0 1 = (IA.image Fin.val, insert 0 (CA.image Fin.val)))
    {e : ℤ} (he : e = 0 ∨ e = 1)
    (hfl : ((winSel (j * p) w hwin B.I).image Fin.val,
        (winSel (j * p) w hwin B.C).image Fin.val) = slotHead cs s t R Cb e e) :
    Cell.headDev L p w j = 0 := by
  obtain ⟨n1, n2⟩ := neutral_nesting_initial hbase hI he hfl
  have eIA := winSel_zero_eq_of_iff hw0 hIA
  have eCA := winSel_zero_eq_of_iff hw0 hCA
  exact headDev_zero_of_incl B.hL B.h0 hw0 hwin hc1 hca hcb
    ⟨by rw [eIA]; exact n1, by rw [eCA]; exact n2⟩

/-- **`lem:native-pair` at a chart source, consumer form: the deviation of the plain mate head
vanishes** at a doubly free head with a spanning plain member (`Cell.headDev` of the proper board of
the mate at the head `t`), from `native_pair_chart` and `headDev_zero_of_native_window`. -/
theorem native_pair_chart_headDev {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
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
    (hprod : ∀ (α : markedCapLowerField w) (u₁ v₁ u₂ v₂ : PowerSeries (markedCapLowerField w)),
      PowerSeries.constantCoeff u₁ = 1 → PowerSeries.constantCoeff v₁ = 1 →
      PowerSeries.constantCoeff u₂ = 1 → PowerSeries.constantCoeff v₂ = 1 →
      HasClearedLiveMatrix (markedCapRawEval w) α
        (kHead w (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          (blk (Prof.properPaddedInverse PH) a a (w + 1))) (-coframeTensor w u₁ v₁) →
      HasClearedLiveMatrix (markedCapRawEval w) α
        (kHead w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1))) (-coframeTensor w u₂ v₂) →
      PowerSeries.trunc (w + 1) (u₁ * v₁) = PowerSeries.trunc (w + 1) (u₂ * v₂))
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
    Cell.headDev (Prof.properPaddedInverse PH) p w t = 0 := by
  classical
  subst hwid hat
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hN : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [← SkewGluing.span_translate v, ← hFeq, hspanF]
  have hsp : Prof.span PF = span χ.D * p + χ.ω.width := (Prof.span_cells (P := PF)).symm.trans hN
  have htp : t * p + p ≤ span χ.D * p := by
    have := Nat.mul_le_mul_right p (show t + 1 ≤ span χ.D by omega)
    rw [Nat.succ_mul] at this
    exact this
  have hsub : (span χ.D - t) * p + t * p = span χ.D * p := by
    rw [← Nat.add_mul]; congr 1; omega
  have hw0 : 0 < Prof.span PF := by omega
  have hwin : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by omega
  have ha : t * p + (χ.ω.width + 1) + (Prof.span PF + 1 - (t * p + (χ.ω.width + 1))) =
      Prof.span PF + 1 := by omega
  obtain ⟨⟨cF, cF', c0, cFa, cFa', c0a⟩, ⟨cH, cH', c0H, cHa, cHa', c0Ha⟩⟩ :=
    cuts_of_chart hχ hF PF PH hS v hFeq ht1 htM hD1 hD2 hD3 hD4
  obtain ⟨hIp, hIp', hIm, hIm'⟩ := Domino.chart_hsrcIncl hχ hF PF v hFeq ht1 htM hsp hwin
    (properBoardPair PF).C (properBoardPair PF).I (properBoardPair PF).hL
  obtain ⟨hF0, hF0t⟩ := first_window_blocks_eq_of_words PF PH hm (w := χ.ω.width) (by omega)
    c0 c0a c0H c0Ha hini hterm
  obtain ⟨⟨e, he, hfl, -⟩, -⟩ := native_pair_both_free PF PH hm hS hw0 hw ha cF cF' c0 cFa cFa'
    c0a cH cH' c0H cHa cHa' c0Ha hIp hIp' hIm hIm' hcorner hprod hF0 hF0t hCA hIA hCJ hIJ hbase
    hbal hI hT hZ0 hZ1
  have hw0H : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
  exact headDev_zero_of_native_window (properBoardPair PH) hw0H hwinH c0H cH cH' hbase hCA hIA hI
    he hfl

end SkewRestorationClock.Compensation
