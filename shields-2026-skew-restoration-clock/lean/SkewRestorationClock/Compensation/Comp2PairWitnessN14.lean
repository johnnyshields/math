/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2PairBaseNonspan
import SkewRestorationClock.Compensation.Comp2PairWitnessN11

/-!
# A doubly free head with two zero corners: the `N = 14` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, third sentence).

The source `n14Src` is the composite of `pairMark` (period `3`, width `2`) with the outer `(3, 1)`
(span `4`); the mate `n14Mate` is the composite with `(3, 3)/(2)`, of equal skew Schur function.  At the
head `2` (window `[6, 8]`, two cells, flags columns `{0, 1}`, rows `{0, 2}`) the mate is cut at `6`
and `9` in both readings, and the board is also cut at `7`, so both corners vanish: an unreturned doubly
free pair.  `n14_exact` is `lem_native_pair_chart_exact` there with every hypothesis discharged.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Windows
  SkewRestorationClock.Grid SkewRestorationClock.Cell SkewAreaInduction

abbrev n14OuterS : Diagram := skewOf [3, 1] [0, 0]
abbrev n14OuterM : Diagram := skewOf [3, 3] [2, 0]

def n14Src : Profile 7 where
  r := ![2, 2, 2, 2, 2, 3, 4, 2]
  g := ![0, 1, 0, 1, 0, 2, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def n14Mate : Profile 7 where
  r := ![2, 3, 4, 2, 2, 2, 2, 2]
  g := ![0, 2, 1, 0, 1, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def n14OutS : Profile 1 where
  r := ![3, 1]
  g := ![0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def n14OutM : Profile 1 where
  r := ![1, 3]
  g := ![0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem n14OuterS_connected : IsConnectedSkew n14OuterS := by decide +kernel
theorem n14OuterM_connected : IsConnectedSkew n14OuterM := by decide +kernel
theorem n14OuterS_span : span n14OuterS = 4 := by decide +kernel
theorem n14Src_span : Prof.span n14Src = 14 := by decide +kernel
theorem n14Mate_span : Prof.span n14Mate = 14 := by decide +kernel

theorem n14Src_composite :
    n14Src.cells = translate (4, 9) (pairMark.compose n14OuterS) := by decide +kernel

theorem n14Mate_composite :
    n14Mate.cells = translate (4, 9) (pairMark.compose n14OuterM) := by decide +kernel

theorem n14OutS_normalize :
    SkewGluing.normalize n14OutS.cells = SkewGluing.normalize n14OuterS := by decide +kernel

theorem n14OutM_normalize :
    SkewGluing.normalize n14OutM.cells = SkewGluing.normalize n14OuterM := by decide +kernel

theorem n14OutS_xi : ∀ i, n14OutS.xi i = ![4, 1] i := by decide +kernel
theorem n14OutS_zeta : ∀ i, n14OutS.zeta i = ![1, 0] i := by decide +kernel
theorem n14OutM_xi : ∀ i, n14OutM.xi i = ![4, 3] i := by decide +kernel
theorem n14OutM_zeta : ∀ i, n14OutM.zeta i = ![3, 0] i := by decide +kernel

theorem n14_outer_schur : n14OutS.schur = n14OutM.schur := by
  unfold Profile.schur
  simp only [n14OutS_xi, n14OutS_zeta, n14OutM_xi, n14OutM_zeta]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem n14_outer_cellSchur : cellSchur n14OuterS = cellSchur n14OuterM := by
  have h1 : cellSchur n14OuterS = n14OutS.schur := by
    rw [← cellSchur_normalize n14OuterS, ← n14OutS_normalize, cellSchur_normalize,
      cellSchur_cells]
  have h2 : cellSchur n14OuterM = n14OutM.schur := by
    rw [← cellSchur_normalize n14OuterM, ← n14OutM_normalize, cellSchur_normalize,
      cellSchur_cells]
  rw [h1, h2, n14_outer_schur]

theorem n14Schur : n14Src.schur = n14Mate.schur := by
  have h1 : cellSchur n14Src.cells = cellSchur (pairMark.compose n14OuterS) := by
    rw [n14Src_composite, cellSchur_translate]
  have h2 : cellSchur n14Mate.cells = cellSchur (pairMark.compose n14OuterM) := by
    rw [n14Mate_composite, cellSchur_translate]
  have h3 := cellSchur_compose_eq pairMark_legal n14OuterS_connected n14OuterM_connected
    n14_outer_cellSchur
  have := h1.trans (h3.trans h2.symm)
  rwa [cellSchur_cells, cellSchur_cells] at this

def n14Chart : Chart := ⟨n14OuterS, pairMark⟩

theorem n14Chart_proper : IsProperLegalOfPitch n14Chart 3 :=
  ⟨⟨n14OuterS_connected, by decide +kernel, by decide +kernel, pairMark_legal⟩, by
    change pairMark.period = ((3 : ℕ) : ℤ)
    exact pairMark_period⟩

theorem n14Src_chartOf : n14Chart.IsChartOf n14Src.cells :=
  ⟨(4, 9), n14Src_composite⟩

/-- The windows of the mark `pairMark.E` against the mate (`lem:windows`). -/
theorem n14_windowsE : WindowsAgree 3 n14Chart.ω.E n14Mate.cells :=
  ⟨⟨(-5, -7), by decide +kernel⟩, ⟨(0, -11), by decide +kernel⟩⟩

theorem n14Mate_height_five : heightB n14Mate.cells 5 = 1 := by decide +kernel
theorem n14Mate_height_six : heightB n14Mate.cells 6 = 1 := by decide +kernel
theorem n14Mate_height_eight : heightB n14Mate.cells 8 = 1 := by decide +kernel

/-- The head `2` of the mate is cut at `6` and `9` in both readings, and the plain board is also cut
at `7`. -/
theorem n14Mate_cuts :
    IsCut (Prof.properPaddedInverse n14Mate) 6 ∧ IsCut (Prof.properPaddedInverse n14Mate) 9 ∧
    IsCut (antiT (Prof.properPaddedInverse n14Mate)) 6 ∧
    IsCut (antiT (Prof.properPaddedInverse n14Mate)) 9 ∧
    IsCut (Prof.properPaddedInverse n14Mate) 7 := by
  have hsp := n14Mate_span
  have c6 : IsCut (Prof.properPaddedInverse n14Mate) 6 :=
    isCut_properPadded_generic n14Mate (by norm_num) (by rw [hsp]; norm_num) n14Mate_height_five
  have c7 : IsCut (Prof.properPaddedInverse n14Mate) 7 :=
    isCut_properPadded_generic n14Mate (by norm_num) (by rw [hsp]; norm_num) n14Mate_height_six
  have c9 : IsCut (Prof.properPaddedInverse n14Mate) 9 :=
    isCut_properPadded_generic n14Mate (by norm_num) (by rw [hsp]; norm_num) n14Mate_height_eight
  refine ⟨c6, c9, Ribbon.isCut_antiT_of _ (by omega) ?_, Ribbon.isCut_antiT_of _ (by omega) ?_,
    c7⟩
  · have : Prof.span n14Mate + 1 - 6 = 9 := by rw [hsp]
    rw [this]; exact c9
  · have : Prof.span n14Mate + 1 - 9 = 6 := by rw [hsp]
    rw [this]; exact c6

/-- The plain corner of the head `2` vanishes. -/
theorem n14Mate_corner : blk (Prof.properPaddedInverse n14Mate) 6 6 (2 + 1) 0 (Fin.last 2) = 0 :=
  Cell.corner_zero_of_cut_in (by rw [n14Mate_span]; norm_num) n14Mate_cuts.2.2.2.2 (by norm_num)
    (by norm_num)

/-- The turned corner of the head `2` vanishes: it is the plain corner at the mirror window `6`. -/
theorem n14Mate_turned_corner :
    blk (antiT (Prof.properPaddedInverse n14Mate)) 6 6 (2 + 1) 0 (Fin.last 2) = 0 := by
  rw [corner_blk_antiT (a := 6) (by rw [n14Mate_span])]
  exact n14Mate_corner

/-- **`lem:native-pair`, third sentence, at the head `2` of the `N = 14` mate**: one of the two
neutral padded inverses of the cap table has corner zero, and with that choice the projection blocks
of the two readings are `A + X` and `B - X` with `X[0, 2] = 0`. -/
theorem n14_exact :
    ∃ (cs : SkewGluing.AttachCase) (s t' : ℕ) (R Cb : Finset ℕ), IsBase cs s t' R Cb ∧
      ∃ x : ℤ, (x = 0 ∨ x = 1) ∧
        ∃ (Z : Matrix (Fin 3) (Fin 3) PhysicalCoframeField) (CZ IZ : Finset (Fin 3)),
          IsPaddedInverse (mulMat 2 jtSeries) Z CZ IZ ∧
          (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb x x ∧
          Z 0 (Fin.last 2) = 0 ∧
          ∃ Xm : Matrix (Fin 3) (Fin 3) PhysicalCoframeField,
            blk (projOp (Prof.span n14Mate) (Prof.properPaddedInverse n14Mate) jtSeries) 6 6 3 =
                twoSided 2 (unitU (Prof.span n14Mate) (Prof.properPaddedInverse n14Mate)
                  jtSeries) Z * mulMat 2 jtSeries + Xm ∧
              blk (projOp (Prof.span n14Mate) (antiT (Prof.properPaddedInverse n14Mate))
                  jtSeries) 6 6 3 =
                twoSided 2 (unitU (Prof.span n14Mate) (antiT (Prof.properPaddedInverse n14Mate))
                  jtSeries) (antiT Z) * mulMat 2 jtSeries - Xm ∧
              Xm 0 (Fin.last 2) = 0 := by
  have hspD : span n14Chart.D = 4 := n14OuterS_span
  exact lem_native_pair_chart_exact (χ := n14Chart) (F := n14Src.cells) (a := 6) (t := 2) (w := 2)
    n14Chart_proper n14Src_chartOf n14Src n14Mate n14Schur 0 (by rw [translate_zero])
    n14_windowsE rfl rfl (by norm_num) (by rw [hspD]; norm_num) (by norm_num)
    n14Mate_cuts.1 (by simpa using n14Mate_cuts.2.1) n14Mate_cuts.2.2.1
    (by simpa using n14Mate_cuts.2.2.2.1) n14Mate_corner n14Mate_turned_corner

end SkewRestorationClock.Compensation
