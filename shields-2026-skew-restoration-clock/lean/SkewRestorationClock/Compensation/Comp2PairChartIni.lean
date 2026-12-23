/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2PairChartStop

/-!
# `DoublyFreeBothZeroDev` without the windows of the inner: the data the proof uses

Formalizes `shields-2026-skew-restoration-clock.tex`, «The entering edge» and «Transport of the last
column».

`doublyFreeBothZeroDev_of_chart` takes the hypothesis `WindowsAgree p χ.ω.E H` (the windows of the mate are
those of the inner `E` of the source).  That hypothesis enters only through two facts about the source `PF` and
the mate `PH`: the initial blocks of the two readings are equal (`initial_blocks_eq_of_windowsE`) and the Gram
matrices of `W = H U^+ U^-` are equal through degree `w` (`gram_agree_of_windows`).  `SourceMateIni` states
exactly these three equalities, and `doublyFreeBothZeroDev_of_chart_ini` is the chart theorem with them in place of
the windows; nothing else in the chain uses the windows.

When the mate has its own inner `K` whose windows are neither those of `E` nor of `E^*` (a chart that is not
source-minimal), the initial blocks differ below the first row (`scripts/k_span7_instance.py`), so
`SourceMateIni` fails: the source comparison of `hsrc` (the source heads are the references of the mate) is
unavailable and the theorem is vacuous there.  Everything that concerns the mate alone (the self identity, the
star duality, the stops, the abstract run theorem) uses no windows.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewGluing
  SkewRestorationClock.Words SkewRestorationClock.Probes SkewRestorationClock.Windows
  SkewRestorationClock.Grid SkewRestorationClock.Cell

/-- The data of the comparison of the source `PF` and the mate `PH` that the run theorem uses in place of
`WindowsAgree p χ.ω.E H`: the equal initial blocks of the two readings and the equal Gram matrices of
`W` through degree `w`. -/
def SourceMateIni {r : ℕ} (PF PH : Profile (r + 1)) (w : ℕ) (hspan : Prof.span PH = Prof.span PF) : Prop :=
  gram w (bW (Prof.span PF) (Prof.properPaddedInverse PF)) =
      gram w (bW (Prof.span PF) (castBoard PH hspan)) ∧
    pB (Prof.span PF) (Prof.properPaddedInverse PF) 0 w = pB (Prof.span PF) (castBoard PH hspan) 0 w ∧
    pB (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) 0 w =
      pB (Prof.span PF) (antiT (castBoard PH hspan)) 0 w

def RunStructuralInputsIni : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ {r : ℕ} (PF PH : Profile (r + 1)) (u : ℤ × ℤ), F = translate u PF.cells →
      ∀ (hS' : PF.schur = PH.schur),
      SourceMateIni PF PH χ.ω.width (span_eq_of_schur_eq' PH PF hS'.symm) →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 →
      blk (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ((M' + 1 - j) * p) (w + 1) 0
        (Fin.last w) = 0 →
      ∃ i mr s₀ : ℕ, 1 ≤ i ∧ 1 ≤ mr ∧ i + mr < M' + 1 ∧
        ((i ≤ j ∧ j < i + mr) ∨ (i ≤ M' + 1 - j ∧ M' + 1 - j < i + mr)) ∧
        RunStructural (Prof.span PF) (M' + 1) p w (Prof.properPaddedInverse PF)
          (castBoard PH (span_eq_of_schur_eq' PH PF hS'.symm)) i mr s₀

/-- `DoublyFreeBothZeroDev` for a source `PF` and a mate `PH` with the data `SourceMateIni` instead of the
windows of the inner. -/
def DoublyFreeBothZeroDevIni : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ {r : ℕ} (PF PH : Profile (r + 1)) (u : ℤ × ℤ), F = translate u PF.cells →
      ∀ (hS' : PF.schur = PH.schur),
      SourceMateIni PF PH χ.ω.width (span_eq_of_schur_eq' PH PF hS'.symm) →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) →
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 →
      blk (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ((M' + 1 - j) * p) (w + 1) 0
        (Fin.last w) = 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

theorem doublyFreeBothZeroDev_of_chart_ini (hst : RunStructuralInputsIni) :
    DoublyFreeBothZeroDevIni := by
  classical
  intro F χ p hχp hF hD r PF PH u hu hS' hIni w hwid M' hM' j hj1 hjM c1 c2 m1 m2 hz hm
  subst hwid
  have hspan : Prof.span PH = Prof.span PF := span_eq_of_schur_eq' PH PF hS'.symm
  obtain ⟨i, mr, s₀, hi, hmr, hiM, hjr, hRS⟩ := hst F χ p hχp hF hD PF PH u hu hS' hIni rfl hM' j hj1 hjM
    c1 c2 m1 m2 hz hm
  have hch : χ.IsChartOf PF.cells := isChartOf_cells hF PF u hu
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχp hch
  have hN : SkewGluing.span PF.cells = (M' + 1) * p + χ.ω.width := by rw [hspF, hM']
  have hsp : Prof.span PF = (M' + 1) * p + χ.ω.width :=
    (Prof.span_cells (P := PF)).symm.trans hN
  have hp1 : 1 ≤ p := by omega
  have hw0 : 0 < Prof.span PF := by
    have : 1 ≤ (M' + 1) * p := Nat.mul_pos (by omega) (by omega)
    omega
  have hwin : ∀ i', i' < M' + 1 → i' * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
    intro i' hi'
    have := Nat.mul_le_mul_right p (show i' + 1 ≤ M' + 1 by omega)
    rw [Nat.add_mul] at this
    omega
  have pairF := properBoardPair PF
  obtain ⟨CH, IH, eH, hHp, h0H, hlH, -, -⟩ := castBoardPair PH hspan
  -- the end cuts
  have hcutsF := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PF) (rfl : PF.schur = PF.schur)
    hχp.1 hch hχp.2 rfl hp2 (by omega) hwp hN
  have hcutsH := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PH) hS' hχp.1 hch hχp.2 rfl hp2
    (by omega) hwp hN
  have cH : IsCut (castBoard PH hspan) (χ.ω.width + 1) := by
    unfold castBoard
    exact (isCut_cast hspan _ _).mpr hcutsH.1.1
  have cHT : IsCut (antiT (castBoard PH hspan)) (χ.ω.width + 1) := by
    unfold castBoard
    rw [antiT_cast hspan]
    exact (isCut_cast hspan _ _).mpr hcutsH.1.2
  obtain ⟨hs1, hs2, hJs⟩ := hRS.hs
  obtain ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ := hRS.hCD
  have hres := run_native_on_boards_gen (m := Prof.span PF) (w := χ.ω.width) (M := M' + 1) (p := p)
    hsp hp1 hwp (properBoardPair PF).hL hHp (properBoardPair PF).h0 h0H (properBoardPair PF).hlast hlH
    (chi_of_profiles PF PH hS' hspan) hwin
    (JCuts (Prof.span PF) (M' + 1) p χ.ω.width (Prof.properPaddedInverse PF) (castBoard PH hspan))
    (fun l h1 h2 hJl => ⟨cuts2_mirror h2.le hJl.1, cuts2_mirror h2.le hJl.2⟩)
    (fun l h1 h2 hJl => cuts4_of_cuts2 hsp h2 hJl.1)
    (fun l h1 h2 hJl => cuts4_of_cuts2 hsp h2 hJl.2)
    ⟨hcutsF.1.1, hcutsF.1.2, cH, cHT⟩
    (fun l h1 h2 hJl => by
      have := Domino.chart_hsrcIncl hχp hF PF u hu h1 (by rw [hM']; omega) (by rw [hM']; exact hsp) (hwin l h2) (properBoardPair PF).C (properBoardPair PF).I
        (properBoardPair PF).hL
      exact ⟨this.1, this.2.2.1⟩)
    hs1 hs2 hJs hr₁ hr₂ i mr hi hmr hiM hRS.hJrun hRS.hJ1
    hIni.1
    hIni.2.1
    hIni.2.2
    (fun l h1 h2 _ => firstRow_of_headDev _ p _ l
      (source_headDev_zero hχp.1 hχp.2 hch h1 (by rw [hM']; omega)).1)
    (fun l h1 h2 _ => firstRow_of_headDev _ p _ l
      (source_headDev_zero hχp.1 hχp.2 hch h1 (by rw [hM']; omega)).2)
    (fun l _ _ _ => by
      have h := pairedSumAt_of_profiles hS' hspan hw0 p χ.ω.width l
      obtain ⟨e1, e2⟩ := blk_projOp_cast hspan (Prof.properPaddedInverse PH) (l * p)
        (χ.ω.width + 1)
      have e1' : pB (Prof.span PF) (castBoard PH hspan) (l * p) χ.ω.width =
          blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (l * p) (l * p)
            (χ.ω.width + 1) := e1
      have e2' : pB (Prof.span PF) (antiT (castBoard PH hspan)) (l * p) χ.ω.width =
          blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries) (l * p)
            (l * p) (χ.ω.width + 1) := e2
      rw [e1', e2']
      exact h.symm)
    (fun l h1 h2 => (projCorners_of_board hsp hwp (by omega) hHp h0H hlH
      (hRS.hJrun l (by omega) (by omega) (by omega)).2 (hRS.hcorner l h1 h2).1
      (hRS.hcorner l h1 h2).2).1)
    (fun l h1 h2 => (projCorners_of_board hsp hwp (by omega) hHp h0H hlH
      (hRS.hJrun l (by omega) (by omega) (by omega)).2 (hRS.hcorner l h1 h2).1
      (hRS.hcorner l h1 h2).2).2)
    (fun j' hj' => by
      have hjM' : j' < M' + 1 := by rcases hj' with ⟨h, rfl⟩ | rfl <;> omega
      rcases hRS.hstop j' hj' with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, ?_⟩
        rw [Nat.sub_sub_self hjM'.le] at h2
        exact h2)
    hRS.hXd hRS.hreach
  have hfin : ∃ r' : Fin (χ.ω.width + 1) → LambdaField,
      pB (Prof.span PF) (castBoard PH hspan) (j * p) χ.ω.width -
        pB (Prof.span PF) (castBoard PH hspan) 0 χ.ω.width = Matrix.vecMulVec (e0 χ.ω.width) r' := by
    rcases hjr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hres j h1 h2).1
    · have := (hres (M' + 1 - j) h1 h2).2
      rwa [Nat.sub_sub_self hjM.le] at this
  obtain ⟨r', hr'⟩ := hfin
  have h1 := headDev_of_firstRow (castBoard PH hspan) p χ.ω.width j r' hr'
  have h2 := headDev_cast hspan (Prof.properPaddedInverse PH) p χ.ω.width j
  unfold castBoard at h1
  rw [h2] at h1
  exact h1

end SkewRestorationClock.Compensation
