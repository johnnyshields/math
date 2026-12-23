/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairChartFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairChartRun

/-!
# `doublyFreeBothZeroDev_of_chart`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The entering edge» and «Transport of the last
column»: a doubly free head with both corners zero is native.

`RunStructuralInputs` states the structural inputs (see `Comp2PairChartRun`) for a chart source `PF` and a
Schur mate `PH`: a run of doubly free zero-corner heads through `j` or through its mirror `M - j`, starting
at `i ≥ 1` and ending before the head `M`, with the stops, the cuts of both boards at the run and at its
neighbors, `hXd` and `hreach`.  `doublyFreeBothZeroDev_of_chart`: `DoublyFreeBothZeroDev` from it.  No run
with a nonzero deviation is known.  A run that fills all the internal heads is not covered.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewGluing
  SkewRestorationClock.Words SkewRestorationClock.Probes SkewRestorationClock.Windows
  SkewRestorationClock.Grid SkewRestorationClock.Cell

def RunStructuralInputs : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PF PH : Profile (r + 1)) (u v : ℤ × ℤ), F = translate u PF.cells →
      H = translate v PH.cells → ∀ (hS' : PF.schur = PH.schur),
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

theorem cuts4_of_cuts2 {m M p w l : ℕ} (hmM : m = M * p + w) (hl : l < M)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (c : Cuts2 m M p w L l) :
    IsCut L (l * p) ∧ IsCut L (l * p + (w + 1)) ∧ IsCut (antiT L) (l * p) ∧
      IsCut (antiT L) (l * p + (w + 1)) := by
  obtain ⟨c1, c2, m1, m2⟩ := c
  have hmwa : l * p + (w + 1) + (M - l) * p = m + 1 := by
    have : (M - l) * p + l * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    omega
  refine ⟨c1, c2, ?_, ?_⟩
  · refine Ribbon.isCut_antiT_of _ (by omega) ?_
    rw [show m + 1 - l * p = (M - l) * p + (w + 1) by omega]; exact m2
  · refine Ribbon.isCut_antiT_of _ (by omega) ?_
    rw [show m + 1 - (l * p + (w + 1)) = (M - l) * p by omega]; exact m1

theorem cuts2_mirror {m M p w l : ℕ} (hl : l ≤ M)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (c : Cuts2 m M p w L l) :
    Cuts2 m M p w L (M - l) := by
  obtain ⟨c1, c2, m1, m2⟩ := c
  refine ⟨m1, m2, ?_, ?_⟩ <;> rw [Nat.sub_sub_self hl] <;> assumption

theorem doublyFreeBothZeroDev_of_chart (hst : RunStructuralInputs) : DoublyFreeBothZeroDev := by
  classical
  intro F χ p hχp hF hD H hH hS hwinE r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 m1 m2 hz hm
  subst hwid
  obtain ⟨m0, PF, u, hu⟩ := exists_profile_succ_of_chart hχp hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm0 : m0 + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m0 = r := by omega
  have hspan : Prof.span PH = Prof.span PF := span_eq_of_schur_eq' PH PF hS'.symm
  have hwinH : WindowsAgree p χ.ω.E PH.cells := by
    have h2 := Domino.windowsAgree_translate_right hH.2.1 (-v) hwinE
    rwa [hHv, translate_translate_eq, neg_add_cancel, translate_zero] at h2
  obtain ⟨i, mr, s₀, hi, hmr, hiM, hjr, hRS⟩ := hst F χ p hχp hF hD H hH hS hwinE PF PH u v hu hHv
    hS' rfl hM' j hj1 hjM c1 c2 m1 m2 hz hm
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
    (gram_agree_of_windows hχp hF PF PH hu hS' rfl hM' hwinH hspan)
    (initial_blocks_eq_of_windowsE hχp hF PF PH hu hS' rfl hM' hwinH hspan).1
    (initial_blocks_eq_of_windowsE hχp hF PF PH hu hS' rfl hM' hwinH hspan).2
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
