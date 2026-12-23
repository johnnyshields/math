/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsPaper.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TwoStartsPaperAux
import SkewRestorationClock.Cell.PairedChartSource
import SkewRestorationClock.Cell.CompUnitCellRead
import SkewRestorationClock.Operators.ChiValue
import SkewRestorationClock.Compensation.Comp2SumProfiles

/-!
# `lem:two-starts` on a chart source and a Schur mate, with the paper's hypotheses

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`): "If both first heads start cells, `π Δ_+|_{R_0} = 0`."

The setting is that of `sec:cell`: a proper legal chart `χ` of pitch `p` and width `w` of a source
`F` (any connected outer `χ.D`), a Schur mate with the profile `PH`, and the diagram `K` of
`lem:windows` (span `p + w`, with the cuts after `w` and before `p`).

* The first and last `p`-diagonal windows of the mate are those of `K`, as word identifications
  (`hini`, `hterm`).
* Both first heads start cells: the flags of `PH` have the positive components `[p, 2 p + w]` and
  `[g₂, g₂ + p + w]` with `g₂ + (p + w) + p` the span (the turned read starts a cell at the first
  internal head), and each is a translate of `K`: the flags `g + x` of the component are those of
  `K` at `x` (`hK₁c`, `hK₁r`, `hK₂c`, `hK₂r`).

The conclusion is `π Δ_+|_{R_0} = 0` for the heads `A_+`, `T_+` of the proper board of `K`.  The two
cell reads, the end heads with their paired equalities (`paired_cell_of_chart_source`), the cuts
of the
cells, the cuts of the source, the source rows, the shapes of the two cells, the heads of the mate
at the window `0` and the series `W` are all derived: they are not hypotheses.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Compensation
  SkewRestorationClock.Words SkewRestorationClock.Grid Matrix PowerSeries Finset

theorem lem_two_starts_paper {F : Diagram} {χ : Chart} {p w : ℕ}
    (hχp : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hwid : χ.ω.width = w)
    {r r' k : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (K : Profile k) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hS : PF.schur = PH.schur)
    (hm : Prof.span PF = Prof.span PH) (hsK : Prof.span K = p + w)
    (c1 : IsCut (Prof.properPaddedInverse K) (w + 1)) (c2 : IsCut (Prof.properPaddedInverse K) p)
    (hini : ∀ j, j < p → wordX PH.cells j = wordX K.cells j ∧ wordY PH.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX PH.cells (Prof.span PH - c) = wordX K.cells (p + w - c) ∧
      wordY PH.cells (Prof.span PH - c) = wordY K.cells (p + w - c))
    (g₂ : ℕ) (hg₂ : g₂ + (p + w) + p = Prof.span PH)
    (hcomp₁ : IsPosComp (profRows PH, profCols PH) p (p + (p + w)))
    (hcomp₂ : IsPosComp (profRows PH, profCols PH) g₂ (g₂ + (p + w)))
    (hK₁c : ∀ x, 1 ≤ x → x ≤ p + w → (p + x ∈ profCols PH ↔ x ∈ profCols K))
    (hK₁r : ∀ x, x < p + w → (p + x ∈ profRows PH ↔ x ∈ profRows K))
    (hK₂c : ∀ x, 1 ≤ x → x ≤ p + w → (g₂ + x ∈ profCols PH ↔ x ∈ profCols K))
    (hK₂r : ∀ x, x < p + w → (g₂ + x ∈ profRows PH ↔ x ∈ profRows K)) :
    ∀ x, rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) ⬝ᵥ x = 0 →
      InKe w ((headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries -
        headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries) *ᵥ x) := by
  obtain ⟨hspanF, -, hM, hp2, hwp0⟩ := hχp.span_data hF
  rw [hwid] at hspanF hwp0
  have hspanP : Prof.span PF = span χ.D * p + w := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hmsp : 2 * p + w ≤ Prof.span PH := by omega
  have hw0 : 0 < Prof.span PH := by omega
  have hspPH : Prof.span PH = span χ.D * p + w := by rw [← hm]; exact hspanP
  obtain ⟨hwinC, hwinR, hendR, hendC⟩ := window_flags_of_words PH K hsK hmsp hini hterm
  obtain ⟨HC₁, HI₁, HCT₁, HIT₁⟩ := comp_window_flags PH K hwinC hwinR hendR hendC hwp0 hK₁c hK₁r
  obtain ⟨HC₂, HI₂, HCT₂, HIT₂⟩ := comp_window_flags PH K hwinC hwinR hendR hendC hwp0 hK₂c hK₂r
  -- the cuts of the mate board at `w + 1` and `p`, by cut transfer from the source
  obtain ⟨CF, IF, hF', h0F, hlF⟩ := isPaddedInverse_cast PF (Prof.span PH) hm
  have hHm := Prof.isPaddedInverse_properPaddedInverse PH
  have hχv : coeff (Prof.span PH) (valueV (Prof.span PH) (hm ▸ Prof.properPaddedInverse PF)
      jtSeries) = coeff (Prof.span PH) (valueV (Prof.span PH) (Prof.properPaddedInverse PH)
      jtSeries) := chi_eq_of_schur_eq PF PH hm rfl hS hw0
  obtain ⟨⟨sw, swT⟩, ⟨sp, spT⟩⟩ := chart_source_cuts_wp hχp hF PF v hFeq
  rw [hwid] at sw swT
  have tr : ∀ d, IsCut (Prof.properPaddedInverse PF) d →
      IsCut (antiT (Prof.properPaddedInverse PF)) d →
      IsCut (Prof.properPaddedInverse PH) d ∧ IsCut (antiT (Prof.properPaddedInverse PH)) d :=
    fun d a b => Ribbon.isCut_transfer hF' hHm h0F (Prof.properPadded_zero_notMem PH) hlF
      (Prof.properPadded_last_notMem PH) hχv (n17_cast_cut PF hm a) (n17_cast_cutT PF hm b)
  obtain ⟨cw, cwT⟩ := tr (w + 1) sw swT
  obtain ⟨cp, cpT⟩ := tr p sp spT
  -- the two cell reads
  have R₁ := cellRead_of_posComp PH (g := p) (y := p + (p + w)) (p := p) (w := w) (by omega)
    (by omega) hcomp₁ rfl hwp0 cp cpT HC₁ HI₁ HCT₁ HIT₁
  have R₂ := cellRead_of_posComp PH (g := g₂) (y := g₂ + (p + w)) (p := p) (w := w) (by omega)
    (by omega) hcomp₂ rfl hwp0 cp cpT HC₂ HI₂ HCT₂ HIT₂
  -- the proper board of `K`, transported to the span `p + w`, and the child boards
  have hKpad := castBoard_padded K hsK
  obtain ⟨h0K, hlK⟩ := n17_cast_sel K hsK hKpad
  have c1K : IsCut (castBoard K hsK) (w + 1) := n17_cast_cut K hsK c1
  have c2K : IsCut (castBoard K hsK) p := n17_cast_cut K hsK c2
  have hK0 : 0 ∉ profCols K := fun h =>
    Prof.properPadded_zero_notMem K ((mem_imageCol_iff K 0).2 h)
  have hKs : p + w ∉ profRows K := fun h =>
    Prof.properPadded_last_notMem K ((mem_imageRow_iff K (Fin.last _)).2 (by
      rw [Fin.val_last, hsK]; exact h))
  have hCm : ∀ k : Fin (Prof.span PH + 1), k ∈ Finset.univ.image (Prof.properCol PH) ↔
      (k : ℕ) ∈ profCols PH := mem_imageCol_iff PH
  have hIm : ∀ k : Fin (Prof.span PH + 1), k ∈ Finset.univ.image (Prof.properRow PH) ↔
      (k : ℕ) ∈ profRows PH := mem_imageRow_iff PH
  have f1c := fin_flag_left hCm (g := (⟨p, by omega⟩ : Fin (Prof.span PH + 1)))
    (y := (⟨p + (p + w), by omega⟩ : Fin (Prof.span PH + 1))) (s := p + w) rfl hK0 hK₁c
  have f1r := fin_flag_right hIm (g := (⟨p, by omega⟩ : Fin (Prof.span PH + 1)))
    (y := (⟨p + (p + w), by omega⟩ : Fin (Prof.span PH + 1))) (s := p + w) rfl hKs hK₁r
  have f2c := fin_flag_left hCm (g := (⟨g₂, by omega⟩ : Fin (Prof.span PH + 1)))
    (y := (⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1))) (s := p + w) rfl hK0 hK₂c
  have f2r := fin_flag_right hIm (g := (⟨g₂, by omega⟩ : Fin (Prof.span PH + 1)))
    (y := (⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1))) (s := p + w) rfl hKs hK₂r
  have hKb₁ := child_eq_board R₁ hKpad f1c f1r
  have hKb₂ := child_eq_board R₂ hKpad f2c f2r
  -- the series `W` of the mate agrees with that of the board of `K` through degree `w`
  have hWK : ∀ i, i ≤ w → coeff i (jtSeries * uSer jtSeries (Prof.properPaddedInverse PH) *
      uSer jtSeries (antiT (Prof.properPaddedInverse PH))) =
      coeff i (boardW (p + w) (castBoard K hsK) jtSeries) := fun i hi => by
    have := coeffBlock_eq R₁ i hi
    rw [hKb₁] at this
    exact this.symm
  have hWW : boardW (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries =
      jtSeries * uSer jtSeries (Prof.properPaddedInverse PH) *
        uSer jtSeries (antiT (Prof.properPaddedInverse PH)) := by
    unfold boardW wOf
    rw [mul_assoc, uSer_eq_unitU, uSer_eq_unitU]
  -- the paired end equality of the heads of `K`
  obtain ⟨CH, IH, hH, h0H, hlH⟩ := isPaddedInverse_cast PH (Prof.span PF) hm.symm
  have hWsrc : ∀ i, i ≤ w → coeff i (boardW (Prof.span PF) (Prof.properPaddedInverse PF)
      jtSeries) = coeff i (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) :=
    fun i hi => by
    have a : coeff i (boardW (Prof.span PH) (castBoard PF hm) jtSeries) =
        coeff i (boardW (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) :=
      boardW_common_coeff hF' hHm hlF (Prof.properPadded_last_notMem PH) hχv i (by omega)
    rw [boardW_castBoard_span PF hm, hWW, hWK i hi, boardW_castBoard_span K hsK] at a
    exact a
  have hPaired := paired_cell_of_chart_source hχp hF hwid PF (by omega) v hFeq PH K hm.symm hS
    hsK.symm hH h0H hlH c1 c2 (n17_cast_cut PH hm.symm cw) (n17_cast_cutT PH hm.symm cwT)
    (fun j hj => hini j (by omega))
    (fun j hj => by
      have := hterm (w - j) (by omega)
      rw [show Prof.span PH - (w - j) = span χ.D * p + j by omega,
        show p + w - (w - j) = p + j by omega] at this
      exact this)
    hWsrc
  have hpairedK : ∀ x, rhoRow w (boardW (p + w) (castBoard K hsK) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((headA (p + w) w (castBoard K hsK) jtSeries -
          headT (p + w) w p (castBoard K hsK) jtSeries) -
        adj (gram w (boardW (p + w) (castBoard K hsK) jtSeries))
          (headA (p + w) w (castBoard K hsK) jtSeries -
            headT (p + w) w p (castBoard K hsK) jtSeries)) *ᵥ x) := fun x hx => by
    rw [headA_castBoard, headT_castBoard, boardW_castBoard_span]
    rw [boardW_castBoard_span] at hx
    exact hPaired x hx
  obtain ⟨E, hEA, hET, hEA', hET'⟩ := endHeads_of_boards rfl hKpad h0K hlK c1K c2K hWK hpairedK
  -- the posSet forms of the window flags, and the cuts of the cells
  have posC : ∀ c, c ≤ Prof.span PH →
      (c ∈ posSet (Finset.univ.image (Prof.properCol PH)) ↔ c ∈ profCols PH) :=
    fun c hc => mem_posSet_properCol PH hc
  have posI : ∀ c, c ≤ Prof.span PH →
      (c ∈ posSet (Finset.univ.image (Prof.properRow PH)) ↔ c ∈ profRows PH) :=
    fun c hc => mem_posSet_properRow PH hc
  have hC₁' : ∀ c, 1 ≤ c → c < p → (c ∈ posSet (Finset.univ.image (Prof.properCol PH)) ↔
      p + c ∈ posSet (Finset.univ.image (Prof.properCol PH))) := fun c h1 h2 =>
    (posC c (by omega)).trans ((HC₁ c h1 h2).trans (posC (p + c) (by omega)).symm)
  have hI₁' : ∀ c, c < p → (c ∈ posSet (Finset.univ.image (Prof.properRow PH)) ↔
      p + c ∈ posSet (Finset.univ.image (Prof.properRow PH))) := fun c h2 =>
    (posI c (by omega)).trans ((HI₁ c h2).trans (posI (p + c) (by omega)).symm)
  have hCt0 : ∀ c, 1 ≤ c → c < p → (c ∈ posSet ((Finset.univ.image (Prof.properRow PH)).map
        Fin.revPerm.toEmbedding) ↔ p + c ∈ posSet ((Finset.univ.image (Prof.properRow PH)).map
        Fin.revPerm.toEmbedding)) := fun c h1 h2 => by
    rw [mem_posSet_map_rev (by omega), mem_posSet_map_rev (by omega),
      show Prof.span PH - (p + c) = g₂ + (p + w) - c by omega]
    exact (posI _ (by omega)).trans ((HCT₂ c h1 h2).trans (posI _ (by omega)).symm)
  have hIt0 : ∀ c, c < p → (c ∈ posSet ((Finset.univ.image (Prof.properCol PH)).map
        Fin.revPerm.toEmbedding) ↔ p + c ∈ posSet ((Finset.univ.image (Prof.properCol PH)).map
        Fin.revPerm.toEmbedding)) := fun c h2 => by
    rw [mem_posSet_map_rev (by omega), mem_posSet_map_rev (by omega),
      show Prof.span PH - (p + c) = g₂ + (p + w) - c by omega]
    exact (posC _ (by omega)).trans ((HIT₂ c h2).trans (posC _ (by omega)).symm)
  have hrev₂ : (((⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1)).rev : Fin _) : ℕ) = p := by
    simp only [Fin.val_rev]; omega
  have hCt : ∀ c, 1 ≤ c → c < p → (c ∈ posSet ((Finset.univ.image (Prof.properRow PH)).map
        Fin.revPerm.toEmbedding) ↔
      (((⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1)).rev : Fin _) : ℕ) + c ∈
        posSet ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)) :=
    fun c h1 h2 => by rw [hrev₂]; exact hCt0 c h1 h2
  have hIt : ∀ c, c < p → (c ∈ posSet ((Finset.univ.image (Prof.properCol PH)).map
        Fin.revPerm.toEmbedding) ↔
      (((⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1)).rev : Fin _) : ℕ) + c ∈
        posSet ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding)) :=
    fun c h2 => by rw [hrev₂]; exact hIt0 c h2
  obtain ⟨hcA₁, hcT₁⟩ := compInv_cuts_of_board R₁.comp R₁.hy hwp0 R₁.zero_not_col cw cp hC₁' hI₁'
  obtain ⟨hcA₂, hcT₂⟩ := compInv_cuts_of_board R₂.turn.comp R₂.turn.hy hwp0
    R₂.turn.zero_not_col cwT cpT hCt hIt
  -- the end heads of the cells and the shapes of the two cells
  have hs1 : p + w < Prof.span PH + 1 := by omega
  have hCY : ∀ x : Fin (p + w + 1),
      (⟨p + x, by omega⟩ : Fin (Prof.span PH + 1)) ∈
        ((Finset.univ.image (Prof.properCol PH)) ∩ Finset.Icc
          (⟨p, by omega⟩ : Fin (Prof.span PH + 1)) ⟨p + (p + w), by omega⟩).erase ⟨p, by omega⟩ ↔
      (⟨g₂ + x, by omega⟩ : Fin (Prof.span PH + 1)) ∈
        ((Finset.univ.image (Prof.properCol PH)) ∩ Finset.Icc
          (⟨g₂, by omega⟩ : Fin (Prof.span PH + 1)) ⟨g₂ + (p + w), by omega⟩).erase
          ⟨g₂, by omega⟩ := fun x => (f1c x).trans (f2c x).symm
  have hIY : ∀ x : Fin (p + w + 1),
      (⟨p + x, by omega⟩ : Fin (Prof.span PH + 1)) ∈
        ((Finset.univ.image (Prof.properRow PH)) ∩ Finset.Icc
          (⟨p, by omega⟩ : Fin (Prof.span PH + 1)) ⟨p + (p + w), by omega⟩).erase
          ⟨p + (p + w), by omega⟩ ↔
      (⟨g₂ + x, by omega⟩ : Fin (Prof.span PH + 1)) ∈
        ((Finset.univ.image (Prof.properRow PH)) ∩ Finset.Icc
          (⟨g₂, by omega⟩ : Fin (Prof.span PH + 1)) ⟨g₂ + (p + w), by omega⟩).erase
          ⟨g₂ + (p + w), by omega⟩ := fun x => (f1r x).trans (f2r x).symm
  have hKb₂t : Operators.blk (compInv (antiT (Prof.properPaddedInverse PH))
      (⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1)).rev
      (⟨g₂, by omega⟩ : Fin (Prof.span PH + 1)).rev)
      (⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1)).rev
      (⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1)).rev (p + w + 1) =
      antiT (castBoard K hsK) := by
    rw [compInv_antiT_eq, blk_antiT_window _ (g := ⟨g₂, by omega⟩) (s := p + w) rfl, hKb₂]
  have main := lem_two_starts_chart hχp hF PF v hFeq (m := Prof.span PH) hm
    (L := Prof.properPaddedInverse PH) hwid R₁ R₂ E
    (by change p + w < _; omega) (by change p + p + w < _; omega)
    (by rw [hrev₂]; omega) (by rw [hrev₂]; omega)
    (by rw [hEA, blk_properP_first R₁ hcA₁ (by change p + w < _; omega), hKb₁])
    (by rw [hET, blk_properP_last R₁ hcT₁ (by change p + p + w < _; omega), hKb₁])
    (by rw [hEA', blk_properP_first R₂.turn hcA₂ (by rw [hrev₂]; omega), hKb₂t])
    (by rw [hET', blk_properP_last R₂.turn hcT₂ (by rw [hrev₂]; omega), hKb₂t])
    hCY hIY
    (fun x => (turn_flag_iff_right rfl x).trans
      ((hIY ⟨p + w - x, by omega⟩).trans (turn_flag_iff_right rfl x).symm))
    (fun x => (turn_flag_iff_left rfl x).trans
      ((hCY ⟨p + w - x, by omega⟩).trans (turn_flag_iff_left rfl x).symm))
    rfl hrev₂ hC₁' hI₁' hCt hIt hχv
  intro x hx
  have hρ : rhoRow w (jtSeries * uSer jtSeries (Prof.properPaddedInverse PH) *
      uSer jtSeries (antiT (Prof.properPaddedInverse PH))) =
      rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) := by
    rw [← boardW_castBoard_span K hsK]
    exact rhoRow_congr hWK
  rw [← hρ] at hx
  have h := main x hx
  unfold EndHeads.Δ at h
  rw [hEA, hET, headA_castBoard, headT_castBoard] at h
  exact h

end SkewRestorationClock.Cell
