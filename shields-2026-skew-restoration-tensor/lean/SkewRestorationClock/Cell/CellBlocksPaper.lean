/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CellBlocksPaper.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.TwoStartsPaper
import SkewRestorationClock.Cell.FreeStopStartCell

/-!
# `eq:cell-blocks` on a chart source and a Schur mate, with the paper's hypotheses

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:cell-blocks`): for a cell `[g, g + p + w]` of the mate, a translate of the
diagram `K` of `lem:windows` (flags of the component equal to those of `K`), the head blocks of the
mate's proper board at the first and last head of the cell in both reads are
`B_a^σ = A_σ + e r_σ` and `B_{a+1}^σ = T_σ + b_σ ρ` with `r_σ = ℓ + b_{-σ}^♭`, `A_σ`, `T_σ` the end
heads of the board of `K` and `E` the end heads of `K` (its paired end equality is
`paired_cell_of_chart_source`).  The setting is that of `lem_two_starts_paper`; the cuts of the mate
board, the two cell reads, the end heads, the series `W` and the paired equality are derived.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Compensation
  SkewRestorationClock.Words SkewRestorationClock.Grid Matrix PowerSeries Finset

/-- **`eq:cell-blocks` for a cell of the mate in the paper's setting.** -/
theorem cell_blocks_paper {F : Diagram} {χ : Chart} {p w : ℕ}
    (hχp : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hwid : χ.ω.width = w)
    {r r' k : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (K : Profile k) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hS : PF.schur = PH.schur)
    (hm : Prof.span PF = Prof.span PH) (hsK : Prof.span K = p + w)
    (c1 : IsCut (Prof.properPaddedInverse K) (w + 1)) (c2 : IsCut (Prof.properPaddedInverse K) p)
    (hini : ∀ j, j < p → wordX PH.cells j = wordX K.cells j ∧ wordY PH.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX PH.cells (Prof.span PH - c) = wordX K.cells (p + w - c) ∧
      wordY PH.cells (Prof.span PH - c) = wordY K.cells (p + w - c))
    (g₂ : ℕ) (hgs : g₂ + (p + w) ≤ Prof.span PH)
    (hcomp₂ : IsPosComp (profRows PH, profCols PH) g₂ (g₂ + (p + w)))
    (hK₂c : ∀ x, 1 ≤ x → x ≤ p + w → (g₂ + x ∈ profCols PH ↔ x ∈ profCols K))
    (hK₂r : ∀ x, x < p + w → (g₂ + x ∈ profRows PH ↔ x ∈ profRows K)) :
    ∃ E : EndHeads LambdaField w (jtSeries * uSer jtSeries (Prof.properPaddedInverse PH) *
        uSer jtSeries (antiT (Prof.properPaddedInverse PH))),
      E.A 1 = headA (p + w) w (castBoard K hsK) jtSeries ∧
      E.T 1 = headT (p + w) w p (castBoard K hsK) jtSeries ∧
      E.A (-1) = headA (p + w) w (antiT (castBoard K hsK)) jtSeries ∧
      E.T (-1) = headT (p + w) w p (antiT (castBoard K hsK)) jtSeries ∧
      ∃ Ba Ba1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
        CellBlocksEq E Ba Ba1
          (lVec (Prof.properPaddedInverse PH) (⟨g₂, by omega⟩ : Fin (Prof.span PH + 1))
            (⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1))
            (jtSeries * uSer jtSeries (Prof.properPaddedInverse PH) *
              uSer jtSeries (antiT (Prof.properPaddedInverse PH))) p w)
          (fun σ => if σ = 1 then
              bVec jtSeries (Prof.properPaddedInverse PH) (⟨g₂, by omega⟩ : Fin (Prof.span PH + 1))
                (⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1)) p w
            else bVec jtSeries (antiT (Prof.properPaddedInverse PH))
              (⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1)).rev
              (⟨g₂, by omega⟩ : Fin (Prof.span PH + 1)).rev p w) ∧
        Ba 1 = Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) g₂ g₂
          (w + 1) ∧
        Ba (-1) = Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH))
          jtSeries) (Prof.span PH - (g₂ + (p + w))) (Prof.span PH - (g₂ + (p + w))) (w + 1) ∧
        Ba1 1 = Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (g₂ + p) (g₂ + p) (w + 1) ∧
        Ba1 (-1) = Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH))
          jtSeries) (Prof.span PH - (g₂ + (p + w)) + p) (Prof.span PH - (g₂ + (p + w)) + p)
          (w + 1) := by
  obtain ⟨hspanF, -, hM, hp2, hwp0⟩ := hχp.span_data hF
  rw [hwid] at hspanF hwp0
  have hg1 : 1 ≤ g₂ := by
    have := cols_pos _ (posComp_a hcomp₂).1
    omega
  have hspanP : Prof.span PF = span χ.D * p + w := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hmsp : 2 * p + w ≤ Prof.span PH := by
    have := Nat.mul_le_mul_right p hM
    omega
  have hw0 : 0 < Prof.span PH := by omega
  have hspPH : Prof.span PH = span χ.D * p + w := by rw [← hm]; exact hspanP
  obtain ⟨hwinC, hwinR, hendR, hendC⟩ := window_flags_of_words PH K hsK hmsp hini hterm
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
  -- the cell read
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
  have f2c := fin_flag_left hCm (g := (⟨g₂, by omega⟩ : Fin (Prof.span PH + 1)))
    (y := (⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1))) (s := p + w) rfl hK0 hK₂c
  have f2r := fin_flag_right hIm (g := (⟨g₂, by omega⟩ : Fin (Prof.span PH + 1)))
    (y := (⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1))) (s := p + w) rfl hKs hK₂r
  have hKb₂ := child_eq_board R₂ hKpad f2c f2r
  -- the series `W` of the mate agrees with that of the board of `K` through degree `w`
  have hWK : ∀ i, i ≤ w → coeff i (jtSeries * uSer jtSeries (Prof.properPaddedInverse PH) *
      uSer jtSeries (antiT (Prof.properPaddedInverse PH))) =
      coeff i (boardW (p + w) (castBoard K hsK) jtSeries) := fun i hi => by
    have := coeffBlock_eq R₂ i hi
    rw [hKb₂] at this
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
  -- the posSet forms of the window flags
  have posC : ∀ c, c ≤ Prof.span PH →
      (c ∈ posSet (Finset.univ.image (Prof.properCol PH)) ↔ c ∈ profCols PH) :=
    fun c hc => mem_posSet_properCol PH hc
  have posI : ∀ c, c ≤ Prof.span PH →
      (c ∈ posSet (Finset.univ.image (Prof.properRow PH)) ↔ c ∈ profRows PH) :=
    fun c hc => mem_posSet_properRow PH hc
  have hC₂' : ∀ c, 1 ≤ c → c < p → (c ∈ posSet (Finset.univ.image (Prof.properCol PH)) ↔
      g₂ + c ∈ posSet (Finset.univ.image (Prof.properCol PH))) := fun c h1 h2 =>
    (posC c (by omega)).trans ((HC₂ c h1 h2).trans (posC (g₂ + c) (by omega)).symm)
  have hI₂' : ∀ c, c < p → (c ∈ posSet (Finset.univ.image (Prof.properRow PH)) ↔
      g₂ + c ∈ posSet (Finset.univ.image (Prof.properRow PH))) := fun c h2 =>
    (posI c (by omega)).trans ((HI₂ c h2).trans (posI (g₂ + c) (by omega)).symm)
  have hrev₂ : (((⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1)).rev : Fin _) : ℕ) =
      Prof.span PH - (g₂ + (p + w)) := by
    simp only [Fin.val_rev]; omega
  have hCt0 : ∀ c, 1 ≤ c → c < p → (c ∈ posSet ((Finset.univ.image (Prof.properRow PH)).map
        Fin.revPerm.toEmbedding) ↔ (Prof.span PH - (g₂ + (p + w))) + c ∈
        posSet ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)) :=
    fun c h1 h2 => by
    rw [mem_posSet_map_rev (by omega), mem_posSet_map_rev (by omega),
      show Prof.span PH - ((Prof.span PH - (g₂ + (p + w))) + c) = g₂ + (p + w) - c by omega]
    exact (posI _ (by omega)).trans ((HCT₂ c h1 h2).trans (posI _ (by omega)).symm)
  have hIt0 : ∀ c, c < p → (c ∈ posSet ((Finset.univ.image (Prof.properCol PH)).map
        Fin.revPerm.toEmbedding) ↔ (Prof.span PH - (g₂ + (p + w))) + c ∈
        posSet ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding)) :=
    fun c h2 => by
    rw [mem_posSet_map_rev (by omega), mem_posSet_map_rev (by omega),
      show Prof.span PH - ((Prof.span PH - (g₂ + (p + w))) + c) = g₂ + (p + w) - c by omega]
    exact (posC _ (by omega)).trans ((HIT₂ c h2).trans (posC _ (by omega)).symm)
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
  obtain ⟨hcA₂p, hcT₂p⟩ := compInv_cuts_of_board R₂.comp R₂.hy hwp0 R₂.zero_not_col cw cp hC₂' hI₂'
  obtain ⟨hcA₂, hcT₂⟩ := compInv_cuts_of_board R₂.turn.comp R₂.turn.hy hwp0
    R₂.turn.zero_not_col cwT cpT hCt hIt
  have hKb₂t : Operators.blk (compInv (antiT (Prof.properPaddedInverse PH))
      (⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1)).rev
      (⟨g₂, by omega⟩ : Fin (Prof.span PH + 1)).rev)
      (⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1)).rev
      (⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1)).rev (p + w + 1) =
      antiT (castBoard K hsK) := by
    rw [compInv_antiT_eq, blk_antiT_window _ (g := ⟨g₂, by omega⟩) (s := p + w) rfl, hKb₂]
  have key := cell_blocks_pair R₂ E (by change g₂ + w < _; omega) (by change g₂ + p + w < _; omega)
    (by rw [hrev₂]; omega) (by rw [hrev₂]; omega)
    (by rw [hEA, blk_properP_first R₂ hcA₂p (by change g₂ + w < _; omega), hKb₂])
    (by rw [hET, blk_properP_last R₂ hcT₂p (by change g₂ + p + w < _; omega), hKb₂])
    (by rw [hEA', blk_properP_first R₂.turn hcA₂ (by rw [hrev₂]; omega), hKb₂t])
    (by rw [hET', blk_properP_last R₂.turn hcT₂ (by rw [hrev₂]; omega), hKb₂t])
  obtain ⟨Ba, Ba1, hE, h1, h2, h3, h4⟩ := key
  refine ⟨E, hEA, hET, hEA', hET', Ba, Ba1, hE, ?_, ?_, ?_, ?_⟩
  · rw [h1]; simp only [cblk_eq_blk, bigP_eq_projOp]
  · rw [h2]; simp only [cblk_eq_blk, bigP_eq_projOp]; rw [hrev₂]
  · rw [h3]; simp only [cblk_eq_blk, bigP_eq_projOp]
  · rw [h4]; simp only [cblk_eq_blk, bigP_eq_projOp]; rw [hrev₂]

end SkewRestorationClock.Cell
