/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/OneStartPaperTurn.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TwoStartsPaper
import SkewRestorationClock.Cell.OneStartHopp
import SkewRestorationClock.Cell.FreeFirstGenOne
import SkewRestorationClock.Cell.MateHeadsOfWindows
import SkewRestorationClock.Cell.SelectionsOfWords
import SkewRestorationClock.Cell.OneStart

/-!
# The one-start case on a chart source and a Schur mate, with the paper's hypotheses

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:cell-blocks`, one start): "If precisely one first head starts a cell, its positive rows are
initial by `eq:cell-blocks`.  The paired sum has the initial positive rows by the source, so the free
member has them too.  In the free reading `σ`, `eq:free-first` now gives
`π A_σ u = π B_1^σ u = π T_σ u` for `u ∈ R_0`.  The paired end identity gives the same equality in the
other reading.  This is the hypothesis of `lem:admit-test`."

`lem_one_start_turn_paper`: the setting of `lem_two_starts_paper` with one cell `[g, g + p + w]` of the
mate, `g + (p + w) + p` the span, starting at the first internal head of the turned read.  The first
head of the plus read is free: the input `hfree` is `eq:free-first` for it, on the actual proper board
of the mate, `B_1^+ u = T_+ u` on `R_0` in the form of the principal blocks of `projOp` at `p` and at
the terminal window.  The conclusion is `π Δ_+|_{R_0} = 0` for the heads of the proper board of `K`.  The cell
read, the end heads and their paired equality, the positive rows of the source at the window `p`
(`hopp_chart_source`), and the identification of the heads of the mate at the two windows with those
of `K` (`mateHeads_of_sel`) are derived.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Compensation
  SkewRestorationClock.Words SkewRestorationClock.Grid Matrix PowerSeries Finset

theorem lem_one_start_turn_paper {F : Diagram} {χ : Chart} {p w : ℕ}
    (hχp : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hwid : χ.ω.width = w)
    {r r' k : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (K : Profile k) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hS : PF.schur = PH.schur)
    (hm : Prof.span PF = Prof.span PH) (hsK : Prof.span K = p + w)
    (c1 : IsCut (Prof.properPaddedInverse K) (w + 1)) (c2 : IsCut (Prof.properPaddedInverse K) p)
    (hini : ∀ j, j < p → wordX PH.cells j = wordX K.cells j ∧ wordY PH.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX PH.cells (Prof.span PH - c) = wordX K.cells (p + w - c) ∧
      wordY PH.cells (Prof.span PH - c) = wordY K.cells (p + w - c))
    (g₂ : ℕ) (hg₂ : g₂ + (p + w) + p = Prof.span PH)
    (hcomp₂ : IsPosComp (profRows PH, profCols PH) g₂ (g₂ + (p + w)))
    (hK₂c : ∀ x, 1 ≤ x → x ≤ p + w → (g₂ + x ∈ profCols PH ↔ x ∈ profCols K))
    (hK₂r : ∀ x, x < p + w → (g₂ + x ∈ profRows PH ↔ x ∈ profRows K))
    (hfree : ∀ x, rhoRow w (boardW (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) p p
          (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (Prof.span PH - w) (Prof.span PH - w) (w + 1) *ᵥ x) :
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
  -- the identification of the heads of the mate at the two windows with those of `K`
  have hbm : Prof.span PH - w + w = Prof.span PH := by omega
  obtain ⟨hCFs, hIFs, hCTs, hITs⟩ := selections_of_words PH PH K rfl (b := Prof.span PH - w)
    (p := p) hwp0 (by omega) hbm hsK.symm (Prof.isPaddedInverse_properPaddedInverse PH)
    (Prof.properPadded_last_notMem PH)
    (fun j hj => hini j (by omega))
    (fun j hj => by
      have := hterm (w - j) (by omega)
      rw [show Prof.span PH - (w - j) = Prof.span PH - w + j by omega,
        show p + w - (w - j) = p + j by omega] at this
      exact this)
  obtain ⟨hAp, -, hTp, hAm, hTm⟩ := mateHeads_of_sel hsK.symm hbm (by omega)
    (Prof.isPaddedInverse_properPaddedInverse PH) (Prof.properPadded_zero_notMem PH)
    (Prof.properPadded_last_notMem PH) (Prof.isPaddedInverse_properPaddedInverse K)
    (Prof.properPadded_zero_notMem K) (Prof.properPadded_last_notMem K) c1 c2 cw cwT
    hCFs hIFs hCTs hITs
  -- the end heads in terms of the mate
  have hW0 : constantCoeff (jtSeries * uSer jtSeries (Prof.properPaddedInverse PH) *
      uSer jtSeries (antiT (Prof.properPaddedInverse PH))) ≠ 0 := by
    have h0 := hWK 0 (Nat.zero_le _)
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at h0
    rw [h0]
    exact constantCoeff_boardW_ne_zero hKpad h0K hlK
  have hGu := isUnit_det_gram (w := w) hW0
  have hsym := gram_symm (w := w) (K := LambdaField) (jtSeries * uSer jtSeries
    (Prof.properPaddedInverse PH) * uSer jtSeries (antiT (Prof.properPaddedInverse PH)))
  have hG : gram w (jtSeries * uSer jtSeries (Prof.properPaddedInverse PH) *
      uSer jtSeries (antiT (Prof.properPaddedInverse PH))) =
      gram w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) := by
    rw [← boardW_castBoard_span K hsK]; exact gram_congr hWK
  have hEA1 : E.A 1 = Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
      0 0 (w + 1) := by
    rw [hEA, headA_castBoard]; exact hAp.symm
  have hET1 : E.T 1 = Operators.blk (projOp (Prof.span K) (Prof.properPaddedInverse K) jtSeries)
      p p (w + 1) := by
    rw [hET, headT_castBoard]; rfl
  have hET1' : E.T 1 = Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
      (Prof.span PH - w) (Prof.span PH - w) (w + 1) := by
    rw [hET1]; exact hTp.symm
  have hAK : E.A 1 = Operators.blk (projOp (Prof.span K) (Prof.properPaddedInverse K) jtSeries)
      0 0 (w + 1) := by
    rw [hEA, headA_castBoard]; rfl
  have hEAm : E.A (-1) = Operators.blk (projOp (Prof.span PH)
      (antiT (Prof.properPaddedInverse PH)) jtSeries) 0 0 (w + 1) := by
    rw [hAm, ← hG, ← hET1]
    have h1 : E.T 1 = adj (gram w (jtSeries * uSer jtSeries (Prof.properPaddedInverse PH) *
        uSer jtSeries (antiT (Prof.properPaddedInverse PH)))) (E.A (-1)) := E.turn 1
    rw [h1, adj_adj hGu hsym]
  have hETm : E.T (-1) = Operators.blk (projOp (Prof.span PH)
      (antiT (Prof.properPaddedInverse PH)) jtSeries) (Prof.span PH - w) (Prof.span PH - w)
      (w + 1) := by
    rw [hTm, ← hG, ← hAK]
    have h2 := E.turn (-1)
    rw [neg_neg] at h2
    exact h2
  -- the opposite nonfirst differences of the two first heads
  have hs1 : p + w < Prof.span PH + 1 := by omega
  have hopp := hopp_chart_source hχp hF PF v hFeq hwid hm E
    (Prof.isPaddedInverse_properPaddedInverse PH) (Prof.properPadded_zero_notMem PH)
    (Prof.properPadded_last_notMem PH) hχv hEA1 hEAm hs1
  have hrev₂ : (((⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1)).rev : Fin _) : ℕ) = p := by
    simp only [Fin.val_rev]; omega
  have hLY : ∀ x z : Fin (p + w + 1), castBoard K hsK x z =
      compInv (Prof.properPaddedInverse PH) (⟨g₂, by omega⟩ : Fin (Prof.span PH + 1))
        (⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1))
        ⟨g₂ + x, by have := x.2; omega⟩ ⟨g₂ + z, by have := z.2; omega⟩ :=
    board_eq_blk_compInv R₂.comp (S := p + w) rfl hKpad (fun x => (f2c x).symm)
      (fun x => (f2r x).symm)
  have hs1' : ((⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1)).rev : ℕ) + w <
      Prof.span PH + 1 := by rw [hrev₂]; omega
  have hone : OneStartCase E := by
    refine oneStartCase_minus_of_board R₂ hrev₂ E hLY hKpad h0K hlK c1K c2K
      (fun i hi => (hWK i hi).symm) (by rw [hEA]; rfl) (by rw [hET]; rfl) hs1' hs1 ?_ ?_
    · intro x hx
      rw [cblk_eq_blk, bigP_eq_projOp, hET1']
      exact hfree x (by rw [hWW]; exact hx)
    · intro i hi j
      have := hopp i hi j
      rw [blk_bigP_congr (antiT (Prof.properPaddedInverse PH)) hrev₂ hs1' hs1, add_comm]
      exact this
  obtain ⟨B, B2, ℓ, b, σ, hc, hf, hs⟩ := hone
  intro x hx
  have hρ : rhoRow w (jtSeries * uSer jtSeries (Prof.properPaddedInverse PH) *
      uSer jtSeries (antiT (Prof.properPaddedInverse PH))) =
      rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) := by
    rw [← boardW_castBoard_span K hsK]
    exact rhoRow_congr hWK
  rw [← hρ] at hx
  have h := one_start_plus E B B2 σ hc hf hs hx
  unfold EndHeads.Δ at h
  rw [hEA, hET, headA_castBoard, headT_castBoard] at h
  exact h

end SkewRestorationClock.Cell
