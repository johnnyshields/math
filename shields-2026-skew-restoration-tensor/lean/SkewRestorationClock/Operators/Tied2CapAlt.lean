/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2CapAlt.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2CapFirst
import SkewRestorationClock.Ribbon.ChartAlt

/-!
# The neutral head is an allowed alternative of the initial head, on a chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:cap-table`, `eq:suffix`): "From `I` to either neutral head one
restores column 0 and either adds a row at `a` or removes a column at `a`."

`chart_alt_plain`, `chart_alt_turn`: for a proper legal chart with ribbon outer and an internal head `j`,
the head board of the plain board at the window `j p` is an allowed alternative (`Alt`) of the initial head
board at the window `0`, and the same for the turned board (whose initial head is the reflected terminal
head).  Both follow from `chart_heads` (the cap table) and `table_alts`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The plain neutral head is an alternative of the plain initial head.** -/
theorem chart_alt_plain {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ))
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D)
    (hb01 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 → ((e c : Fin (Prof.span PF + 1)) : ℕ) < 0)
    (hb02 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 + (χ.ω.width + 1) →
        ((e c : Fin (Prof.span PF + 1)) : ℕ) < 0 + (χ.ω.width + 1))
    (hbj1 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p → ((e c : Fin (Prof.span PF + 1)) : ℕ) < j * p)
    (hbj2 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p + (χ.ω.width + 1) →
        ((e c : Fin (Prof.span PF + 1)) : ℕ) < j * p + (χ.ω.width + 1)) :
    ∃ a, Alt (boardFlags (headBoard e hweak (by
        have := Nat.mul_le_mul_right p (show 1 ≤ span χ.D by omega)
        have h2 := hχ.span_data hF
        have h3 : Prof.span PF = span χ.D * p + χ.ω.width := by
          rw [← h2.1, hFeq, SkewGluing.span_translate]
          unfold Prof.span
          exact (Prof.span_cells (P := PF)).symm
        omega : 0 + (χ.ω.width + 1) ≤ Prof.span PF + 1) hb01 hb02))
      (boardFlags (headBoard e hweak (by
        have := Nat.mul_le_mul_right p hjM.le
        have h2 := hχ.span_data hF
        have h3 : Prof.span PF = span χ.D * p + χ.ω.width := by
          rw [← h2.1, hFeq, SkewGluing.span_translate]
          unfold Prof.span
          exact (Prof.span_cells (P := PF)).symm
        omega : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1) hbj1 hbj2)) a := by
  obtain ⟨cs, s, t, R, C, hs, ht, hbase, hmix, hRs, hCs, hset, h0, hM', hint⟩ :=
    chart_heads hχ hF hD PF v hFeq
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hB := PF.isConnectedSkew_cells
  have hcol0 : 0 ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 0).2 := by
    simp [headLists, wordY_zero]
  have hXspan : wordX PF.cells (Prof.span PF) = 1 := by
    have := wordX_span hB
    rwa [Prof.span_cells] at this
  have hwM : χ.ω.width ∈
      (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width (span χ.D)).1 := by
    simp only [headLists, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [← hspanP]; exact hXspan
  obtain ⟨⟨a, halt⟩, -⟩ := table_alts (cs := cs) (HN := headLists (wordX PF.cells)
      (wordY PF.cells) p χ.ω.width j) hs ht hRs hCs hbase hmix h0 hM' (hint j hj1 hjM) hcol0 hwM
  have hjp : j * p ≤ (span χ.D - 1) * p := Nat.mul_le_mul_right p (by omega)
  have hpos : 0 < j * p := Nat.mul_pos (by omega) (by omega)
  have hMp : span χ.D * p = (span χ.D - 1) * p + p := by
    rw [← Nat.succ_mul]; congr 1; omega
  refine ⟨a, ?_⟩
  rw [headBoard_flags_zero (p := p) hweak (by omega) (by omega) hb01 hb02,
    headBoard_flags_head (j := j) (p := p) hweak (a := j * p) rfl (by omega) (by omega) hpos hbj1
      hbj2]
  exact halt

/-- **The turned neutral head is an alternative of the turned initial head.**  The initial head of the
turned board is the reflection of the terminal head of the board; the turned head at the window `j p` is
the reflection of the head at `(M - j) p`. -/
theorem chart_alt_turn {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ))
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D)
    (hcM1 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < span χ.D * p →
        ((e c : Fin (Prof.span PF + 1)) : ℕ) < span χ.D * p)
    (hcM2 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < span χ.D * p + (χ.ω.width + 1) →
        ((e c : Fin (Prof.span PF + 1)) : ℕ) < span χ.D * p + (χ.ω.width + 1))
    (hcJ1 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - j) * p →
        ((e c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - j) * p)
    (hcJ2 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - j) * p + (χ.ω.width + 1) →
        ((e c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - j) * p + (χ.ω.width + 1))
    (hb01 : ∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 →
        ((turnPair e c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
          Fin (Prof.span PF + 1)).val < 0)
    (hb02 : ∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 + (χ.ω.width + 1) →
        ((turnPair e c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
          Fin (Prof.span PF + 1)).val < 0 + (χ.ω.width + 1))
    (hbj1 : ∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p →
        ((turnPair e c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
          Fin (Prof.span PF + 1)).val < j * p)
    (hbj2 : ∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p + (χ.ω.width + 1) →
        ((turnPair e c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
          Fin (Prof.span PF + 1)).val < j * p + (χ.ω.width + 1)) :
    ∃ a, Alt (boardFlags (headBoard (turnPair e) (turnPair_weak e hweak) (by
        have := Nat.mul_le_mul_right p (show 1 ≤ span χ.D by omega)
        have h2 := hχ.span_data hF
        have h3 : Prof.span PF = span χ.D * p + χ.ω.width := by
          rw [← h2.1, hFeq, SkewGluing.span_translate]
          unfold Prof.span
          exact (Prof.span_cells (P := PF)).symm
        omega : 0 + (χ.ω.width + 1) ≤ Prof.span PF + 1) hb01 hb02))
      (boardFlags (headBoard (turnPair e) (turnPair_weak e hweak) (by
        have := Nat.mul_le_mul_right p hjM.le
        have h2 := hχ.span_data hF
        have h3 : Prof.span PF = span χ.D * p + χ.ω.width := by
          rw [← h2.1, hFeq, SkewGluing.span_translate]
          unfold Prof.span
          exact (Prof.span_cells (P := PF)).symm
        omega : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1) hbj1 hbj2)) a := by
  obtain ⟨cs, s, t, R, C, hs, ht, hbase, hmix, hRs, hCs, hset, h0, hM', hint⟩ :=
    chart_heads hχ hF hD PF v hFeq
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hB := PF.isConnectedSkew_cells
  have hcol0 : 0 ∈ (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 0).2 := by
    simp [headLists, wordY_zero]
  have hXspan : wordX PF.cells (Prof.span PF) = 1 := by
    have := wordX_span hB
    rwa [Prof.span_cells] at this
  have hwM : χ.ω.width ∈
      (headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width (span χ.D)).1 := by
    simp only [headLists, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [← hspanP]; exact hXspan
  obtain ⟨-, ⟨a, halt⟩⟩ := table_alts (cs := cs) (HN := headLists (wordX PF.cells)
      (wordY PF.cells) p χ.ω.width (span χ.D - j)) hs ht hRs hCs hbase hmix h0 hM'
    (hint (span χ.D - j) (by omega) (by omega)) hcol0 hwM
  have hMj : (span χ.D - j) * p + j * p = span χ.D * p := by
    rw [← Nat.add_mul]; congr 1; omega
  have hjp : j * p ≤ span χ.D * p := Nat.mul_le_mul_right p hjM.le
  have hMjp : (span χ.D - j) * p ≤ (span χ.D - 1) * p := Nat.mul_le_mul_right p (by omega)
  have hMp : span χ.D * p = (span χ.D - 1) * p + p := by
    rw [← Nat.succ_mul]; congr 1; omega
  have hposM : 0 < span χ.D * p := Nat.mul_pos (by omega) (by omega)
  have hposJ : 0 < (span χ.D - j) * p := Nat.mul_pos (by omega) (by omega)
  have hoff0 : Prof.span PF + 1 - (0 + (χ.ω.width + 1)) = span χ.D * p := by omega
  have hoffj : Prof.span PF + 1 - (j * p + (χ.ω.width + 1)) = (span χ.D - j) * p := by omega
  have hc10 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < Prof.span PF + 1 - (0 + (χ.ω.width + 1)) →
        ((e c : Fin (Prof.span PF + 1)) : ℕ) < Prof.span PF + 1 - (0 + (χ.ω.width + 1)) := by
    rw [hoff0]; exact hcM1
  have hc20 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) <
        Prof.span PF + 1 - (0 + (χ.ω.width + 1)) + (χ.ω.width + 1) →
        ((e c : Fin (Prof.span PF + 1)) : ℕ) <
          Prof.span PF + 1 - (0 + (χ.ω.width + 1)) + (χ.ω.width + 1) := by
    rw [hoff0]; exact hcM2
  have hc1j : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < Prof.span PF + 1 - (j * p + (χ.ω.width + 1)) →
        ((e c : Fin (Prof.span PF + 1)) : ℕ) < Prof.span PF + 1 - (j * p + (χ.ω.width + 1)) := by
    rw [hoffj]; exact hcJ1
  have hc2j : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) <
        Prof.span PF + 1 - (j * p + (χ.ω.width + 1)) + (χ.ω.width + 1) →
        ((e c : Fin (Prof.span PF + 1)) : ℕ) <
          Prof.span PF + 1 - (j * p + (χ.ω.width + 1)) + (χ.ω.width + 1) := by
    rw [hoffj]; exact hcJ2
  refine ⟨a, ?_⟩
  rw [turn_window_flags e hweak (a := 0) (w := χ.ω.width) (by omega) (by omega) hb01 hb02 hc10 hc20,
    turn_window_flags e hweak (a := j * p) (w := χ.ω.width) (by omega) (by omega) hbj1 hbj2 hc1j
      hc2j,
    headBoard_flags_last (M := span χ.D) (p := p) hweak (a := Prof.span PF + 1 - (0 + (χ.ω.width + 1)))
      (by omega) hspanP (by omega) hposM hc10 hc20,
    headBoard_flags_head (j := span χ.D - j) (p := p) hweak
      (a := Prof.span PF + 1 - (j * p + (χ.ω.width + 1))) (by omega) (by omega) (by omega) hposJ
      hc1j hc2j]
  exact halt

end SkewRestorationClock.Operators
