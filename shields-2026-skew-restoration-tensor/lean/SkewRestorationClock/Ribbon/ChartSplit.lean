/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ChartSplit.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.ChartAlt

/-!
# The splits of the source of a ribbon chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:private-count`): `source_split_bound` on an actual chart.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words

section Helpers

variable {n : ℕ} {P : Profile n}

theorem headBoard_flags_head {e : (Finset.univ.image (Prof.properCol P)) ≃
      (Finset.univ.image (Prof.properRow P))}
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol P)),
      ((c : Fin (Prof.span P + 1)) : ℕ) ≤ ((e c : Fin (Prof.span P + 1)) : ℕ)) {j p w a : ℕ}
    (haj : a = j * p) (hw : a + (w + 1) ≤ Prof.span P + 1)
    (hlt : j * p + w < Prof.span P) (hpos : 0 < j * p)
    (hb1 : ∀ c : (Finset.univ.image (Prof.properCol P)),
      ((c : Fin (Prof.span P + 1)) : ℕ) < a → ((e c : Fin (Prof.span P + 1)) : ℕ) < a)
    (hb2 : ∀ c : (Finset.univ.image (Prof.properCol P)),
      ((c : Fin (Prof.span P + 1)) : ℕ) < a + (w + 1) →
        ((e c : Fin (Prof.span P + 1)) : ℕ) < a + (w + 1)) :
    boardFlags (headBoard e hweak hw hb1 hb2) =
      headLists (Words.wordX P.cells) (Words.wordY P.cells) p w j := by
  subst haj
  unfold headBoard
  exact boardFlags_winPair_head P hw hlt hpos _

theorem headBoard_flags_zero {e : (Finset.univ.image (Prof.properCol P)) ≃
      (Finset.univ.image (Prof.properRow P))}
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol P)),
      ((c : Fin (Prof.span P + 1)) : ℕ) ≤ ((e c : Fin (Prof.span P + 1)) : ℕ)) {p w : ℕ}
    (hw : 0 + (w + 1) ≤ Prof.span P + 1) (hlt : w < Prof.span P)
    (hb1 : ∀ c : (Finset.univ.image (Prof.properCol P)),
      ((c : Fin (Prof.span P + 1)) : ℕ) < 0 → ((e c : Fin (Prof.span P + 1)) : ℕ) < 0)
    (hb2 : ∀ c : (Finset.univ.image (Prof.properCol P)),
      ((c : Fin (Prof.span P + 1)) : ℕ) < 0 + (w + 1) →
        ((e c : Fin (Prof.span P + 1)) : ℕ) < 0 + (w + 1)) :
    boardFlags (headBoard e hweak hw hb1 hb2) =
      ((headLists (Words.wordX P.cells) (Words.wordY P.cells) p w 0).1,
        ((headLists (Words.wordX P.cells) (Words.wordY P.cells) p w 0).2).erase 0) := by
  unfold headBoard
  exact boardFlags_winPair_head_zero P hw hlt _

theorem headBoard_flags_last {e : (Finset.univ.image (Prof.properCol P)) ≃
      (Finset.univ.image (Prof.properRow P))}
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol P)),
      ((c : Fin (Prof.span P + 1)) : ℕ) ≤ ((e c : Fin (Prof.span P + 1)) : ℕ)) {M p w a : ℕ}
    (haj : a = M * p) (hspan : Prof.span P = M * p + w) (hw : a + (w + 1) ≤ Prof.span P + 1)
    (hpos : 0 < M * p)
    (hb1 : ∀ c : (Finset.univ.image (Prof.properCol P)),
      ((c : Fin (Prof.span P + 1)) : ℕ) < a → ((e c : Fin (Prof.span P + 1)) : ℕ) < a)
    (hb2 : ∀ c : (Finset.univ.image (Prof.properCol P)),
      ((c : Fin (Prof.span P + 1)) : ℕ) < a + (w + 1) →
        ((e c : Fin (Prof.span P + 1)) : ℕ) < a + (w + 1)) :
    boardFlags (headBoard e hweak hw hb1 hb2) =
      (((headLists (Words.wordX P.cells) (Words.wordY P.cells) p w M).1).erase w,
        (headLists (Words.wordX P.cells) (Words.wordY P.cells) p w M).2) := by
  subst haj
  unfold headBoard
  exact boardFlags_winPair_head_last P hspan hw hpos _

theorem zero_mem_winSel_rev {m : ℕ} (S : Finset (Fin (m + 1))) {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hlt : a + w < m + 1) :
    (0 : Fin (w + 1)) ∈ (winSel a w hw S).map Fin.revPerm.toEmbedding ↔
      (⟨a + w, hlt⟩ : Fin (m + 1)) ∈ S := by
  rw [mem_rev_map, mem_winSel_iff]
  have h1 : Fin.rev (0 : Fin (w + 1)) = Fin.last w := by simp
  rw [h1]
  have : winEmb a w hw (Fin.last w) = ⟨a + w, hlt⟩ := Fin.ext (by simp [winEmb])
  rw [this]

theorem zero_notMem_winSel_zero {m : ℕ} (S : Finset (Fin (m + 1))) {w : ℕ} (hw : 0 + (w + 1) ≤ m + 1)
    (h : (⟨0, by omega⟩ : Fin (m + 1)) ∉ S) : (0 : Fin (w + 1)) ∉ winSel 0 w hw S := by
  rw [mem_winSel_iff]
  have : winEmb 0 w hw 0 = ⟨0, by omega⟩ := Fin.ext (by simp [winEmb])
  rw [this]; exact h

end Helpers

theorem chart_split_bound {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hw2 : χ.ω.width + 2 ≤ p)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ))
    {s₀ : Lambda} {σ : ℕ} (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ)
    {qf qf' : ℕ} {x x' : ℕ → ℕ} (hx : Enum (startsColor e s₀) qf x)
    (hx' : Enum (startsColor (turnPair e) s₀) qf' x') (hx0 : x 0 = 0) (hx0' : x' 0 = 0) :
    ∃ rp rn n : ℕ, rp = ((startsColor e s₀).filter fun t => t < χ.ω.width + 1).card ∧
      rn = ((startsColor (turnPair e) s₀).filter fun t => t < χ.ω.width + 1).card ∧
      n = ((startsColor e s₀).filter fun t => χ.ω.width + 1 ≤ t ∧ t < p).card ∧
      n = ((startsColor (turnPair e) s₀).filter fun t => χ.ω.width + 1 ≤ t ∧ t < p).card ∧
      ∀ i j, i + j = rp + rn + n + 1 → i ≤ qf → j ≤ qf' →
        p + χ.ω.width - σ ≤ x i + x' j := by
  obtain ⟨hmJ, c1, cP, cQ, cJ, cD, cE⟩ :=
    chart_cuts_of_pairing hχ hF hD PF PH v hFeq hS (by omega) e he hweak
  have hrep : ∀ y, y < p - (χ.ω.width + 1) →
      (χ.ω.width + 1 + y ∈ startsColor e s₀ ↔
        (span χ.D - 1) * p + (χ.ω.width + 1) + y ∈ startsColor e s₀) :=
    fun y hy => chart_hrep hχ hF PF v hFeq hw2 e he hweak c1 cP cD cE s₀ hy
  obtain ⟨cs, s, t, R, C, hs, ht, hbase, hmix, hRs, hCs, hset, h0, hM', hint⟩ :=
    chart_heads hχ hF hD PF v hFeq
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hB := PF.isConnectedSkew_cells
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨k, hk⟩ : ∃ k, span χ.D = k + 1 := ⟨span χ.D - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hkk : span χ.D - 1 = k := by omega
  have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by omega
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
  obtain ⟨⟨a₂, halt₂⟩, -⟩ := table_alts (cs := cs) (HN := headLists (wordX PF.cells)
      (wordY PF.cells) p χ.ω.width k) hs ht hRs hCs hbase hmix h0 hM'
    (hint k hk1 (by omega)) hcol0 hwM
  obtain ⟨-, ⟨a₁, halt₁⟩⟩ := table_alts (cs := cs) (HN := headLists (wordX PF.cells)
      (wordY PF.cells) p χ.ω.width 1) hs ht hRs hCs hbase hmix h0 hM'
    (hint 1 le_rfl (by omega)) hcol0 hwM
  obtain ⟨L, rfl⟩ : ∃ L, p = χ.ω.width + 1 + L + 1 := ⟨p - χ.ω.width - 2, by omega⟩
  rw [hkk] at cJ cD cE hrep hmJ
  have hkp0 : 0 < k * (χ.ω.width + 1 + L + 1) := Nat.mul_pos (by omega) (by omega)
  refine source_split_bound (w := χ.ω.width) (L := L) (J := k * (χ.ω.width + 1 + L + 1)) (σ := σ)
    e he hweak hs₀ hCS hmJ c1 cP cQ cJ cD cE (fun y hy => hrep y (by omega)) hx hx' hx0 hx0' (a₁ := a₁) (a₂ := a₂)
    ?_ ?_ ?_ ?_
  · -- `alt₁`
    rw [hk] at halt₁
    have hMp : (k + 1) * (χ.ω.width + 1 + L + 1) =
        k * (χ.ω.width + 1 + L + 1) + (χ.ω.width + 1 + L + 1) := by ring
    have h1p : 1 * (χ.ω.width + 1 + L + 1) = χ.ω.width + 1 + L + 1 := one_mul _
    have hkp : 0 < k * (χ.ω.width + 1 + L + 1) := Nat.mul_pos (by omega) (by omega)
    have hposM : 0 < (k + 1) * (χ.ω.width + 1 + L + 1) := by omega
    have hoff : Prof.span PF + 1 - (0 + (χ.ω.width + 1)) =
        k * (χ.ω.width + 1 + L + 1) + (χ.ω.width + 1 + L + 1) := by omega
    have hc1' : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < Prof.span PF + 1 - (0 + (χ.ω.width + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < Prof.span PF + 1 - (0 + (χ.ω.width + 1)) := by
      rw [hoff]; exact cE
    have hc2' : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) <
          Prof.span PF + 1 - (0 + (χ.ω.width + 1)) + (χ.ω.width + 1) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) <
            Prof.span PF + 1 - (0 + (χ.ω.width + 1)) + (χ.ω.width + 1) := by
      intro c hc; have := (e c).1.2; omega
    rw [turn_window_flags e hweak (a := 0) (w := χ.ω.width) (by omega) (by omega) _ _ hc1' hc2',
      headBoard_flags_last (M := k + 1) (p := χ.ω.width + 1 + L + 1) hweak
        (a := Prof.span PF + 1 - (0 + (χ.ω.width + 1))) (by omega) (by omega) (by omega) (by omega)
        hc1' hc2', boardFlags_turn,
      headBoard_flags_head (j := 1) (p := χ.ω.width + 1 + L + 1) hweak (a := χ.ω.width + 1 + L + 1)
        (by omega) (by omega) (by omega) (by omega) cP cQ]
    exact halt₁
  · -- `h0I₁`
    intro h
    rw [mem_winSel_iff, mem_rev_map] at h
    have : Fin.rev (winEmb 0 (χ.ω.width) (by omega) 0) = Fin.last (Prof.span PF) :=
      Fin.ext (by simp [winEmb])
    rw [this] at h
    exact Prof.properPadded_last_notMem PF h
  · -- `alt₂`
    have hkp : 0 < k * (χ.ω.width + 1 + L + 1) := Nat.mul_pos (by omega) (by omega)
    rw [turn_turn_flags e hweak (a := χ.ω.width + 1 + L + 1) (w := χ.ω.width)
      (J := k * (χ.ω.width + 1 + L + 1)) (by omega) (by omega) (by omega) _ _ cJ cD,
      headBoard_flags_head (j := k) (p := χ.ω.width + 1 + L + 1) hweak
        (a := k * (χ.ω.width + 1 + L + 1)) rfl (by omega) (by omega) hkp cJ cD,
      headBoard_flags_zero (p := χ.ω.width + 1 + L + 1) hweak (by omega) (by omega)]
    exact halt₂
  · -- `h0I₂`
    exact zero_notMem_winSel_zero _ _ (fun h => Prof.properPadded_zero_notMem PF h)

end SkewRestorationClock.Ribbon
