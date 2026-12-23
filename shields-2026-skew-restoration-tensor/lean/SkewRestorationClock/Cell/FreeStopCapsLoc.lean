/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopCapsLoc.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.Tied2CapChart

/-!
# `CapStarts` on a chart with the neutrality of two heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private intervals»
(`eq:cap-table`) and «The end inclusions for ribbon outers» (`lem:unique-end`): the starts of the initial
head against the internal head `t p`.

`capStarts_of_chart_loc` is `capStarts_of_chart` with the ribbon hypothesis on the outer replaced by
the two facts it supplies to the proof: the heights of the outer agree at `t - 1, t` and at
`M - t - 1, M - t` (so that the heads `t` and `M - t` are neutral: `chart_heads_loc`, `chart_alt_plain_loc`,
`chart_alt_turn_loc`), and the cuts of the source board and of its turn at the windows `0`, `t p`,
`(M - t) p`, `M p`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words Matrix HahnSeries PowerSeries

/-- **The heads of a chart, neutral where the heights of the outer agree.** -/
theorem chart_heads_loc {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) :
    ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), s ≤ χ.ω.width ∧ t ≤ χ.ω.width ∧
      IsBase cs s t R C ∧ (s ≠ t ∨ ¬ cs.IsMixed) ∧ R ⊆ Finset.range (χ.ω.width + 1) ∧
      C ⊆ Finset.range (χ.ω.width + 1) ∧ diagramVariesSet PF.cells p = portSlots cs s t ∧
      headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 0 = slotHead cs s t R C 0 1 ∧
      headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width (span χ.D) = slotHead cs s t R C 1 0 ∧
      (∀ j, 1 ≤ j → j < span χ.D → heightB χ.D (j - 1) = heightB χ.D j →
        headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width j = slotHead cs s t R C 0 0 ∨
        headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width j = slotHead cs s t R C 1 1) := by
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hB := PF.isConnectedSkew_cells
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hN : span PF.cells = span χ.D * p + χ.ω.width := by rw [Prof.span_cells]; exact hspanP
  have hV := varies_le_two_of_chartOf hχ hF hB v hFeq
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, rfl⟩ := hF
    exact isConnectedSkew_translate t (hχ.1.2.2.2.isConnectedSkew_compose hχ.1.1)
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts hFc hχ.1 hF hχ.2 rfl hp hM hw hspanF
  have hhF : ∀ k, k ≤ Prof.span PF → heightB PF.cells k = heightB F k := by
    intro k hk
    rw [hFeq, heightB_translate PF.isConnectedSkew_cells v (by
      unfold Prof.span at hk; rw [Prof.span_cells]; exact hk)]
  obtain ⟨-, χ', h1, h2, h3, h4, hDM, -, -, -, -, -, hf3, -, s, t, hph, hs, ht, hset, hports⟩ :=
    prop_two_slots hB hp hM hw hN hV
  set w := χ.ω.width with hww
  have hcw := closedWord_wordX_wordY hB
  have hmix : s ≠ t ∨ ¬ χ'.ω.case.IsMixed := by
    obtain ⟨⟨-, -, -, -⟩, -, -, hm, -, -⟩ := MarkedInner.HasPhases.facts h1.2.2.2 hph
    by_cases hc : χ'.ω.case.IsMixed
    · exact Or.inl (by have := hm hc; omega)
    · exact Or.inr hc
  have hpb : ∀ j, j ≤ span χ.D → j * p + w ≤ span PF.cells := fun j hj => by
    have : j * p ≤ span χ.D * p := Nat.mul_le_mul_right p hj
    omega
  have hrep : ∀ j, j ≤ span χ.D → ∀ r, r ≤ w →
      (r ∉ rowSlots χ'.ω.case s t → wordX PF.cells (j * p + r) = wordX PF.cells r) ∧
      (r ∉ colSlots χ'.ω.case s t → wordY PF.cells (j * p + r) = wordY PF.cells r) := by
    intro j hj r hr
    have hmod : (j * p + r) % p = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have key : ∀ ℓ : Label, (ℓ, r) ∉ portSlots χ'.ω.case s t →
        word (wordX PF.cells) (wordY PF.cells) ℓ (j * p + r) =
          word (wordX PF.cells) (wordY PF.cells) ℓ r := by
      intro ℓ hℓ
      have hnv : ¬ Varies (span PF.cells) p (wordX PF.cells) (wordY PF.cells) ℓ r := fun hv => hℓ (by
        rw [← hset]; exact mem_variesSet.mpr ⟨by omega, hv⟩)
      exact not_varies_iff.mp hnv (j * p + r) r (by have := hpb j hj; omega) (by omega) hmod
        (Nat.mod_eq_of_lt (by omega))
    exact ⟨fun h => key .X (by rwa [← mem_rowSlots_iff]), fun h => key .Y (by
      rwa [← mem_colSlots_iff])⟩
  have h0 : PortEquations χ'.ω.case (wordX PF.cells) (wordY PF.cells) p s t 0 0 1 := by
    have := hports 0 (by omega)
    simpa [wordX_zero, wordY_zero] using this
  have hMp : PortEquations χ'.ω.case (wordX PF.cells) (wordY PF.cells) p s t (span χ.D) 1 0 := by
    have := hports (span χ.D) le_rfl
    have e1 := wordX_span h1.1
    have e2 := wordY_span h1.1
    rw [hDM] at e1 e2
    rwa [e1, e2] at this
  obtain ⟨hb, hI, hT⟩ := endHeads_eq (cs := χ'.ω.case) (M := span χ.D) hs ht hmix
    (fun j hj r hr => hrep j (by rcases hj with rfl | rfl <;> omega) r hr) h0 hMp
  set R := (slotHead χ'.ω.case s t (headLists (wordX PF.cells) (wordY PF.cells) p w 0).1
    (headLists (wordX PF.cells) (wordY PF.cells) p w 0).2 1 1).1 with hR
  set C := (slotHead χ'.ω.case s t (headLists (wordX PF.cells) (wordY PF.cells) p w 0).1
    (headLists (wordX PF.cells) (wordY PF.cells) p w 0).2 1 1).2 with hC
  have hRC : slotHead χ'.ω.case s t R C = slotHead χ'.ω.case s t
      (headLists (wordX PF.cells) (wordY PF.cells) p w 0).1
      (headLists (wordX PF.cells) (wordY PF.cells) p w 0).2 := by
    funext x y
    exact slotHead_slotHead χ'.ω.case s t _ _ 1 1 x y
  have hsub := slotHead_subset (cs := χ'.ω.case) (w := w) hs ht (R₀ := (headLists (wordX PF.cells) (wordY PF.cells) p w 0).1)
    (C₀ := (headLists (wordX PF.cells) (wordY PF.cells) p w 0).2) (by
      intro r hr; simp only [headLists, Finset.mem_filter] at hr; exact hr.1) (by
      intro r hr; simp only [headLists, Finset.mem_filter] at hr; exact hr.1) 1 1
  refine ⟨χ'.ω.case, s, t, R, C, hs, ht, hb, hmix, hsub.1, hsub.2, hset, hI, hT, fun j hj1 hj2 hjh => ?_⟩
  -- internal heads are neutral
  have hx := blockHead_eq (cs := χ'.ω.case) (j := j) (x := wordX χ'.D j) (y := wordY χ'.D j) hs ht
    hmix (hrep j hj2.le) (hports j hj2.le)
  rw [← hRC] at hx
  -- the outer bits are equal and binary
  have hh : ∀ k, k < span χ.D → heightB χ'.D k = heightB χ.D k := fun k hk => by
    rw [(hf3 k hk).1, hhF _ (by
      have := Nat.mul_le_mul_right p (show k + 1 ≤ span χ.D by omega)
      rw [hspanP]; nlinarith), ← (hfacts k hk).1]
  have hxy : wordX χ'.D j = wordY χ'.D j := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have e12 : heightB χ'.D (k + 1) = heightB χ'.D k := by
      rw [hh (k + 1) hj2, hh k (by omega)]
      simpa using hjh.symm
    have e3 := wordHeight_succ (wordX χ'.D) (wordY χ'.D) k
    change heightB χ'.D (k + 1) = heightB χ'.D k at e12
    unfold heightB at e12
    omega
  have hbin := (closedWord_wordX_wordY h1.1).binary_le (k := j) (by rw [hDM]; exact hj2.le)
  rcases hbin.1 with h | h
  · left; rw [hx, h, ← hxy, h]
  · right; rw [hx, h, ← hxy, h]

/-- **The plain head at `j p` is an alternative of the initial head.** -/
theorem chart_alt_plain_loc {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ))
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D)
    (hjh : heightB χ.D (j - 1) = heightB χ.D j)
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
    chart_heads_loc hχ hF PF v hFeq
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
      (wordY PF.cells) p χ.ω.width j) hs ht hRs hCs hbase hmix h0 hM' (hint j hj1 hjM hjh) hcol0 hwM
  have hjp : j * p ≤ (span χ.D - 1) * p := Nat.mul_le_mul_right p (by omega)
  have hpos : 0 < j * p := Nat.mul_pos (by omega) (by omega)
  have hMp : span χ.D * p = (span χ.D - 1) * p + p := by
    rw [← Nat.succ_mul]; congr 1; omega
  refine ⟨a, ?_⟩
  rw [headBoard_flags_zero (p := p) hweak (by omega) (by omega) hb01 hb02,
    headBoard_flags_head (j := j) (p := p) hweak (a := j * p) rfl (by omega) (by omega) hpos hbj1
      hbj2]
  exact halt

/-- **The turned head at `j p` is an alternative of the turned initial head.** -/
theorem chart_alt_turn_loc {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ))
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D)
    (hjh : heightB χ.D (span χ.D - j - 1) = heightB χ.D (span χ.D - j))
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
    chart_heads_loc hχ hF PF v hFeq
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
    (hint (span χ.D - j) (by omega) (by omega) hjh) hcol0 hwM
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

/-- **The initial head against the internal head `t` on a chart, with the neutrality of two heads.** -/
theorem capStarts_of_chart_loc {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) {r : ℕ}
    (PF : Profile (r + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    {CF IF : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (eF : CF ≃ IF)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hjh : heightB χ.D (t - 1) = heightB χ.D t)
    (hjhR : heightB χ.D (span χ.D - t - 1) = heightB χ.D (span χ.D - t))
    (cutsF : ∀ t', (∃ j, j ≤ span χ.D ∧ t' = j * p ∧
        (j = 0 ∨ j = t ∨ j = span χ.D - t ∨ j = span χ.D)) →
      IsCut (Prof.properPaddedInverse PF) t' ∧
        IsCut (Prof.properPaddedInverse PF) (t' + (χ.ω.width + 1)))
    (cutsG : ∀ t', (∃ j, j ≤ span χ.D ∧ t' = j * p ∧
        (j = 0 ∨ j = t ∨ j = span χ.D - t ∨ j = span χ.D)) →
      IsCut (antiT (Prof.properPaddedInverse PF)) t' ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (t' + (χ.ω.width + 1)))
    {s : Lambda} {d : ℕ} (hs : Prime s)
    (hCS : ColorSpan s d)
    (hmaxP : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d')
    (hmaxT : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d') :
    CapStarts eF s p χ.ω.width t := by
  classical
  obtain ⟨c1, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
  subst c1 c2
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have h0F := Prof.properPadded_zero_notMem PF
  have hlF := Prof.properPadded_last_notMem PF
  obtain ⟨hF2, h0T, hlT⟩ := board_antiT hF h0F hlF
  have heT := turnPair_mono eF heF
  have hwT := turnPair_weak eF hwF
  have bal : ∀ j, j ≤ span χ.D → (j = 0 ∨ j = t ∨ j = span χ.D - t ∨ j = span χ.D) →
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p → ((eF c : Fin (Prof.span PF + 1)) : ℕ) < j * p) ∧
      (∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p + (χ.ω.width + 1) →
          ((eF c : Fin (Prof.span PF + 1)) : ℕ) < j * p + (χ.ω.width + 1)) := fun j hj hS =>
    ⟨balanced_of_isCut heF hwF hF (cutsF _ ⟨j, hj, rfl, hS⟩).1,
      balanced_of_isCut heF hwF hF (cutsF _ ⟨j, hj, rfl, hS⟩).2⟩
  have hsplit : ∀ j, j ≤ span χ.D → (span χ.D - j) * p + j * p = span χ.D * p := fun j hj => by
    rw [← Nat.add_mul]; congr 1; omega
  have balT : ∀ j, j ≤ span χ.D → (j = 0 ∨ j = t ∨ j = span χ.D - t ∨ j = span χ.D) →
      (∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
        ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p →
          ((turnPair eF c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
            Fin (Prof.span PF + 1)).val < j * p) ∧
      (∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
        ((c : Fin (Prof.span PF + 1)) : ℕ) < j * p + (χ.ω.width + 1) →
          ((turnPair eF c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
            Fin (Prof.span PF + 1)).val < j * p + (χ.ω.width + 1)) := fun j hj hS => by
    have h1 := hsplit j hj
    refine ⟨fun c hc => turn_cut eF (D := (span χ.D - j) * p + (χ.ω.width + 1)) (k := j * p)
        (by omega) (bal (span χ.D - j) (by omega) (by omega)).2 c hc,
      fun c hc => turn_cut eF (D := (span χ.D - j) * p) (k := j * p + (χ.ω.width + 1))
        (by omega) (bal (span χ.D - j) (by omega) (by omega)).1 c hc⟩
  have hb01 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 → ((eF c : Fin (Prof.span PF + 1)) : ℕ) < 0 :=
    fun c hc => absurd hc (Nat.not_lt_zero _)
  have hb02 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 + (χ.ω.width + 1) →
        ((eF c : Fin (Prof.span PF + 1)) : ℕ) < 0 + (χ.ω.width + 1) := fun c hc => by
    have := (bal 0 (Nat.zero_le _) (by omega)).2 c (by simpa using hc)
    simpa using this
  have hT01 : ∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 →
        ((turnPair eF c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
          Fin (Prof.span PF + 1)).val < 0 := fun c hc => absurd hc (Nat.not_lt_zero _)
  have hT02 : ∀ c : (Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span PF + 1)) : ℕ) < 0 + (χ.ω.width + 1) →
        ((turnPair eF c : (Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) :
          Fin (Prof.span PF + 1)).val < 0 + (χ.ω.width + 1) := fun c hc => by
    have := (balT 0 (Nat.zero_le _) (by omega)).2 c (by simpa using hc)
    simpa using this
  have htp : t * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht.le
  have plain := capStarts_global (a₀ := t * p) (σ := d) (w := χ.ω.width) heF hwF hF hs hCS
    (by omega) (by omega) hb01 hb02 (bal t ht.le (by omega)).1 (bal t ht.le (by omega)).2 h0F
    (chart_alt_plain_loc hχ hF' PF v hFeq eF hwF ht1 ht hjh hb01 hb02 (bal t ht.le (by omega)).1 (bal t ht.le (by omega)).2)
    hmaxP
  have turned := capStarts_global (e := turnPair eF) (L := antiT (Prof.properPaddedInverse PF))
    (a₀ := t * p) (σ := d) (w := χ.ω.width) heT hwT hF2 hs hCS (by omega) (by omega) hT01 hT02
    (balT t ht.le (by omega)).1 (balT t ht.le (by omega)).2 h0T
    (chart_alt_turn_loc hχ hF' PF v hFeq eF hwF ht1 ht hjhR (bal (span χ.D) le_rfl (by omega)).1
      (bal (span χ.D) le_rfl (by omega)).2 (bal (span χ.D - t) (by omega) (by omega)).1 (bal (span χ.D - t) (by omega) (by omega)).2
      hT01 hT02 (balT t ht.le (by omega)).1 (balT t ht.le (by omega)).2)
    hmaxT
  exact ⟨fun y hy => plain y hy, fun y hy => turned y hy⟩

end SkewRestorationClock.Operators
