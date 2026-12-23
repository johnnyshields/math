/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeFirstGenPair.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeFirstGen
import SkewRestorationClock.Cell.Pair20E
import SkewRestorationClock.Cell.Pair20Paired

/-!
# `freeFirstBorderDataAt_of_windows` at the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`eq:free-first`).  Every hypothesis of `freeFirstBorderDataAt_of_windows` is discharged at the
pair: the end heads `pairE K` of the cell board `K`, the children of the mate and of the source,
the cuts and the selections of the first window and of the end window `15`.  The conclusion is the
border data `pair_freeFirst_E'` proves directly.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries MvPolynomial

/-- **The border data of the positive read at the pair, through the general window statement.** -/
theorem pair_freeFirst_of_windows {S : ℕ+} (hS : 3 ≤ (S : ℕ))
    (O₁ : ProfileOcc pairSrc pairF 5) (O₂ : ProfileOcc pairMate pairF 5)
    (hO₂ : ∃ i, i < O₂.r ∧ O₂.a (i + 1) = 6)
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY)
    (hpaired : ∀ x, rhoRow 2 pairW ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 pairW) (cellN0 K - cellNp K)) *ᵥ x)) :
    FreeFirstBorderDataAt pairF S (O₂.mate.e 0) 3 (pairE K hpaired)
      (fun _ => Operators.blk
        (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) 3 3 (2 + 1))
      1 := by
  obtain ⟨hf, hfs, hd, hMne, hS5⟩ := pair_basic pairSchur
  obtain ⟨cP, r, hfe, hc, hcL, hr⟩ := pairF_linear
  obtain ⟨c15, c18, k3, k6⟩ := pairSrc_parentCuts
  have hsp : Prof.span pairSrc = 20 := pairSrc_span
  have hspm : Prof.span pairMate = 20 := pairMate_span
  have hst₂ : O₂.a 1 = 6 := by
    obtain ⟨i, hi, hai⟩ := hO₂
    have h12 : O₂.a 1 = 6 ∨ O₂.a 1 = 12 := pairMate_start O₂ O₂.r_pos
    have h1 : O₂.a 1 ≤ O₂.a (i + 1) := by
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact le_rfl
      · exact (O₂.flags.a_lt (by omega : 1 < i + 1) (by omega)).le
    omega
  have hne : O₁.a 1 ≠ O₂.a 1 := by
    have h13 : O₁.a 1 = 3 ∨ O₁.a 1 = 9 := pairSrc_start O₁ O₁.r_pos
    omega
  have hsa : 5 < O₂.a 1 := by omega
  have hspanP : Prof.span (compProfile pairMate_comp1) = 5 := span_compProfile pairMate_comp1
  have hw0 : 0 < Prof.span (compProfile pairMate_comp1) := by omega
  have htop : (⟨Prof.span (compProfile pairMate_comp1), hw0⟩ : ℕ+) = (5 : ℕ+) :=
    PNat.eq hspanP
  obtain ⟨e1, e2⟩ := pairG_childSel O₂ O₂.r_pos hK
  have hcut := pairG_childCuts O₂ O₂.r_pos hK
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last O₂.mate O₂.r_pos hK
  obtain ⟨hT1, hT2⟩ := pairE_T hK hpaired
  obtain ⟨hhead, hgram⟩ := pairG_window_heads O₂ O₂.r_pos hK
  obtain ⟨c3, cT3⟩ := pairG_boardCuts
  obtain ⟨LY0, CY0, IY0, h0⟩ := pairSrc_childBoard_exists hd O₁ O₁.r_pos
  have hL : LY0 = K := pair_child_eq O₁ O₂ O₁.r_pos O₂.r_pos h0 hK
  obtain ⟨e1s, e2s⟩ := pairSrc_childSel O₁ O₁.r_pos h0
  have hw₁ : 15 + (2 + 1) ≤ Prof.span pairSrc + 1 := by rw [hsp]; norm_num
  refine freeFirstBorderDataAt_of_windows (P₁ := pairSrc) (P₂ := pairMate) (f := pairF)
    (s := 5) (p := 3) (w := 2) (a := 15) hf hfs (by norm_num) hd O₁ O₂ pairSchur hMne
    (pair_properDet_eq pairSchur) hsa (by norm_num) rfl pairW_const hne (pairE K hpaired) _
    (compProfile pairMate_comp1) hw0 hf (cP := cP) (r := r) (by rw [htop]; exact hfe) hc
    (by rw [htop]; exact hcL) (by rw [htop]; exact hr) (by rw [htop]; exact hS5) 1
    (by simp [pairF]) hspanP (fun i k => pairG_hB S hS i k)
    (fun τ i k => pairG_hT S hS hK.1 (by rw [e1]; rfl) (by rw [e2]; rfl) hcut
      (pairE K hpaired) hT1 hT2 τ i k)
    (fun j => pairG_hρ S hS j) (fun i hi => pairG_hWag i hi)
    K CY IY hK.1 h0Y hlY hcut hcut (fun i hi => hgram i hi) (by simp [pairE]) hT1 rfl
    (fun k LY CY' IY' hk h => (pair_child_eq O₁ O₂ hk O₂.r_pos h hK))
    ?_ (by rw [hspm]; norm_num) c3 cT3 ?_ ?_ ?_ ?_ (by rw [hsp]) c15 c18 k3 k6 ?_ hw₁ ?_ ?_ ?_ ?_
  · intro LY CY' IY' h
    obtain ⟨e1', e2'⟩ := pairG_childSel O₂ O₂.r_pos h
    have h2 : IsPaddedInverse (mulMat 5 jtSeries) K CY' IY' := by
      rw [e1', e2', ← e1, ← e2]; exact hK.1
    exact ⟨h.1.unique h2, e1'.trans e1.symm, e2'.trans e2.symm⟩
  · intro x
    rw [mem_imgCol, e1]
    fin_cases x <;> simp [pairMate_cols]
  · intro x
    rw [mem_imgRow, e2]
    fin_cases x <;> simp [pairMate_rows]
  · intro x
    rw [e2, Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgRow]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pairMate_rows]
    fin_cases x <;> simp [hspm]
  · intro x
    rw [e1, Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgCol]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pairMate_cols]
    fin_cases x <;> simp [hspm]
  · intro i hi
    have := (pairSrc_window_heads O₁ O₁.r_pos h0).2 i hi
    rw [← this, hL]
    exact hgram i hi
  · intro c hc
    rw [posSet_imgCol pairSrc (by rw [hsp]; omega), pairSrc_cols, e1]
    simp only [posSet, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    interval_cases c <;> simp
  · intro c hc
    rw [posSet_imgRow pairSrc (by rw [hsp]; omega), pairSrc_rows, e2]
    simp only [posSet, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    interval_cases c <;> simp
  · intro j hj
    rw [Ribbon.mem_winSel_iff] at hj ⊢
    rw [e2] at hj
    rw [mem_imgRow, pairSrc_rows]
    fin_cases j <;> simp_all [winEmb]
  · intro j hj
    rw [Ribbon.mem_winSel_iff, mem_imgCol, pairSrc_cols] at hj
    rw [Finset.mem_insert, Ribbon.mem_winSel_iff, e1]
    fin_cases j <;> simp_all [winEmb]

end SkewRestorationClock.Cell
