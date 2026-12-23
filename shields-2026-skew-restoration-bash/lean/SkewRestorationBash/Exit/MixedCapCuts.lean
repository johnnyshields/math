/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSourceCuts
import SkewRestorationBash.Exit.MixedCapReaderStart
import SkewRestorationBash.Exit.MixedSourceTurned

/-!
# The last component of the forward cap is a cut of the zero board

The first cap of the forward source is the zero board with column zero and row \(t\) deleted.  A
square block \([c,w]\) of the cap with \(c>t\) is a square block of the zero board, since the two
deleted flags lie below \(c\).  So the start \(c\) of the last square component of the cap is a cut
of the interior zero board: the prefix flag counts of the zero board agree before \(c\).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The flags of the actual cap of a connected diagram are its closed words at positive positions. -/
theorem cap_flags_of_words {D : Diagram} (hD : IsConnectedSkew D) {N w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hw : w < N + 1)
    (hcut : HasPhysicalSquareCutBefore D (w + 1)) :
    ∀ x : Fin (w + 1),
      (x ∈ (OneTailActualCap.ofCut D w hcut).rows ↔ 1 ≤ x.val ∧ Xw D (x.val : ℤ) = 1) ∧
      (x ∈ (OneTailActualCap.ofCut D w hcut).cols ↔ 1 ≤ x.val ∧ Yw D (x.val : ℤ) = 1) := by
  classical
  have ha : 0 + (w + 1) ≤ N + 1 := by omega
  have hfl := one_tail_original_cap_flag_ranges (⟨D, hT⟩ : NoTailRead N)
    (OneTailActualCap.ofCut D w hcut) hcut ha
  have memR : ∀ (q : ℕ) (hq : q < N + 1), (⟨q, hq⟩ : Fin (N + 1)) ∈
      Set.range (wholeProperRows (cellProfile D).2 hT) ↔ (1 ≤ q ∧ Xw D (q : ℤ) = 1) := by
    intro q hq
    by_cases h0q : q = 0
    · subst h0q
      constructor
      · rintro ⟨i, hi⟩
        exact absurd (hi.trans rfl) (whole_proper_rows_ne_zero _ _ i)
      · intro h; omega
    · exact (proper_row_mem_iff_Xw D hD hT (by omega) (by omega) hq).trans
        ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  have memC : ∀ (q : ℕ) (hq : q < N + 1), (⟨q, hq⟩ : Fin (N + 1)) ∈
      Set.range (wholeProperCols (cellProfile D).2 hT) ↔ (1 ≤ q ∧ Yw D (q : ℤ) = 1) := by
    intro q hq
    by_cases h0q : q = 0
    · subst h0q
      constructor
      · rintro ⟨i, hi⟩
        exact absurd (hi.trans rfl) (whole_proper_cols_ne_zero _ _ i)
      · intro h; omega
    · exact (proper_col_mem_iff_Yw D hD hT (by omega) (by omega) hq).trans
        ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  intro x
  have hx := x.isLt
  refine ⟨?_, ?_⟩
  · rw [← (hfl x).1]
    exact (memR (0 + x.val) (by omega)).trans (by simp)
  · rw [← (hfl x).2]
    exact (memC (0 + x.val) (by omega)).trans (by simp)

/-- A square block of the cap starting at \(c\) has equal row and column counts of closed words. -/
theorem cap_suffix_counts_of_readerStart {D : Diagram} (hD : IsConnectedSkew D) {N w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hw : w < N + 1)
    (hcut : HasPhysicalSquareCutBefore D (w + 1)) {c : Fin (w + 1)}
    (hc : BlockCorner.ReaderStart (OneTailActualCap.ofCut D w hcut) c) :
    (Finset.univ.filter (fun x : Fin (w + 1) =>
        c.val ≤ x.val ∧ Xw D (x.val : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (w + 1) => c.val ≤ x.val ∧ Yw D (x.val : ℤ) = 1)).card := by
  classical
  have hfl := cap_flags_of_words hD hT hw hcut
  have hb := hc.bal0
  unfold LastComponent.bal at hb
  have e1 : ((OneTailActualCap.ofCut D w hcut).rows.map Fin.valEmbedding).filter
      (fun x => c.val ≤ x) =
      ((Finset.univ.filter (fun x : Fin (w + 1) => c.val ≤ x.val ∧ Xw D (x.val : ℤ) = 1)).map
        Fin.valEmbedding) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hy, ((hfl x).1.mp hx).2⟩, rfl⟩
    · rintro ⟨x, ⟨hy, hX⟩, rfl⟩
      have h1 : 1 ≤ x.val := by have := hc.pos; omega
      exact ⟨⟨x, ((hfl x).1.mpr ⟨h1, hX⟩), rfl⟩, hy⟩
  have e2 : ((OneTailActualCap.ofCut D w hcut).cols.map Fin.valEmbedding).filter
      (fun x => c.val ≤ x) =
      ((Finset.univ.filter (fun x : Fin (w + 1) => c.val ≤ x.val ∧ Yw D (x.val : ℤ) = 1)).map
        Fin.valEmbedding) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hy, ((hfl x).2.mp hx).2⟩, rfl⟩
    · rintro ⟨x, ⟨hy, hY⟩, rfl⟩
      have h1 : 1 ≤ x.val := by have := hc.pos; omega
      exact ⟨⟨x, ((hfl x).2.mpr ⟨h1, hY⟩), rfl⟩, hy⟩
  rw [e1, e2, Finset.card_map, Finset.card_map] at hb
  omega

/-- Equal totals and equal suffix counts give equal prefix counts. -/
theorem prefix_counts_of_suffix {w : ℕ} (R C : Fin (w + 1) → Prop) [DecidablePred R]
    [DecidablePred C] (L : ℕ)
    (htot : (Finset.univ.filter R).card = (Finset.univ.filter C).card)
    (hs : (Finset.univ.filter (fun x : Fin (w + 1) => L ≤ x.val ∧ R x)).card =
      (Finset.univ.filter (fun x : Fin (w + 1) => L ≤ x.val ∧ C x)).card) :
    (Finset.univ.filter (fun x : Fin (w + 1) => x.val < L ∧ R x)).card =
      (Finset.univ.filter (fun x : Fin (w + 1) => x.val < L ∧ C x)).card := by
  have hR := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter R)
    (fun x : Fin (w + 1) => x.val < L)
  have hC := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter C)
    (fun x : Fin (w + 1) => x.val < L)
  have e1 : (Finset.univ.filter R).filter (fun x : Fin (w + 1) => x.val < L) =
      Finset.univ.filter (fun x : Fin (w + 1) => x.val < L ∧ R x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
  have e2 : (Finset.univ.filter R).filter (fun x : Fin (w + 1) => ¬ x.val < L) =
      Finset.univ.filter (fun x : Fin (w + 1) => L ≤ x.val ∧ R x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact and_comm
  have e3 : (Finset.univ.filter C).filter (fun x : Fin (w + 1) => x.val < L) =
      Finset.univ.filter (fun x : Fin (w + 1) => x.val < L ∧ C x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
  have e4 : (Finset.univ.filter C).filter (fun x : Fin (w + 1) => ¬ x.val < L) =
      Finset.univ.filter (fun x : Fin (w + 1) => L ≤ x.val ∧ C x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact and_comm
  rw [e1, e2] at hR
  rw [e3, e4] at hC
  omega

/-- **A last square component of the forward cap is a cut of the interior zero board.**  If the
last square component of the first cap of an all-east mixed (c) source starts at \(c>t\), the
interior window words at pin one have equal prefix counts before \(c\). -/
theorem mixed_c_forward_cut_of_cap {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    {c : Fin (χ.ω.width + 1)}
    (hcR : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) c)
    (htc : t < (c.val : ℤ)) :
    (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < c.val ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < c.val ∧ Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, -, cF, -⟩ := ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hwN : χ.ω.width < N + 1 := by
    have : χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨-, B, hB, -⟩ := tts_read_band_board hF hFTop hN hwp cF (j := 1) (by omega) (by omega)
  have htot : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card := by
    have e1 : B.rows = Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hB x).1]
    have e2 : B.cols = Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hB x).2]
    rw [← e1, ← e2]; exact B.card_rows_eq_card_cols
  have hcap := cap_suffix_counts_of_readerStart hF hFTop hwN hcut hcR
  refine prefix_counts_of_suffix _ _ c.val htot ?_
  have hD := hχ.1.1
  have hflags : ∀ x : Fin (χ.ω.width + 1), c.val ≤ x.val →
      ((Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1 ↔
          Xw (χ.ω.compose χ.D) (x.val : ℤ) = 1) ∧
        (Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1 ↔
          Yw (χ.ω.compose χ.D) (x.val : ℤ) = 1)) := by
    intro x hx
    have hxw : x.val ≤ χ.ω.width := Nat.lt_succ_iff.mp x.isLt
    have hp1 := mixed_c_source_pin_flags hχ hW hc hI hph (j := 1) (by omega) (by omega)
      (hAE 1 (by omega) (by omega)) hxw
    have hp0 := mixed_c_source_pin_words hχ hW hc hph (j := 0) (Nat.zero_le _) hxw
    simp only [Nat.zero_mul, Nat.zero_add] at hp0
    have hxt : ¬ ((x.val : ℕ) : ℤ) = t := by omega
    have hX0 : Xw χ.D ((0 : ℕ) : ℤ) = 0 := Xw_zero _
    refine ⟨?_, ?_⟩
    · rw [hp1.1, hp0.1, hX0]
      by_cases hs : ((x.val : ℕ) : ℤ) = s
      · rw [ite_eq_left hs]; simp [hs]
      · rw [ite_eq_right hs, ite_eq_right hxt]
        simp [hs, hxt]
    · rw [hp1.2, hp0.2]
  have e1 : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => c.val ≤ x.val ∧
        Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        c.val ≤ x.val ∧ Xw (χ.ω.compose χ.D) (x.val : ℤ) = 1)) := by
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, ((hflags x h1).1.mp h2)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, ((hflags x h1).1.mpr h2)⟩
  have e2 : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => c.val ≤ x.val ∧
        Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        c.val ≤ x.val ∧ Yw (χ.ω.compose χ.D) (x.val : ℤ) = 1)) := by
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, ((hflags x h1).2.mp h2)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, ((hflags x h1).2.mpr h2)⟩
  rw [e1, e2]; exact hcap

/-- **A last square component of the turned cap is a cut of the interior zero board.**  If the last
square component of the turned first cap starts at \(c>w-s\), the interior window words at pin one
have equal prefix counts before \(w+1-c\): the turned flags are the reflected forward flags with
rows and columns exchanged. -/
theorem mixed_c_turned_cut_of_cap {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {c : Fin (χ.ω.width + 1)}
    (hcR : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) c)
    (hsc : (χ.ω.width : ℤ) - s < c.val) :
    (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - c.val ∧
          Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - c.val ∧
          Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, -⟩ := ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hD := hχ.1.1
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hwN : χ.ω.width < N + 1 := by
    have : χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hcap := cap_suffix_counts_of_readerStart (isConnectedSkew_rotate hF) hGr hwN hcutr hcR
  have hXM : Xw χ.D ((span χ.D : ℕ) : ℤ) = 1 := Xw_span (by exact_mod_cast (by omega : 0 < span χ.D))
  have hYM : Yw χ.D ((span χ.D : ℕ) : ℤ) = 0 := Yw_span (by exact_mod_cast (by omega : 0 < span χ.D))
  have hsw := hph.2.1
  -- flags of the turned cap at positions from the start, as reflected forward flags
  have hflags : ∀ x : Fin (χ.ω.width + 1), c.val ≤ x.val →
      (Xw (rotate (χ.ω.compose χ.D)) (x.val : ℤ) = 1 ↔
        Yw (χ.ω.compose χ.D)
          ((1 * χ.ω.period.toNat + (Fin.rev x).val : ℕ) : ℤ) = 1) ∧
      (Yw (rotate (χ.ω.compose χ.D)) (x.val : ℤ) = 1 ↔
        Xw (χ.ω.compose χ.D)
          ((1 * χ.ω.period.toNat + (Fin.rev x).val : ℕ) : ℤ) = 1) := by
    intro x hx
    have hxw : x.val ≤ χ.ω.width := Nat.lt_succ_iff.mp x.isLt
    have hr : (Fin.rev x).val = χ.ω.width - x.val := by have := Fin.val_rev x; omega
    have hT := mixed_c_source_turned_words hF hFspan (j := 0) (Nat.zero_le _) hxw
    have hPM := mixed_c_source_pin_words hχ hW hc hph (j := span χ.D) le_rfl
      (k := χ.ω.width - x.val) (by omega)
    have hP1 := mixed_c_source_pin_flags hχ hW hc hI hph (j := 1) (by omega) (by omega)
      (hAE 1 (by omega) (by omega)) (k := χ.ω.width - x.val) (by omega)
    simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero] at hT
    rw [hr]
    have hxs : ¬ (((χ.ω.width - x.val : ℕ)) : ℤ) = s := by
      have : ((χ.ω.width - x.val : ℕ) : ℤ) = (χ.ω.width : ℤ) - x.val := by
        have : x.val ≤ χ.ω.width := hxw
        push_cast [Nat.cast_sub this]; ring
      omega
    refine ⟨?_, ?_⟩
    · rw [hT.1, hPM.2, hP1.2]
    · rw [hT.2, hPM.1, hP1.1, hXM, hYM]
      rw [ite_eq_right hxs]
      by_cases ht : (((χ.ω.width - x.val : ℕ)) : ℤ) = t
      · have hts : ¬ t = s := fun h => hxs (ht.trans h)
        rw [ite_eq_left ht]; simp [ht, hts]
      · rw [ite_eq_right ht]; simp [ht, hxs]
  have e1 : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => c.val ≤ x.val ∧
        Xw (rotate (χ.ω.compose χ.D)) (x.val : ℤ) = 1)) =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => c.val ≤ x.val ∧
        (fun y : Fin (χ.ω.width + 1) =>
          Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + y.val : ℕ) : ℤ) = 1) (Fin.rev x))) := by
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, ((hflags x h1).1.mp h2)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, ((hflags x h1).1.mpr h2)⟩
  have e2 : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => c.val ≤ x.val ∧
        Yw (rotate (χ.ω.compose χ.D)) (x.val : ℤ) = 1)) =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => c.val ≤ x.val ∧
        (fun y : Fin (χ.ω.width + 1) =>
          Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + y.val : ℕ) : ℤ) = 1) (Fin.rev x))) := by
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, ((hflags x h1).2.mp h2)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, ((hflags x h1).2.mpr h2)⟩
  rw [e1, e2] at hcap
  have r1 := card_filter_rev_lt (w := χ.ω.width) (fun x : Fin (χ.ω.width + 1) =>
    (fun y : Fin (χ.ω.width + 1) =>
      Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + y.val : ℕ) : ℤ) = 1) (Fin.rev x)) c.val
  have r2 := card_filter_rev_lt (w := χ.ω.width) (fun x : Fin (χ.ω.width + 1) =>
    (fun y : Fin (χ.ω.width + 1) =>
      Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + y.val : ℕ) : ℤ) = 1) (Fin.rev x)) c.val
  simp only [Fin.rev_rev] at r1 r2
  rw [← r1, ← r2] at hcap
  exact hcap.symm

/-- **The source windows along the grid, all-east mixed (c), with the cuts read off the caps.**
If the last square components of the forward and of the turned first cap start at \(c_f>t\) and
\(c_t>w-s\), the interior forward windows agree and the windows of either reading between two sites
differ by a matrix with no entry \((a,b)\) with \(a+\max(w-c_f,\,w-c_t)<b\). -/
theorem mixed_c_source_window_increments_of_caps {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) :
    (∀ j, 0 < j → j < span χ.D →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
            (j * χ.ω.period.toNat) χ.ω.width =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
            (1 * χ.ω.period.toNat) χ.ω.width) ∧
      (∀ j, 0 < j → j < span χ.D →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (j * χ.ω.period.toNat) χ.ω.width =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (1 * χ.ω.period.toNat) χ.ω.width) ∧
      ∀ (σ : Bool) (j t' : ℕ), j + t' ≤ span χ.D →
        ∀ a b : Fin (χ.ω.width + 1),
          a.val + max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val →
          (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ)
              ((j + t') * χ.ω.period.toNat) χ.ω.width -
            padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ)
              (j * χ.ω.period.toNat) χ.ω.width) a b = 0 := by
  have h1 := mixed_c_turned_cut_of_cap hχ hW hc hI hph hF hNF hFTop hGr hAE hcutr hct hst
  have h2 := mixed_c_forward_cut_of_cap hχ hW hc hI hph ht0 hF hNF hFTop hAE hcut hcf htf
  have hct1 := ct.isLt
  have hcf1 := cf.isLt
  have hct0 := hct.pos
  obtain ⟨hA, hB, hC⟩ := mixed_c_source_window_increments_of_cuts hχ hW hc hI hph hF hNF hFTop hAE
    (L₁ := χ.ω.width + 1 - ct.val) (L₂ := cf.val) (by omega) (by omega) h1 h2
  refine ⟨hA, hB, fun σ j t' hjt a b hab => hC σ j t' hjt a b ?_⟩
  have : max (χ.ω.width + 1 - ct.val - 1) (χ.ω.width - cf.val) =
      max (χ.ω.width - cf.val) (χ.ω.width - ct.val) := by
    rw [max_comm]; congr 1; omega
  rw [this]; exact hab

end SkewRestorationBash
