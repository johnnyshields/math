/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.GapBoardColsSubset
import SkewRestorationBash.Exit.AllEastRankSum
import SkewRestorationBash.Exit.AllEastCapRows

/-!
# The output side of the all-east cap: one column replaced by zero

The columns of the board at the first pin are those of the cap, or those of the cap with exactly
one positive column replaced by column zero, in each reading.

The paper (`rs:interior-cap-separation`): "If \(Z_\sigma\) has no actual column at zero, the two
complete boards coincide.  Otherwise its actual columns are obtained by replacing exactly one true
positive column in \(I_\sigma\) by zero, with all rows unchanged."

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **Boards with equal column counts, one inside the other plus zero.** -/
theorem board_cols_replace {w : ℕ} (B C : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hsub : B.cols ⊆ insert 0 C.cols)
    (hcard : B.cols.card = C.cols.card) :
    (0 ∉ B.cols ∧ B.cols = C.cols) ∨
      (0 ∈ B.cols ∧ ∃ t ∈ C.cols, B.cols = insert 0 (C.cols.erase t)) := by
  classical
  by_cases hz : (0 : Fin (w + 1)) ∈ B.cols
  · right
    refine ⟨hz, ?_⟩
    have hB' : B.cols.erase 0 ⊆ C.cols := by
      intro x hx
      obtain ⟨hne, hxB⟩ := Finset.mem_erase.mp hx
      rcases Finset.mem_insert.mp (hsub hxB) with h | h
      · exact absurd h hne
      · exact h
    have hcB : (B.cols.erase 0).card + 1 = B.cols.card := Finset.card_erase_add_one hz
    have hdiff : (C.cols \ B.cols.erase 0).card = 1 := by
      rw [Finset.card_sdiff_of_subset hB']
      omega
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hdiff
    have htm : t ∈ C.cols \ B.cols.erase 0 := by rw [ht]; exact Finset.mem_singleton_self t
    obtain ⟨htC, htB⟩ := Finset.mem_sdiff.mp htm
    refine ⟨t, htC, ?_⟩
    have hEq : B.cols.erase 0 = C.cols.erase t := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        refine Finset.mem_erase.mpr ⟨fun h => htB (h ▸ hx), hB' hx⟩
      · rw [Finset.card_erase_of_mem htC]
        omega
    rw [← hEq]
    exact (Finset.insert_erase hz).symm
  · left
    refine ⟨hz, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp (hsub hx) with h | h
      · exact absurd (h ▸ hx) hz
      · exact h
    · omega

/-- **The words at the first pin against the cap words, for one read.**  If the row words agree
and the first-row-removed defect vanishes, the column words at the first pin are those of the cap,
or those of the cap with one positive column replaced by zero. -/
theorem pin_cols_words {D : Diagram} (hD : IsConnectedSkew D) {N M p w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hw : w < p)
    (hM : 1 < M) (cD : OrdinaryRibbonGridCuts D M p w)
    (hE : dropFirstRow (oneTailBand (⟨D, hT⟩ : NoTailRead N) p w 1 -
      oneTailBand (⟨D, hT⟩ : NoTailRead N) p w 0) = 0)
    (hrows : ∀ x : ℕ, x ≤ w →
      (Xw D ((1 * p + x : ℕ) : ℤ) = 1 ↔ 1 ≤ x ∧ Xw D (x : ℤ) = 1)) :
    (Yw D ((1 * p : ℕ) : ℤ) = 0 ∧ ∀ x : ℕ, x ≤ w → 1 ≤ x →
        (Yw D ((1 * p + x : ℕ) : ℤ) = 1 ↔ Yw D (x : ℤ) = 1)) ∨
      (Yw D ((1 * p : ℕ) : ℤ) = 1 ∧ ∃ t : ℕ, 1 ≤ t ∧ t ≤ w ∧ Yw D (t : ℤ) = 1 ∧
        ∀ x : ℕ, x ≤ w → 1 ≤ x →
          (Yw D ((1 * p + x : ℕ) : ℤ) = 1 ↔ Yw D (x : ℤ) = 1 ∧ x ≠ t)) := by
  classical
  obtain ⟨hg₁, B, C, hB, hC, hb1, hb0⟩ := read_boards hD hT hN hw cD (j := 1) one_pos hM
  have hrowEq : B.rows = C.rows := by
    ext x
    rw [(hB x).1, (hC x).1]
    exact hrows x.val (by have := x.isLt; omega)
  have hcard : B.cols.card = C.cols.card := by
    rw [← B.card_rows_eq_card_cols, ← C.card_rows_eq_card_cols, hrowEq]
  have hsub : B.cols ⊆ insert 0 C.cols := by
    intro a ha
    have hw' : a.val ≤ w := by have := a.isLt; omega
    have := cap_cols_in_first_pin hD hT hN hw hM cD hE a.val hw' ((hB a).2.mp ha)
    rcases this with h | h
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h))
    · exact Finset.mem_insert_of_mem ((hC a).2.mpr h)
  have hp : 0 < p := by omega
  have hpos : (0 : Fin (w + 1)) ∈ B.cols ↔ Yw D ((1 * p : ℕ) : ℤ) = 1 := by
    have := (hB 0).2
    simpa using this
  have hbit : Yw D ((1 * p : ℕ) : ℤ) = 0 ∨ Yw D ((1 * p : ℕ) : ℤ) = 1 :=
    Yw_bit hD (by positivity) (by
      have : 1 * p ≤ N + 1 := by
        have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
        omega
      have h2 : (cellProfile D).2.xi 0 = (span D : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hD).symm
      rw [h2] at hT
      have : span D = N + 1 := by exact_mod_cast hT
      exact_mod_cast (by omega : 1 * p ≤ span D))
  rcases board_cols_replace B C hsub hcard with ⟨hz, hEq⟩ | ⟨hz, t, ht, hEq⟩
  · left
    refine ⟨?_, fun x hx hx1 => ?_⟩
    · rcases hbit with h | h
      · exact h
      · exact absurd (hpos.mpr h) hz
    · have h1 := (hB ⟨x, by omega⟩).2
      have h2 := (hC ⟨x, by omega⟩).2
      rw [hEq] at h1
      exact h1.symm.trans (h2.trans ⟨fun h => h.2, fun h => ⟨hx1, h⟩⟩)
  · right
    refine ⟨hpos.mp hz, t.val, ?_, ?_, ?_, fun x hx hx1 => ?_⟩
    · exact ((hC t).2.mp ht).1
    · have := t.isLt; omega
    · exact ((hC t).2.mp ht).2
    · have h1 := (hB ⟨x, by omega⟩).2
      rw [hEq] at h1
      rw [← h1, Finset.mem_insert, Finset.mem_erase]
      have h2 := (hC ⟨x, by omega⟩).2
      constructor
      · rintro (h | ⟨hne, hm⟩)
        · have : x = 0 := congrArg Fin.val h
          omega
        · exact ⟨h2.mp hm |>.2, fun h => hne (Fin.ext h)⟩
      · rintro ⟨hy, hne⟩
        exact Or.inr ⟨fun h => hne (congrArg Fin.val h), h2.mpr ⟨hx1, hy⟩⟩

/-- **The first-pin column words of the all-east mate, in both readings.** -/
theorem all_east_pin_cols_both {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hAE : OneTailAllEast χ) (hM3 : 2 ≤ span χ.D)
    (hE : dropFirstRow (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
        χ.ω.width 1 - oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
        χ.ω.width 0) = 0) (σ : Bool) :
    let R := oneTailOriginalRead H hH hNH σ
    let p := χ.ω.period.toNat
    let w := χ.ω.width
    (Yw R.diagram ((1 * p : ℕ) : ℤ) = 0 ∧ ∀ x : ℕ, x ≤ w → 1 ≤ x →
        (Yw R.diagram ((1 * p + x : ℕ) : ℤ) = 1 ↔ Yw R.diagram (x : ℤ) = 1)) ∨
      (Yw R.diagram ((1 * p : ℕ) : ℤ) = 1 ∧ ∃ t : ℕ, 1 ≤ t ∧ t ≤ w ∧ Yw R.diagram (t : ℤ) = 1 ∧
        ∀ x : ℕ, x ≤ w → 1 ≤ x →
          (Yw R.diagram ((1 * p + x : ℕ) : ℤ) = 1 ↔ Yw R.diagram (x : ℤ) = 1 ∧ x ≠ t)) := by
  intro R p w
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have hturn := all_east_turned_defect_neg hχ hW hHH hI hph hshort hF hNF hH hs hNH hAE hM3
  have hrows := all_east_row_lists_equal hχ hW hHH hI hph hshort hF hNF hH hs hNH hAE hM3 hE σ
  cases σ
  · exact pin_cols_words hH (oneTailOriginalRead H hH hNH false).top hN hwp (by omega) cH hE hrows
  · have hE' : dropFirstRow (oneTailBand (oneTailOriginalRead H hH hNH true) p w 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) p w 0) = 0 := by
      rw [hturn, hE, neg_zero]
    exact pin_cols_words (isConnectedSkew_rotate hH) (oneTailOriginalRead H hH hNH true).top hN
      hwp (by omega) cHr hE' hrows

end SkewRestorationBash
