-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinarySplitAtH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinarySplitAtH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinarySplitAtH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinarySplitH
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH

/-!
# The proper rows and columns of an ordinary finer are split at the same index at any height-one threshold

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-flags`, `ph:ordinary-zero`: the
general form of `ordinary_splitH`.  If `h(a) = h(N - 1) = 1`, the proper rows and the proper columns
above `a` are equally many.  Used at `a = v` and at `a = r - 1`.

* `ordinary_split_atH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewCoframeRigidity.FixedCap

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hca : μ.case = .a) {s t : ℤ}
  (hph : μ.HasPhases s t)
include hl hca hph

/-- **The proper rows and columns are split at the same index at a height-one threshold.** -/
theorem ordinary_split_atH (a : ℤ) (ha0 : 0 ≤ a) (haN : a + 1 ≤ (span μ.E : ℤ))
    (hha : hwd μ.E a = 1) :
    ∃ q : ℕ, (∀ i : Fin (cellProfile μ.E).1,
        i.val < q ↔ a < properRows (cellProfile μ.E).2 i) ∧
      ∀ i : Fin (cellProfile μ.E).1,
        i.val < q ↔ a < properCols (cellProfile μ.E).2 i := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -, -, -, -, -, -, -, -, hhv, hr, hhpos⟩ :=
    ordWordsH hl hca hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  set P := (cellProfile μ.E).2 with hP
  set v : ℤ := a with hvdef
  set N : ℤ := (span μ.E : ℤ)
  have hN : N = P.xi 0 := span_eq_xi_zero hJ
  obtain ⟨q, hq, hqc⟩ := exists_count_splitH (properRows P) (properRows_strictAnti P) v
  obtain ⟨q', hq', hqc'⟩ := exists_count_splitH (properCols P) (properCols_strictAnti P) v
  have hX : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ N ∧ Xw μ.E x = 1 := mem_betaX_iff_Xw hJ
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < N ∧ Yw μ.E y = 1 := mem_betaY_iff_Yw hJ
  -- the two counts as cardinalities of the flag sets above `v`
  have eA : (Finset.univ.filter fun i : Fin (cellProfile μ.E).1 => v < properRows P i).card =
      ((betaX μ.E).filter fun x => v < x ∧ x < N).card := by
    rw [← Finset.card_image_of_injective _ (properRows_strictAnti P).injective]
    congr 1; ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, betaX]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i.succ, rfl⟩, hi, ?_⟩
      rw [hN]; exact P.xi_strictAnti (Fin.succ_pos i)
    · rintro ⟨⟨i, rfl⟩, h1, h2⟩
      have hi0 : i ≠ 0 := by
        rintro rfl; rw [hN] at h2; exact lt_irrefl _ h2
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi0
      exact ⟨j, h1, rfl⟩
  have eB : (Finset.univ.filter fun i : Fin (cellProfile μ.E).1 => v < properCols P i).card =
      ((betaY μ.E).filter fun y => v < y ∧ y < N).card := by
    rw [← Finset.card_image_of_injective _ (properCols_strictAnti P).injective]
    congr 1; ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, betaY]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i.castSucc, rfl⟩, hi, ?_⟩
      have : P.zeta i.castSucc < P.xi 0 := lt_of_le_of_lt (P.zeta_le_xi_succ i)
        (P.xi_strictAnti (Fin.succ_pos i))
      rw [← hN] at this; exact this
    · rintro ⟨⟨i, rfl⟩, h1, h2⟩
      have hi0 : i ≠ Fin.last _ := by
        rintro rfl; rw [Profile.zeta_last] at h1; omega
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi0
      exact ⟨j, h1, rfl⟩
  -- the heights give equal counts
  have hk := tail_count hJ (r := N) (θ := v + 1) (by omega) (by omega) le_rfl
  have hN1 : hwd μ.E (N - 1) = 1 := by
    have := (mixed_heights hl).2.2; rwa [show μ.period + μ.width - 1 = N - 1 by omega] at this
  rw [hN1, show v + 1 - 1 = v by ring, hha] at hk
  have e1 : ((betaX μ.E).filter (· < N)).filter (fun x => v + 1 ≤ x) =
      (betaX μ.E).filter fun x => v < x ∧ x < N := by
    ext x; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, by omega⟩
  have e2 : ((betaY μ.E).filter (· < N)).filter (fun x => v + 1 ≤ x) =
      (betaY μ.E).filter fun y => v < y ∧ y < N := by
    ext x; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, by omega⟩
  rw [e1, e2] at hk
  have hqq : q = q' := by
    rw [hqc, hqc', eA, eB]; omega
  subst hqq
  exact ⟨q, hq, hq'⟩

end Actual

end SkewRibbonRecognition
