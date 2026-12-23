-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinarySplitH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinarySplitH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinarySplitH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CoherentLeftSplit
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH
import SkewRibbonRecognition.Cofaces.OrdinaryLowCountH

/-!
# The proper rows and columns of an ordinary finer have equally many entries above `v`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-flags`, `ph:ordinary-zero`:
the heights `h(v) = h(N - 1) = 1` give `#(X_J ∩ (v, N)) = #(Y_J ∩ (v, N))`, so the proper rows and
proper columns of the profile of an ordinary finer are split at the same index, and the left
coframe coordinate at a row `x` with `v < x < r` lies in `ℚ(h_0, …, h_{r-1})` and in no
`ℚ(h_0, …, h_{L-1})` with `L ≤ N - x`.

* `exists_count_splitH`: a strictly decreasing list is split by a threshold at an index.
* `ordinary_splitH`: the common split of the proper rows and columns at `v`.
* `ordinary_cf_headH`: the field membership of the left coframe coordinate at a private row.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewCoframeRigidity.FixedCap

theorem exists_count_splitH {n : ℕ} (f : Fin n → ℤ) (hf : StrictAnti f) (a : ℤ) :
    ∃ q : ℕ, (∀ i : Fin n, i.val < q ↔ a < f i) ∧
      q = (Finset.univ.filter fun i : Fin n => a < f i).card := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun i => a < f i with hS
  refine ⟨S.card, fun i => ?_, rfl⟩
  constructor
  · intro hi
    by_contra hni
    have hsub : S ⊆ Finset.Iio i := by
      intro j hj
      rw [Finset.mem_Iio]
      by_contra hji
      have : f i ≥ f j := hf.antitone (not_lt.mp hji)
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hni (by omega)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro hi
    have hsub : Finset.Iic i ⊆ S := by
      intro j hj
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      have : f j ≥ f i := hf.antitone (Finset.mem_Iic.mp hj)
      omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hca : μ.case = .a) {s t : ℤ}
  (hph : μ.HasPhases s t)
include hl hca hph

/-- **The proper rows and columns of an ordinary finer are split at `v` at the same index.** -/
theorem ordinary_splitH :
    ∃ q : ℕ, (∀ i : Fin (cellProfile μ.E).1,
        i.val < q ↔ (μ.width : ℤ) < properRows (cellProfile μ.E).2 i) ∧
      ∀ i : Fin (cellProfile μ.E).1,
        i.val < q ↔ (μ.width : ℤ) < properCols (cellProfile μ.E).2 i := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -, -, -, -, -, -, -, -, hhv, hr, hhpos⟩ :=
    ordWordsH hl hca hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  set P := (cellProfile μ.E).2 with hP
  set v : ℤ := (μ.width : ℤ) with hvdef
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
  rw [hN1, show v + 1 - 1 = v by ring, hhv] at hk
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

/-- **The left coframe at a private row lies in `ℚ(h_0, …, h_{r-1})` and in no `ℚ(h_0, …, h_{L-1})`
with `L ≤ N - x`.**  The row is `x = ξ_j`, the coordinate is at the proper column `N - x`. -/
theorem ordinary_cf_headH (j : Fin (cellProfile μ.E).1)
    (hx1 : (μ.width : ℤ) < properRows (cellProfile μ.E).2 j)
    (hx2 : properRows (cellProfile μ.E).2 j < μ.period) :
    cofaceCcoh (cellProfile μ.E).2 j.rev ∈ letterField μ.period.toNat ∧
      ∀ L : ℕ, (L : ℤ) ≤ (span μ.E : ℤ) - properRows (cellProfile μ.E).2 j →
        cofaceCcoh (cellProfile μ.E).2 j.rev ∉ letterField L := by
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hN : (span μ.E : ℤ) = (cellProfile μ.E).2.xi 0 := span_eq_xi_zero hJ
  obtain ⟨q, hq, hqc⟩ := ordinary_splitH hl hca hph
  refine ⟨?_, fun L hL => ?_⟩
  · refine cofaceCcoh_mem_of_count (cellProfile μ.E).2 (μ.width : ℤ) q hq hqc j hx1 ?_
    have : μ.period.toNat = μ.period := Int.toNat_of_nonneg (by omega)
    omega
  · refine cofaceCcoh_not_mem_letterField _ _ ?_
    rw [properCols_rotate, Fin.rev_rev, ← hN]
    exact hL

end Actual

end SkewRibbonRecognition
