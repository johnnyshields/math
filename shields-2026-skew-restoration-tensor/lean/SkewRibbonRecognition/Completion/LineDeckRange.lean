-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckRange.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckRange.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckRange.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckLanding

/-!
# The flag sum of the grouped cofactor over the window

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, "Suppose now that all
`K_a = 0`": the cutoff sums run over `1 ≤ j ≤ M`, `0 ≤ k < M`, and the entries of the adjugate
vanish at absent flags, so the windowed sum equals the grouped cofactor `groupC`.

* `window_sum_eq_groupC`: for a profile of span `M`, `∑_{j,k in window} [j-k=q] absAdj P j k`
  is `groupC P q`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Endpoints Comparison

namespace LineTail

theorem absAdj_eq_zero_of_not_xi {n : ℕ} (P : Profile n) {j : ℤ} (k : ℤ)
    (h : ¬ ∃ i, P.xi i = j) : absAdj P j k = 0 := by
  classical
  unfold absAdj
  rw [dif_neg h]

theorem absAdj_eq_zero_of_not_zeta {n : ℕ} (P : Profile n) (j : ℤ) {k : ℤ}
    (h : ¬ ∃ l, P.zeta l = k) : absAdj P j k = 0 := by
  classical
  unfold absAdj
  split_ifs <;> first | rfl | exact absurd ‹_› h

theorem xi_window {n : ℕ} (P : Profile n) {M : ℕ} (hM : P.xi 0 = M) (i : Fin (n + 1)) :
    1 ≤ P.xi i ∧ P.xi i ≤ M := by
  have h1 := P.xi_strictAnti.antitone (Fin.zero_le i)
  have h2 := P.xi_sub_zeta i
  have h3 := P.r_pos i
  have h4 := P.zeta_nonneg i
  omega

theorem zeta_window {n : ℕ} (P : Profile n) {M : ℕ} (hM : P.xi 0 = M) (l : Fin (n + 1)) :
    0 ≤ P.zeta l ∧ P.zeta l < M := by
  have h1 := P.xi_strictAnti.antitone (Fin.zero_le l)
  have h2 := P.xi_sub_zeta l
  have h3 := P.r_pos l
  have h4 := P.zeta_nonneg l
  omega

/-- **The windowed flag sum is the grouped coherent cofactor.** -/
theorem window_sum_eq_groupC {n : ℕ} (P : Profile n) {M : ℕ} (hM : P.xi 0 = M) (q : ℤ) :
    ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
      (if (j : ℤ) - k = q then absAdj P j k else 0) = groupC P q := by
  classical
  rw [← Finset.sum_product']
  unfold groupC
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => ((P.xi p.1).toNat, (P.zeta p.2).toNat)) ?_ ?_ ?_ ?_
  · rintro ⟨i, l⟩ _ _
    have := xi_window P hM i
    have := zeta_window P hM l
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    omega
  · rintro ⟨i, l⟩ _ _ ⟨i', l'⟩ _ _ h
    have := xi_window P hM i
    have := xi_window P hM i'
    have := zeta_window P hM l
    have := zeta_window P hM l'
    simp only [Prod.mk.injEq] at h
    have e1 : P.xi i = P.xi i' := by omega
    have e2 : P.zeta l = P.zeta l' := by omega
    rw [P.xi_strictAnti.injective e1, P.zeta_strictAnti.injective e2]
  · rintro ⟨j, k⟩ hjk hne
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hjk
    have hx : ∃ i, P.xi i = j := by
      by_contra h; exact hne (by simp [absAdj_eq_zero_of_not_xi P _ h])
    have hy : ∃ l, P.zeta l = k := by
      by_contra h; exact hne (by simp [absAdj_eq_zero_of_not_zeta P _ h])
    obtain ⟨i, hi⟩ := hx
    obtain ⟨l, hl⟩ := hy
    refine ⟨(i, l), ?_, ?_, ?_⟩
    · simp
    · simp only at hne ⊢
      rw [hi, hl]
      exact hne
    · have := xi_window P hM i
      have := zeta_window P hM l
      simp only [Prod.mk.injEq]
      omega
  · rintro ⟨i, l⟩ _ _
    have h1 := xi_window P hM i
    have h2 := zeta_window P hM l
    have e1 : (((P.xi i).toNat : ℕ) : ℤ) = P.xi i := by omega
    have e2 : (((P.zeta l).toNat : ℕ) : ℤ) = P.zeta l := by omega
    simp only [e1, e2]

end LineTail

end SkewRibbonRecognition
