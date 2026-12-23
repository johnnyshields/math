/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/TrialSetting4.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.TrialWitness4
import SkewRestorationClock.Grid.SettingOfComponent

/-!
# A `Setting` on the second witness

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and «Calibration on the pitch grid»: the occurrences of a large prime in the mate.

On the second witness (`rowInnerFour`, `p = 3`, `w = 1`, outer `(3,3,2)/(1)`, `Probes/TrialWitness4`) the
proper flags are `P_c = {3, 9}`, `P_r = {7, 13}`; the positive components of span `4 = p + w` are `[3, 7]`
and `[9, 13]` and the prime `f` of the first is the Schur function of a row of four cells.
`w4_hsrc` is the source condition `hsrc` (every occurrence of `f` starts at `3` or `9`),
`w4_setting` is `Grid.setting_of_component` with the source equal to the mate: a `Windows.Setting` with
`O₂.r = 2`, `O₂.a 1 = 3`, `O₂.a 2 = 9`, from the maximality of the occurrence list.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid MvPolynomial

theorem w4_profCols : profCols (cellProfile witnessB4).2 = {3, 9} := by
  have hs := w4_span
  ext y
  by_cases hy : y < 16
  · by_cases hy0 : y = 0
    · subst hy0
      constructor
      · intro h; have := Windows.cols_pos _ h; omega
      · intro h; simp at h
    · rw [mem_profCols_iff_word _ (by omega),
        (word_cells_of_translate w4_cells (k := y) (by rw [hs]; omega)).2]
      have key : ∀ y < 16, 1 ≤ y → (wordY witnessB4 y = 1 ↔ y ∈ ({3, 9} : Finset ℕ)) := by
        decide +kernel
      exact key y hy (by omega)
  · constructor
    · intro h; have := Windows.cols_lt_span _ h; omega
    · intro h; simp at h; omega

theorem w4_profRows : profRows (cellProfile witnessB4).2 = {7, 13} := by
  have hs := w4_span
  ext y
  by_cases hy : y < 16
  · by_cases hy0 : y = 0
    · subst hy0
      constructor
      · intro h; exact absurd h (profRows_zero_notMem _)
      · intro h; simp at h
    · rw [mem_profRows_iff_word _ (by omega) (by omega),
        (word_cells_of_translate w4_cells (k := y) (by rw [hs]; omega)).1]
      have key : ∀ y < 16, 1 ≤ y → (wordX witnessB4 y = 1 ↔ y ∈ ({7, 13} : Finset ℕ)) := by
        decide +kernel
      exact key y hy (by omega)
  · constructor
    · intro h; have := Windows.rows_lt_span _ h; omega
    · intro h; simp at h; omega

theorem w4_h0 : IsPosComp (profRows (cellProfile witnessB4).2, profCols (cellProfile witnessB4).2) 3 7 := by
  have := w4_occFlags.comp 0 (by norm_num)
  simpa [witnessA, witnessE4] using this

theorem w4_h1 :
    IsPosComp (profRows (cellProfile witnessB4).2, profCols (cellProfile witnessB4).2) 9 13 := by
  have := w4_occFlags.comp 1 (by norm_num)
  simpa [witnessA, witnessE4] using this

/-- **`hsrc` on the second witness**: every occurrence of the prime of span `4` starts at `3` or `9`, so
`e j - a j - w` is divisible by `p = 3`. -/
theorem w4_hsrc (O : ProfileOcc (cellProfile witnessB4).2 (compProfile w4_h0).schur (7 - 3)) :
    ∀ j, j ≤ O.r → ((3 : ℕ) : ℤ) ∣ ((O.e j : ℤ) - O.a j - (1 : ℕ)) := by
  intro j hj
  have hspan : Prof.span (cellProfile witnessB4).2 = 16 := w4_span
  have hr := O.r_pos
  have hel : O.e O.r = 16 := by rw [O.flags.e_last, hspan]
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · have e0 := O.e_eq 0 hr
    have a0 := O.flags.a_zero
    have s1 := w4_starts w4_cells O (j := 1) le_rfl hr
    rw [e0, a0]
    rcases s1 with h | h <;> rw [h] <;> decide
  · have s1 := w4_starts w4_cells O (j := j) hj1 hj
    rcases hj.lt_or_eq with hlt | rfl
    · have e1 := O.e_eq j hlt
      have s2 := w4_starts w4_cells O (j := j + 1) (by omega) (by omega)
      have lt := O.flags.a_lt (i := j) (j := j + 1) (by omega) (by omega)
      rw [e1]
      rcases s1 with h | h <;> rcases s2 with h' | h' <;> rw [h, h'] at lt ⊢ <;> first | omega | decide
    · rw [hel]
      rcases s1 with h | h <;> rw [h] <;> decide

/-- **A `Setting` on the second witness** (source = mate = the profile of `rowInnerFour ∘ A`), with
exactly the two occurrences `[3, 7]`, `[9, 13]`. -/
theorem w4_setting :
    ∃ S : Windows.Setting 3 1 (7 - 3) (compProfile w4_h0).schur (cellProfile witnessB4).2
        (cellProfile witnessB4).2,
      S.O₂.r = 2 ∧ S.O₂.a 1 = 3 ∧ S.O₂.a 2 = 9 := by
  obtain ⟨S, ⟨i0, hi0, hai0⟩, hmax⟩ := setting_of_component (p := 3) (w := 1) (by norm_num) rfl rfl
    w4_h0 (by norm_num) (by decide) (fun O j hj => w4_hsrc O j hj)
  have hmin : bd toep (window (profRows (cellProfile witnessB4).2) 9 (9 + (7 - 3) + 1))
      (window (profCols (cellProfile witnessB4).2) 9 (9 + (7 - 3) + 1)) =
      (compProfile w4_h0).schur := by
    rw [compProfile_schur w4_h0, w4_profRows, w4_profCols]
    have h1 : window ({7, 13} : Finset ℕ) 3 (7 + 1) = {7} := by decide
    have h2 : window ({3, 9} : Finset ℕ) 3 (7 + 1) = {3} := by decide
    have h3 : window ({7, 13} : Finset ℕ) 9 (9 + (7 - 3) + 1) = ({7} : Finset ℕ).image (fun x => x + 6) := by
      decide
    have h4 : window ({3, 9} : Finset ℕ) 9 (9 + (7 - 3) + 1) = ({3} : Finset ℕ).image (fun x => x + 6) := by
      decide
    rw [h1, h2, h3, h4, bd_toep_shift _ _ (by decide)]
  obtain ⟨i1, hi1, hai1⟩ := hmax 9 (by simpa using w4_h1) hmin
  have hst : ∀ i, i < S.O₂.r → S.O₂.a (i + 1) = 3 ∨ S.O₂.a (i + 1) = 9 := fun i hi =>
    w4_starts w4_cells S.O₂ (j := i + 1) (by omega) (by omega)
  have hr3 : ¬ 3 ≤ S.O₂.r := by
    intro h3
    have l1 := S.O₂.flags.a_lt (i := 1) (j := 2) (by omega) (by omega)
    have l2 := S.O₂.flags.a_lt (i := 2) (j := 3) (by omega) (by omega)
    have s1 := hst 0 (by omega)
    have s2 := hst 1 (by omega)
    have s3 := hst 2 (by omega)
    simp only [zero_add, Nat.reduceAdd] at s1 s2 s3
    omega
  have hr2 : 2 ≤ S.O₂.r := by
    by_contra h
    have : i0 = i1 := by omega
    subst this
    omega
  have hr : S.O₂.r = 2 := by omega
  have s1 := hst 0 (by omega)
  have s2 := hst 1 (by omega)
  have l1 := S.O₂.flags.a_lt (i := 1) (j := 2) (by omega) (by omega)
  simp only [zero_add, Nat.reduceAdd] at s1 s2
  exact ⟨S, hr, by omega, by omega⟩


set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 1600000 in
theorem w4_classify_heights :
    ∀ a < 16, ∀ b < 16, 1 ≤ a → a < b → 3 ≤ b - a → heightB witnessB4 (a - 1) = 1 →
      (∀ j < 16, a ≤ j → j < b → 2 ≤ heightB witnessB4 j) → heightB witnessB4 b = 1 →
      (a = 3 ∧ b = 7) ∨ (a = 9 ∧ b = 13) := by
  decide +kernel

/-- **The positive components of span at least `p = 3` of the second witness** are `[3, 7]`, `[9, 13]`. -/
theorem w4_classify {A B : ℕ}
    (hc : IsPosComp (profRows (cellProfile witnessB4).2, profCols (cellProfile witnessB4).2) A B)
    (hspan : 3 ≤ B - A) : (A = 3 ∧ B = 7) ∨ (A = 9 ∧ B = 13) := by
  have hs := w4_span
  have hA : 1 ≤ A := cols_pos _ (posComp_a hc).1
  have hB : B < Prof.span (cellProfile witnessB4).2 := rows_lt_span _ (posComp_b hc).1
  obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp _ w4_cells hA hB hc
  exact w4_classify_heights A (by omega) B (by omega) hA hc.1 hspan h0
    (fun j hj hAj hjB => hpos j hAj hjB) hend

/-- **`hocc` on the second witness**: every positive component of span at least `3` of the mate is an
occurrence. -/
theorem w4_hocc (S : Windows.Setting 3 1 (7 - 3) (compProfile w4_h0).schur (cellProfile witnessB4).2
    (cellProfile witnessB4).2) (hr : S.O₂.r = 2) (h1 : S.O₂.a 1 = 3) (h2 : S.O₂.a 2 = 9) :
    LargeAreOccurrences S := by
  intro A B hc hspan
  have he0 := S.O₂.e_eq 0 (by omega)
  have he1 := S.O₂.e_eq 1 (by omega)
  simp only [zero_add, Nat.reduceAdd] at he0 he1
  rcases w4_classify hc hspan with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, by omega, h1.symm, by omega⟩
  · exact ⟨1, by omega, h2.symm, by omega⟩

/-- **`hsymm` on the second witness**: the reflection of every positive component of span at least `3`
lies in a large interval (`a ∈ {1, 3}`, `l = 1`, `M = 5`). -/
theorem w4_hsymm :
    LargePosCompsRefl (cellProfile witnessB4).2 (trialLarge 2 witnessCoarseA (fun _ => cellD)) 3 1 := by
  intro A B hc hspan
  have hs := w4_span
  rcases w4_classify hc hspan with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨3, span cellD, ⟨1, by omega, by simp [witnessCoarseA], rfl⟩, ?_, ?_⟩ <;>
      simp [cellD_span, hs]
  · refine ⟨1, span cellD, ⟨0, by omega, by simp [witnessCoarseA], rfl⟩, ?_, ?_⟩ <;>
      simp [cellD_span, hs]

/-- **The occurrence cells of the second witness are the composites of the children**: the hypothesis
`hchart` of `lemPrivateReturn_final_of_trial`. -/
theorem w4_chart (S : Windows.Setting 3 1 (7 - 3) (compProfile w4_h0).schur (cellProfile witnessB4).2
    (cellProfile witnessB4).2) (hr : S.O₂.r = 2) (h1 : S.O₂.a 1 = 3) (h2 : S.O₂.a 2 = 9) :
    ∀ i, i < 2 → ∃ v, S.cellOf (i + 1) = translate v (rowInnerFour.compose cellD) := by
  intro i hi
  have hir : i < S.O₂.r := by omega
  have hC := w4_legal.isConnectedSkew_compose cellD_connected
  have hcell : S.cellOf (i + 1) = (compProfile (S.O₂.flags.comp i hir)).cells := by
    simp only [Windows.Setting.cellOf, dif_pos hir]
  have hK' : IsConnectedSkew (S.cellOf (i + 1)) := by
    rw [hcell]; exact Profile.isConnectedSkew_cells _
  have hsK : span (rowInnerFour.compose cellD) = 3 + 1 := by
    rw [Strip.span_compose_nat w4_legal w4_period cellD_connected, cellD_span, w4_width]
  have hsK' : span (S.cellOf (i + 1)) = 3 + 1 := by
    have := S.span_cellOf (i + 1) (by omega)
    rw [if_neg (by omega)] at this
    rw [this]
  have hai : S.O₂.a (i + 1) = witnessCoarseA i * 3 := by
    interval_cases i
    · simpa [witnessCoarseA] using h1
    · simpa [witnessCoarseA] using h2
  have hw : ∀ k, 1 ≤ k → k < 3 + 1 →
      wordX (rowInnerFour.compose cellD) k = wordX (S.cellOf (i + 1)) k ∧
        wordY (rowInnerFour.compose cellD) k = wordY (S.cellOf (i + 1)) k := by
    intro k hk1 hk
    obtain ⟨c1, c2⟩ := S.words_cellOf_eq hir hk1 (by omega : k ≤ 7 - 3)
    obtain ⟨m1, m2⟩ := w4_hmate i hi k (by rw [cellD_span, w4_width]; omega)
    rw [hai] at c1 c2
    exact ⟨(m1.symm.trans c1.symm), (m2.symm.trans c2.symm)⟩
  obtain ⟨v, hv⟩ := eq_translate_of_window_words hC hK' (p := 3) (w := 1) (by norm_num) hsK hsK'
    (fun k hk1 hk => hw k hk1 (by omega)) (fun k hk1 hk => hw k (by omega) hk)
  exact ⟨v, hv⟩

/-- **The hypotheses of `lemPrivateReturn_final_of_trial` produced on the second witness**: the `Setting`
with its two occurrences, the charts, the grid positions, the spans, `hm`, `hocc`, `hsymm` and the layout. -/
theorem w4_produced :
    ∃ S : Windows.Setting 3 1 (7 - 3) (compProfile w4_h0).schur (cellProfile witnessB4).2
        (cellProfile witnessB4).2,
      S.O₂.r = 2 ∧ (∀ i, i < 2 → ∃ v, S.cellOf (i + 1) = translate v (rowInnerFour.compose cellD)) ∧
      (∀ i, i < 2 → S.O₂.a (i + 1) = witnessCoarseA i * 3) ∧
      (∀ i, i < 2 → span cellD * 3 + 1 = 7 - 3) ∧
      Prof.span (cellProfile witnessB4).2 = 5 * 3 + 1 ∧ LargeAreOccurrences S ∧
      LargePosCompsRefl (cellProfile witnessB4).2 (trialLarge 2 witnessCoarseA (fun _ => cellD)) 3 1 ∧
      TrialLayout 2 5 witnessCoarseA (fun _ => cellD) := by
  obtain ⟨S, hr, h1, h2⟩ := w4_setting
  refine ⟨S, hr, w4_chart S hr h1 h2, fun i hi => ?_, fun i hi => by rw [cellD_span], ?_,
    w4_hocc S hr h1 h2, w4_hsymm, witnessLayout⟩
  · interval_cases i
    · simpa [witnessCoarseA] using h1
    · simpa [witnessCoarseA] using h2
  · rw [w4_span]

end SkewRestorationClock.Probes
