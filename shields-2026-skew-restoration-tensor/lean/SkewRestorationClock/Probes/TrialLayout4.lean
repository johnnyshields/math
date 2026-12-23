/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/TrialLayout4.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.TrialCoarse4
import SkewRestorationClock.Probes.ReadingSelf

/-!
# `lem:private-return` at the second witness from the coframe input alone

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

On the second witness the trial is the mate, so each reading is its own trial and `readingLayout_self`
gives `Lp`, `Lm` from `StripHyp` and the cuts.  The cuts of the proper board of the witness are the
positions `d` with closed-word height `1` at `d - 1`, `d ∈ {1, 2, 3, 8, 9, 14, 15, 16}`: the ends of the
two large intervals (`3, 8, 9, 14`) and the starts of the free windows (`2, 8, 14`); the cuts of the
turned board are the reflections `17 - d`, which lie in the same set.  The run starts are the private words
of a composite (`privateWindowWords_compose`).  `w4_final4` has `W4Coframe` as its only hypothesis besides
the `Setting`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

theorem ext_cut_of_isCut {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (H : LambdaField⟦X⟧) {d : ℕ} (h : IsCut L d) :
    ∀ k j, k < d → d ≤ j → Operators.ext (projOp m L H) k j = 0 :=
  fun k j hk hj => Grid.ext_eq_zero_of_cutAt (cutAt_projOp_of_isCut L H h) hk hj

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w4_cut_heights : ∀ d < 17, (d = 2 ∨ d = 3 ∨ d = 8 ∨ d = 9 ∨ d = 14 ∨ d = 15) →
    heightB witnessB4 (d - 1) = 1 := by
  decide +kernel

theorem w4_isCut (d : ℕ) (hd : d = 2 ∨ d = 3 ∨ d = 8 ∨ d = 9 ∨ d = 14 ∨ d = 15) :
    IsCut (Prof.properPaddedInverse (cellProfile witnessB4).2) d := by
  have hs := w4_span
  refine isCut_properPadded_generic _ (by omega) (by omega) ?_
  rw [Domino.heightB_cellProfile w4_connected (by rw [w4_facts.1]; omega)]
  exact w4_cut_heights d (by omega) hd

theorem w4_isCut_antiT (d : ℕ) (hd : 17 - d = 2 ∨ 17 - d = 3 ∨ 17 - d = 8 ∨ 17 - d = 9 ∨
    17 - d = 14 ∨ 17 - d = 15) (hle : d ≤ 17) :
    IsCut (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) d := by
  have hs := w4_span
  refine isCut_antiT_of _ (by omega) ?_
  have e : Prof.span (cellProfile witnessB4).2 + 1 - d = 17 - d := by omega
  rw [e]
  exact w4_isCut _ hd

theorem w4_large_cases {a l : ℕ} (h : trialLarge 2 witnessCoarseA (fun _ => cellD) a l) :
    (a = 1 ∧ l = 1) ∨ (a = 3 ∧ l = 1) := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  interval_cases i <;> simp [witnessCoarseA, cellD_span]

theorem w4_free_cases {j : ℕ} (hj : j + 1 ≤ 5)
    (hf : ∀ a l, trialLarge 2 witnessCoarseA (fun _ => cellD) a l → ¬ (a ≤ j ∧ j < a + l)) :
    j = 0 ∨ j = 2 ∨ j = 4 := by
  by_contra hne
  have : j = 1 ∨ j = 3 := by omega
  rcases this with rfl | rfl
  · exact hf 1 1 ⟨0, by omega, by simp [witnessCoarseA], by simp [cellD_span]⟩ (by omega)
  · exact hf 3 1 ⟨1, by omega, by simp [witnessCoarseA], by simp [cellD_span]⟩ (by omega)

/-- **`Lp`**: the layout of the forward reading of the second witness. -/
theorem w4_Lp (h : W4Coframe) :
    ReadingLayout (projOp (Prof.span (cellProfile witnessB4).2)
      (Prof.properPaddedInverse (cellProfile witnessB4).2) jtSeries)
      (compN (Prof.properPaddedInverse (cellProfile witnessB4).2)) 3 1 5
      (trialLarge 2 witnessCoarseA (fun _ => cellD)) := by
  refine readingLayout_self _ (by norm_num) (by norm_num) (by norm_num) (by rw [w4_span])
    (w4_stripHyp h).1 ?_ ?_ ?_
  · intro j hj hf
    intro k l hk hl
    rcases w4_free_cases hj hf with rfl | rfl | rfl
    · exact ext_cut_of_isCut _ _ (w4_isCut 2 (by omega)) k l (by omega) (by omega)
    · exact ext_cut_of_isCut _ _ (w4_isCut 8 (by omega)) k l (by omega) (by omega)
    · exact ext_cut_of_isCut _ _ (w4_isCut 14 (by omega)) k l (by omega) (by omega)
  · intro a l hl
    rcases w4_large_cases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ext_cut_of_isCut _ _ (w4_isCut 3 (by omega)), ext_cut_of_isCut _ _ (w4_isCut 8 (by omega))⟩
    · exact ⟨ext_cut_of_isCut _ _ (w4_isCut 9 (by omega)), ext_cut_of_isCut _ _ (w4_isCut 14 (by omega))⟩
  · intro a l hl
    rcases w4_large_cases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num


theorem w4_hrefl : ∀ a' l', trialLarge 2 witnessCoarseA (fun _ => cellD) a' l' ↔
    (a' + l' ≤ 5 ∧ trialLarge 2 witnessCoarseA (fun _ => cellD) (5 - a' - l') l') := by
  intro a l
  constructor
  · intro h
    rcases w4_large_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by norm_num, 1, by omega, by simp [witnessCoarseA], by simp [cellD_span]⟩
    · exact ⟨by norm_num, 0, by omega, by simp [witnessCoarseA], by simp [cellD_span]⟩
  · rintro ⟨hle, h⟩
    rcases w4_large_cases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact ⟨1, by omega, by simp [witnessCoarseA]; omega, by simp [cellD_span]⟩
    · exact ⟨0, by omega, by simp [witnessCoarseA]; omega, by simp [cellD_span]⟩

/-- **`Lm`**: the layout of the turned reading of the second witness (the layout is its own reflection). -/
theorem w4_Lm (h : W4Coframe) :
    ReadingLayout (projOp (Prof.span (cellProfile witnessB4).2)
      (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2)) jtSeries)
      (compN (antiT (Prof.properPaddedInverse (cellProfile witnessB4).2))) 3 1 5
      (trialLarge 2 witnessCoarseA (fun _ => cellD)) := by
  refine readingLayout_self _ (by norm_num) (by norm_num) (by norm_num) (by rw [w4_span])
    (w4_stripHyp h).2 ?_ ?_ ?_
  · intro j hj hf
    intro k l hk hl
    rcases w4_free_cases hj hf with rfl | rfl | rfl
    · exact ext_cut_of_isCut _ _ (w4_isCut_antiT 2 (by omega) (by omega)) k l (by omega) (by omega)
    · exact ext_cut_of_isCut _ _ (w4_isCut_antiT 8 (by omega) (by omega)) k l (by omega) (by omega)
    · exact ext_cut_of_isCut _ _ (w4_isCut_antiT 14 (by omega) (by omega)) k l (by omega) (by omega)
  · intro a l hl
    rcases w4_large_cases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ext_cut_of_isCut _ _ (w4_isCut_antiT 3 (by omega) (by omega)),
        ext_cut_of_isCut _ _ (w4_isCut_antiT 8 (by omega) (by omega))⟩
    · exact ⟨ext_cut_of_isCut _ _ (w4_isCut_antiT 9 (by omega) (by omega)),
        ext_cut_of_isCut _ _ (w4_isCut_antiT 14 (by omega) (by omega))⟩
  · intro a l hl
    rcases w4_large_cases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- **`hstart` at the second witness**: every private window of a composite carries the words of the
inner. -/
theorem w4_hstart : ∀ i < 5, ¬ (∃ a' l', trialLarge 2 witnessCoarseA (fun _ => cellD) a' l' ∧
        a' ≤ i ∧ i < a' + l') →
      (i = 0 ∨ ¬ ¬ (∃ a' l', trialLarge 2 witnessCoarseA (fun _ => cellD) a' l' ∧ a' ≤ i - 1 ∧
        i - 1 < a' + l')) →
        PrivateWindowWords (cellProfile witnessB4).2.cells rowInnerFour.E 3 1 i := by
  intro i hi _ _ r hr1 hr2
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases w4_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts w4_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hspA : span witnessOuter = 5 := witness_facts.1
  have key := privateWindowWords_compose w4_legal w4_period (by norm_num) hph witness_connected
    (j := i) (by omega) r (by rw [w4_width]; exact hr1) hr2
  rw [← Domino.wordX_cellProfile w4_connected, ← Domino.wordY_cellProfile w4_connected]
  exact key

/-- **`lem:private-return` at the second witness from the coframe input alone.** -/
theorem w4_final4 (h : W4Coframe)
    (S : Windows.Setting 3 1 (7 - 3) (compProfile w4_h0).schur (cellProfile witnessB4).2
      (cellProfile witnessB4).2)
    (hr : S.O₂.r = 2) (h1 : S.O₂.a 1 = 3) (h2 : S.O₂.a 2 = 9) :
    ∃ LT : Matrix (Fin (Prof.span (cellProfile witnessB4).2 + 1))
        (Fin (Prof.span (cellProfile witnessB4).2 + 1)) LambdaField,
      PrivateReturnFinal (cellProfile witnessB4).2 rowInnerFour.E LT
        (trialRatio (cellProfile witnessB4).2 w4Trial)
        (trialRatio' (cellProfile witnessB4).2 w4Trial) 3 1 5
        (trialLarge 2 witnessCoarseA (fun _ => cellD)) :=
  w4_final3 h S hr h1 h2 (trialLarge 2 witnessCoarseA (fun _ => cellD))
    (largeExtremes_projOp_antiT _ (by norm_num) w4_hsymm)
    w4_hrefl (w4_Lp h) (w4_Lm h) w4_hstart

/-- **The conclusion of `lemPrivateReturn_final_of_trial` at the second witness, with the coframe input
as the only hypothesis.** -/
theorem w4_final5 (h : W4Coframe) :
    ∃ LT : Matrix (Fin (Prof.span (cellProfile witnessB4).2 + 1))
        (Fin (Prof.span (cellProfile witnessB4).2 + 1)) LambdaField,
      PrivateReturnFinal (cellProfile witnessB4).2 rowInnerFour.E LT
        (trialRatio (cellProfile witnessB4).2 w4Trial)
        (trialRatio' (cellProfile witnessB4).2 w4Trial) 3 1 5
        (trialLarge 2 witnessCoarseA (fun _ => cellD)) := by
  obtain ⟨S, hr, h1, h2⟩ := w4_setting
  exact w4_final4 h S hr h1 h2

end SkewRestorationClock.Probes
