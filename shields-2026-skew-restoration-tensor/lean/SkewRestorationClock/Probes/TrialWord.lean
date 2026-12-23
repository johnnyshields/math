/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/TrialWord.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Words.Basic

/-!
# The coarse word of the trial: the children on disjoint intervals, neutral sites, two extreme flags

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»: "Construct a trial
`T_K` on the mate's actual layout.  Use its actual coarse children on their disjoint closed intervals, fill
the other internal sites with arbitrary neutral choices and add the two extreme flags.  The coarse word is
connected because the full weak intervals are balanced and nonnegative, and the initial flag raises the
height by one until the last site."

A layout is `r` coarse children `D i` (connected outers) on the closed intervals `[a i, a i + span (D i)]`
of the coarse axis `[0, M]`, with `1 ≤ a i`, `a i + span (D i) < M`, and `a i + span (D i) < a j` for
`i < j`.  The coarse word of the trial is

* `trialY k = [k = 0] + ∑_i [k ∈ I_i] Y_{D i}(k - a i)`,
* `trialX k = [k = M] + ∑_i [k ∈ I_i] X_{D i}(k - a i)`:

the closed word of each child on its interval, nothing at the neutral sites (neither flag), and the two
extreme flags `(Y, X) = (1, 0)` at `0` and `(0, 1)` at `M`.  `trialHeight` is its height:
`1 - [M ≤ k]` plus the heights of the children seen so far, and `trialClosedWord` is that
`ClosedWord M trialX trialY`; `trialOuter` is its connected diagram (`SkewGluing.fromBits`), whose
words are `trialX`, `trialY` (`trialOuter_words`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words

/-- A layout of coarse children `D i`, `i < r`, on the coarse axis `[0, M]`. -/
structure TrialLayout (r M : ℕ) (a : ℕ → ℕ) (D : ℕ → Diagram) : Prop where
  pos : 0 < M
  conn : ∀ i, i < r → IsConnectedSkew (D i)
  start : ∀ i, i < r → 1 ≤ a i
  fin : ∀ i, i < r → a i + span (D i) < M
  disj : ∀ i j, i < j → j < r → a i + span (D i) < a j

section Words

variable (r M : ℕ) (a : ℕ → ℕ) (D : ℕ → Diagram)

/-- The column word of the trial. -/
noncomputable def trialY (k : ℕ) : ℤ :=
  (if k = 0 then 1 else 0) +
    ∑ i ∈ Finset.range r, if a i ≤ k ∧ k ≤ a i + span (D i) then wordY (D i) (k - a i) else 0

/-- The row word of the trial. -/
noncomputable def trialX (k : ℕ) : ℤ :=
  (if k = M then 1 else 0) +
    ∑ i ∈ Finset.range r, if a i ≤ k ∧ k ≤ a i + span (D i) then wordX (D i) (k - a i) else 0

/-- The contribution `Y - X` of the child `i` at the site `k`. -/
noncomputable def trialTerm (i k : ℕ) : ℤ :=
  if a i ≤ k ∧ k ≤ a i + span (D i) then wordY (D i) (k - a i) - wordX (D i) (k - a i) else 0

variable {r M a D}

theorem sum_single (hlay : TrialLayout r M a D) {i k : ℕ} (hi : i < r) (h1 : a i ≤ k)
    (h2 : k ≤ a i + span (D i)) (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range r, (if a j ≤ k ∧ k ≤ a j + span (D j) then f j else 0) = f i := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi)]
  · rw [if_pos ⟨h1, h2⟩]
  · intro j hj hji
    have hj' := Finset.mem_range.1 hj
    rw [if_neg]
    rcases lt_or_gt_of_ne hji with h | h
    · have := hlay.disj j i h hi
      omega
    · have := hlay.disj i j h hj'
      omega

theorem trialY_of_mem (hlay : TrialLayout r M a D) {i k : ℕ} (hi : i < r) (h1 : a i ≤ k)
    (h2 : k ≤ a i + span (D i)) : trialY r a D k = wordY (D i) (k - a i) := by
  unfold trialY
  rw [sum_single hlay hi h1 h2 (fun j => wordY (D j) (k - a j))]
  have := hlay.start i hi
  rw [if_neg (by omega), zero_add]

theorem trialX_of_mem (hlay : TrialLayout r M a D) {i k : ℕ} (hi : i < r) (h1 : a i ≤ k)
    (h2 : k ≤ a i + span (D i)) : trialX r M a D k = wordX (D i) (k - a i) := by
  unfold trialX
  rw [sum_single hlay hi h1 h2 (fun j => wordX (D j) (k - a j))]
  have := hlay.fin i hi
  rw [if_neg (by omega), zero_add]

theorem trialY_of_free {k : ℕ} (hk : k ≠ 0)
    (hfree : ∀ i, i < r → ¬ (a i ≤ k ∧ k ≤ a i + span (D i))) : trialY r a D k = 0 := by
  unfold trialY
  rw [if_neg hk, Finset.sum_eq_zero (fun j hj => if_neg (hfree j (Finset.mem_range.1 hj)))]
  simp

theorem trialX_of_free {k : ℕ} (hk : k ≠ M)
    (hfree : ∀ i, i < r → ¬ (a i ≤ k ∧ k ≤ a i + span (D i))) : trialX r M a D k = 0 := by
  unfold trialX
  rw [if_neg hk, Finset.sum_eq_zero (fun j hj => if_neg (hfree j (Finset.mem_range.1 hj)))]
  simp

theorem trial_diff (k : ℕ) :
    trialY r a D k - trialX r M a D k =
      ((if k = 0 then 1 else 0) - (if k = M then 1 else 0)) +
        ∑ i ∈ Finset.range r, trialTerm a D i k := by
  have h : ∑ i ∈ Finset.range r, trialTerm a D i k =
      ∑ i ∈ Finset.range r,
        ((if a i ≤ k ∧ k ≤ a i + span (D i) then wordY (D i) (k - a i) else 0) -
          (if a i ≤ k ∧ k ≤ a i + span (D i) then wordX (D i) (k - a i) else 0)) :=
    Finset.sum_congr rfl (fun i _ => by unfold trialTerm; split_ifs <;> simp)
  rw [h, Finset.sum_sub_distrib]
  unfold trialY trialX
  ring

/-- The partial sums of the contribution of one child: its own height, once it has started. -/
theorem trialTerm_partial {i : ℕ} (hi1 : 1 ≤ a i) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), trialTerm a D i j =
      if a i ≤ k then
        wordHeight (wordX (D i)) (wordY (D i)) (min (k - a i) (span (D i))) else 0 := by
  induction k with
  | zero =>
    rw [Finset.sum_range_one]
    unfold trialTerm
    rw [if_neg (by omega), if_neg (by omega)]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold trialTerm
    by_cases c1 : a i ≤ k
    · by_cases c2 : k + 1 ≤ a i + span (D i)
      · rw [if_pos c1, if_pos ⟨by omega, c2⟩, if_pos (by omega),
          Nat.min_eq_left (by omega), Nat.min_eq_left (by omega),
          show k + 1 - a i = (k - a i) + 1 by omega, wordHeight_succ]
      · rw [if_pos c1, if_neg (by omega), if_pos (by omega),
          Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), add_zero]
    · by_cases c3 : a i = k + 1
      · rw [if_neg c1, if_pos ⟨by omega, by omega⟩, if_pos (by omega),
          show k + 1 - a i = 0 by omega, zero_add]
        simp [wordHeight_zero, wordY_zero, wordX_zero]
      · rw [if_neg c1, if_neg (by omega), if_neg (by omega), add_zero]

theorem wordHeight_nonneg {B : Diagram} (hB : IsConnectedSkew B) {j : ℕ} (hj : j ≤ span B) :
    0 ≤ wordHeight (wordX B) (wordY B) j := by
  rcases hj.lt_or_eq with h | rfl
  · exact ((closedWord_wordX_wordY hB).height_pos j h).le
  · exact ((closedWord_wordX_wordY hB).height_span).ge

/-- **The height of the coarse word of the trial.**  One from the initial flag, minus one from the
final flag, plus the heights of the children seen so far. -/
theorem trial_height (hlay : TrialLayout r M a D) (k : ℕ) :
    wordHeight (trialX r M a D) (trialY r a D) k =
      1 - (if M ≤ k then 1 else 0) +
        ∑ i ∈ Finset.range r, if a i ≤ k then
          wordHeight (wordX (D i)) (wordY (D i)) (min (k - a i) (span (D i))) else 0 := by
  have e : wordHeight (trialX r M a D) (trialY r a D) k =
      ∑ j ∈ Finset.range (k + 1), (trialY r a D j - trialX r M a D j) := rfl
  rw [e, Finset.sum_congr rfl (fun j _ => trial_diff (r := r) (M := M) (a := a) (D := D) j),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
  have h0 : ∑ j ∈ Finset.range (k + 1), (if j = 0 then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single_of_mem 0 (by simp) (fun j _ hj => if_neg hj)]
    simp
  have hM : ∑ j ∈ Finset.range (k + 1), (if j = M then (1 : ℤ) else 0) =
      if M ≤ k then 1 else 0 := by
    by_cases h : M ≤ k
    · rw [Finset.sum_eq_single_of_mem M (Finset.mem_range.2 (by omega))
        (fun j _ hj => if_neg hj), if_pos rfl, if_pos h]
    · rw [if_neg h]
      exact Finset.sum_eq_zero (fun j hj => if_neg (by have := Finset.mem_range.1 hj; omega))
  rw [h0, hM]
  congr 1
  refine Finset.sum_congr rfl (fun i hi => ?_)
  exact trialTerm_partial (hlay.start i (Finset.mem_range.1 hi)) k

/-- **The coarse word of the trial is closed**: the initial flag raises the height by one until the
last site, the full weak intervals of the children are balanced and nonnegative. -/
theorem trialClosedWord (hlay : TrialLayout r M a D) :
    ClosedWord M (trialX r M a D) (trialY r a D) where
  pos := hlay.pos
  cap_zero := by
    have hf : ∀ i, i < r → ¬ (a i ≤ 0 ∧ 0 ≤ a i + span (D i)) := fun i hi => by
      have := hlay.start i hi; omega
    have := hlay.pos
    refine ⟨?_, ?_⟩
    · unfold trialY
      rw [if_pos rfl, Finset.sum_eq_zero (fun j hj => if_neg (hf j (Finset.mem_range.1 hj)))]
      simp
    · exact trialX_of_free (by omega) hf
  cap_span := by
    have hf : ∀ i, i < r → ¬ (a i ≤ M ∧ M ≤ a i + span (D i)) := fun i hi => by
      have := hlay.fin i hi; omega
    have := hlay.pos
    refine ⟨trialY_of_free (by omega) hf, ?_⟩
    unfold trialX
    rw [if_pos rfl, Finset.sum_eq_zero (fun j hj => if_neg (hf j (Finset.mem_range.1 hj)))]
    simp
  binary := by
    intro k hk1 hkM
    by_cases hin : ∃ i, i < r ∧ a i ≤ k ∧ k ≤ a i + span (D i)
    · obtain ⟨i, hi, h1, h2⟩ := hin
      rw [trialX_of_mem hlay hi h1 h2, trialY_of_mem hlay hi h1 h2]
      exact ((closedWord_wordX_wordY (hlay.conn i hi)).binary_le (by omega))
    · have hf : ∀ i, i < r → ¬ (a i ≤ k ∧ k ≤ a i + span (D i)) := fun i hi h =>
        hin ⟨i, hi, h⟩
      rw [trialX_of_free (by omega) hf, trialY_of_free (by omega) hf]
      simp
  height_pos := by
    intro k hk
    rw [trial_height hlay k, if_neg (by omega)]
    have : 0 ≤ ∑ i ∈ Finset.range r, if a i ≤ k then
        wordHeight (wordX (D i)) (wordY (D i)) (min (k - a i) (span (D i))) else 0 :=
      Finset.sum_nonneg (fun i hi => by
        split_ifs
        · exact wordHeight_nonneg (hlay.conn i (Finset.mem_range.1 hi)) (min_le_right _ _)
        · exact le_rfl)
    linarith
  height_span := by
    rw [trial_height hlay M, if_pos le_rfl]
    have : ∑ i ∈ Finset.range r, (if a i ≤ M then
        wordHeight (wordX (D i)) (wordY (D i)) (min (M - a i) (span (D i))) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hi' := Finset.mem_range.1 hi
      have := hlay.fin i hi'
      rw [if_pos (by omega), Nat.min_eq_right (by omega)]
      exact (closedWord_wordX_wordY (hlay.conn i hi')).height_span
    rw [this]; norm_num

/-- The connected diagram of the coarse word of the trial. -/
noncomputable def trialOuter (r M : ℕ) (a : ℕ → ℕ) (D : ℕ → Diagram) : Diagram :=
  fromBits M (trialY r a D) (trialX r M a D)

theorem trialOuter_connected (hlay : TrialLayout r M a D) :
    IsConnectedSkew (trialOuter r M a D) :=
  isConnectedSkew_fromBits (trialClosedWord hlay).isBitData

theorem trialOuter_span (hlay : TrialLayout r M a D) : span (trialOuter r M a D) = M :=
  span_fromBits (trialClosedWord hlay).isBitData

/-- **The words of the trial outer are the coarse word.** -/
theorem trialOuter_words (hlay : TrialLayout r M a D) {k : ℕ} (hk : k ≤ M) :
    wordX (trialOuter r M a D) k = trialX r M a D k ∧
      wordY (trialOuter r M a D) k = trialY r a D k := by
  have h := trialClosedWord hlay
  have hb := h.isBitData
  have hconn := trialOuter_connected hlay
  have hspan := trialOuter_span hlay
  unfold trialOuter at hconn hspan ⊢
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [wordX_zero, wordY_zero, h.cap_zero.1, h.cap_zero.2]; simp
  rcases hk.lt_or_eq with hlt | rfl
  · have hlt' : k < span (fromBits M (trialY r a D) (trialX r M a D)) := by rw [hspan]; exact hlt
    rw [wordX_internal hk0 hlt', wordY_internal hk0 hlt', minContent_fromBits hb]
    have e1 := bitA_fromBits hb hk0 hlt
    have e2 := bitB_fromBits hb hk0 hlt
    rw [minContent_fromBits hb] at e1 e2
    exact ⟨by simpa using e2, by simpa using e1⟩
  · have e1 := wordX_span hconn
    have e2 := wordY_span hconn
    rw [hspan] at e1 e2
    exact ⟨by rw [e1, h.cap_span.2], by rw [e2, h.cap_span.1]⟩

end Words

end SkewRestorationClock.Probes
