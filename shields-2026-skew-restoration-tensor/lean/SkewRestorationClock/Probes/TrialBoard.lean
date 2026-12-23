/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/TrialBoard.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.Trial
import SkewRestorationClock.Grid.PrivateBitsChain
import SkewRestorationClock.Strip.Band
import SkewRestorationClock.Strip.Bounds

/-!
# The board of the trial: cuts at the large intervals and the window selections

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»: "The coarse word is
connected because the full weak intervals are balanced and nonnegative, and the initial flag raises the
height by one until the last site.  The trial through `K` therefore has precisely the same whole large
blocks as `H`."

`T = ω.compose (trialOuter r M a D)` (`Probes.Trial`) has the closed height `1` at every coarse site outside
the strict interior of a child (`heightB_trialOuter_free`).  By the sampled heights of a composite
(`Strip.heightB_compose_private`, `Strip.heightB_compose_head`) the proper padded inverse of its board has a
cut at the opening `a i p` and at the closing `(a i + l) p + w + 1` of every large interval
(`trial_cuts`).  `trialBoard_of_mate` packages, on the index set `Fin (m + 1)` of a mate `PH` with
`m = M p + w`, the board `(LT, CT, IT)` of the trial: a padded inverse of `mulMat m jtSeries`, with the cuts
(`hcutT` of the final theorem), `constantCoeff (unitU m LT jtSeries) ≠ 0`, and the equality of the window
selections of the mate's proper board and of the trial on every large interval (`hsel`), from the mate's
words on the large interval.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Grid PowerSeries

variable {ω : MarkedInner} {s t p : ℕ} {r M : ℕ} {a : ℕ → ℕ} {D : ℕ → Diagram}

/-- **The height of the coarse word of the trial is one outside the strict interior of a child.** -/
theorem heightB_trialOuter_free (hlay : TrialLayout r M a D) {k : ℕ} (hk : k < M)
    (hfree : ∀ i, i < r → ¬ (a i ≤ k ∧ k < a i + span (D i))) :
    heightB (trialOuter r M a D) k = 1 := by
  have e : heightB (trialOuter r M a D) k = wordHeight (trialX r M a D) (trialY r a D) k := by
    unfold heightB wordHeight
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.1 hj
    obtain ⟨u, v⟩ := trialOuter_words hlay (k := j) (by omega)
    rw [u, v]
  rw [e, trial_height hlay k, if_neg (by omega)]
  have : ∑ i ∈ Finset.range r, (if a i ≤ k then
      wordHeight (wordX (D i)) (wordY (D i)) (min (k - a i) (span (D i))) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    have := hfree i hi'
    by_cases h : a i ≤ k
    · rw [if_pos h, Nat.min_eq_right (by omega)]
      exact (closedWord_wordX_wordY (hlay.conn i hi')).height_span
    · rw [if_neg h]
  rw [this]; norm_num

/-- **The proper padded inverse of the trial has a cut at the opening and at the closing of every large
interval.** -/
theorem trial_cuts (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hlay : TrialLayout r M a D)
    {i : ℕ} (hi : i < r) :
    IsCut (Prof.properPaddedInverse (cellProfile (ω.compose (trialOuter r M a D))).2) (a i * p) ∧
      IsCut (Prof.properPaddedInverse (cellProfile (ω.compose (trialOuter r M a D))).2)
        (a i * p + (span (D i) * p + ω.width + 1)) := by
  have hp0 : 0 < p := by omega
  have hw := width_lt_of_legal hω hp
  have hA := trialOuter_connected hlay
  have hC := hω.isConnectedSkew_compose hA
  have hspT := trial_span hω hp hlay
  have hsp : Prof.span (cellProfile (ω.compose (trialOuter r M a D))).2 = M * p + ω.width := by
    rw [span_cellProfile hC, hspT]
  have hst := hlay.start i hi
  have hfin := hlay.fin i hi
  have hdisj := hlay.disj
  have hMp : (a i + span (D i) + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
  have e1 : (a i + span (D i) + 1) * p = a i * p + span (D i) * p + p := by ring
  have hap : 1 ≤ a i * p := Nat.mul_pos hst hp0
  have hapM : a i * p ≤ (a i + span (D i) + 1) * p :=
    Nat.mul_le_mul_right p (by omega)
  constructor
  · refine isCut_properPadded_generic _ hap (by omega) ?_
    rw [heightB_cellProfile hC (by omega)]
    have h1 : a i * p - 1 = ((a i - 1) + 1) * p - 1 := by
      rw [show (a i - 1) + 1 = a i by omega]
    rw [h1, heightB_compose_private hω hp hf hA (j := a i - 1) (by rw [trialOuter_span hlay]; omega)]
    refine heightB_trialOuter_free hlay (by omega) (fun i' hi' h => ?_)
    rcases lt_trichotomy i' i with hlt | rfl | hgt
    · have := hdisj i' i hlt hi; omega
    · omega
    · have := hdisj i i' hgt hi'; omega
  · refine isCut_properPadded_generic _ (by omega) (by omega) ?_
    rw [heightB_cellProfile hC (by omega)]
    have h1 : a i * p + (span (D i) * p + ω.width + 1) - 1 = (a i + span (D i)) * p + ω.width := by
      have : (a i + span (D i)) * p = a i * p + span (D i) * p := by ring
      omega
    rw [h1, heightB_compose_head hω hp hf hA (j := a i + span (D i)) (by rw [trialOuter_span hlay]; omega)]
    refine heightB_trialOuter_free hlay (by omega) (fun i' hi' h => ?_)
    rcases lt_trichotomy i' i with hlt | rfl | hgt
    · have := hdisj i' i hlt hi; omega
    · omega
    · have := hdisj i i' hgt hi'; omega

/-- **The board of the trial on the index set of the mate.**  For `PH` of span `m = M p + w` whose large
blocks are the composites of the children (`hmate`, at `0 ≤ j ≤ l p + w`): a padded inverse
`(LT, CT, IT)` of `mulMat m jtSeries` with column `0` unselected and `constantCoeff (unitU m LT jtSeries) ≠ 0`,
the cuts at every large interval, and the equality of the window selections of the proper board of `PH`
and of `(CT, IT)` on every large interval. -/
theorem trialBoard_of_mate {n : ℕ} (PH : Profile n) (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) (hph : ω.HasPhases s t) (hlay : TrialLayout r M a D)
    (hm : Prof.span PH = M * p + ω.width)
    (hmate : ∀ i, i < r → ∀ j, j ≤ span (D i) * p + ω.width →
      wordX PH.cells (a i * p + j) = wordX (ω.compose (D i)) j ∧
        wordY PH.cells (a i * p + j) = wordY (ω.compose (D i)) j) :
    ∃ (LT : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField)
      (CT IT : Finset (Fin (Prof.span PH + 1))),
      IsPaddedInverse (mulMat (Prof.span PH) jtSeries) LT CT IT ∧ (0 : Fin (Prof.span PH + 1)) ∉ CT ∧
      constantCoeff (unitU (Prof.span PH) LT jtSeries) ≠ 0 ∧
      (∀ i, i < r → IsCut LT (a i * p) ∧ IsCut LT (a i * p + (span (D i) * p + ω.width + 1))) ∧
      (∀ i, i < r → ∀ hw : a i * p + (span (D i) * p + ω.width + 1) ≤ Prof.span PH + 1,
        winSel (a i * p) (span (D i) * p + ω.width) hw
            (Finset.univ.image (Prof.properCol PH)) =
          winSel (a i * p) (span (D i) * p + ω.width) hw CT ∧
        winSel (a i * p) (span (D i) * p + ω.width) hw
            (Finset.univ.image (Prof.properRow PH)) =
          winSel (a i * p) (span (D i) * p + ω.width) hw IT) := by
  have hp0 : 0 < p := by omega
  have hA := trialOuter_connected hlay
  have hC := hω.isConnectedSkew_compose hA
  have hspT := trial_span hω hp hlay
  set TP := (cellProfile (ω.compose (trialOuter r M a D))).2 with hTP
  have hsp : Prof.span TP = Prof.span PH := by
    rw [hTP, span_cellProfile hC, hspT, hm]
  have hmemY : ∀ u : Fin (Prof.span TP + 1),
      u ∈ Finset.univ.image (Prof.properCol TP) ↔
        wordY (ω.compose (trialOuter r M a D)) u = 1 ∧ (u : ℕ) ≠ 0 := by
    intro u
    rw [mem_properCol_iff, ← wordY_cellProfile hC]
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
  have hmemX : ∀ u : Fin (Prof.span TP + 1),
      u ∈ Finset.univ.image (Prof.properRow TP) ↔
        wordX (ω.compose (trialOuter r M a D)) u = 1 ∧ (u : ℕ) ≠ Prof.span TP := by
    intro u
    rw [mem_properRow_iff, ← wordX_cellProfile hC]
    simp only [ne_eq, Fin.ext_iff, Fin.val_last]
  -- transport the board of the trial to the index set of the mate
  have key : ∀ (m : ℕ) (hmm : Prof.span TP = m),
      ∃ (LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (CT IT : Finset (Fin (m + 1))),
        IsPaddedInverse (mulMat m jtSeries) LT CT IT ∧ (0 : Fin (m + 1)) ∉ CT ∧
        constantCoeff (unitU m LT jtSeries) ≠ 0 ∧
        (∀ i, i < r → IsCut LT (a i * p) ∧ IsCut LT (a i * p + (span (D i) * p + ω.width + 1))) ∧
        (∀ u : Fin (m + 1), u ∈ CT ↔
          wordY (ω.compose (trialOuter r M a D)) u = 1 ∧ (u : ℕ) ≠ 0) ∧
        (∀ u : Fin (m + 1), u ∈ IT ↔
          wordX (ω.compose (trialOuter r M a D)) u = 1 ∧ (u : ℕ) ≠ m) := by
    intro m hmm
    subst hmm
    have hH := Prof.isPaddedInverse_properPaddedInverse (P := TP)
    have h0H := Prof.properPadded_zero_notMem (P := TP)
    refine ⟨Prof.properPaddedInverse TP, Finset.univ.image (Prof.properCol TP),
      Finset.univ.image (Prof.properRow TP), hH, h0H, ?_, fun i hi => trial_cuts hω hp hf hlay hi,
      hmemY, hmemX⟩
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]
    exact one_ne_zero
  obtain ⟨LT, CT, IT, hT, h0, hU, hcut, hCT, hIT⟩ := key (Prof.span PH) hsp
  refine ⟨LT, CT, IT, hT, h0, hU, hcut, fun i hi hw => ?_⟩
  have hst := hlay.start i hi
  have hfin := hlay.fin i hi
  have hMp : (a i + span (D i) + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
  have e1 : (a i + span (D i) + 1) * p = a i * p + span (D i) * p + p := by ring
  have hap : 1 ≤ a i * p := Nat.mul_pos hst hp0
  have hw' := width_lt_of_legal hω hp
  constructor
  · ext j
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [word_iff_mem_properCol PH hw j (by omega), hCT]
    have hj := j.2
    obtain ⟨m1, m2⟩ := hmate i hi j (by omega)
    obtain ⟨t1, t2⟩ := trial_words_large hω hp hf hph hlay hi (j := j) (by omega)
    simp only [winEmb]
    rw [m2, t2]
    constructor
    · intro h; exact ⟨h, by omega⟩
    · intro h; exact h.1
  · ext j
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    have hj := j.2
    rw [word_iff_mem_properRow PH hw j (by omega), hIT]
    obtain ⟨m1, m2⟩ := hmate i hi j (by omega)
    obtain ⟨t1, t2⟩ := trial_words_large hω hp hf hph hlay hi (j := j) (by omega)
    simp only [winEmb]
    rw [m1, t1]
    constructor
    · intro h; exact ⟨h, by omega⟩
    · intro h; exact h.1

/-- **The trial is a composite, so the strip lemmas apply to it**: `StripRows` and the full
`StripPeriodic` for both readings of `T = ω.compose (trialOuter r M a D)`, from the strip identity of its
outer (`lem:strip`) in each read. -/
theorem trial_compositeStrip_full {s' t' N : ℕ} {R : Diagram} {l l' : LambdaField⟦X⟧}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hph' : ω.rotate.HasPhases s' t') (hlay : TrialLayout r M a D)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose (trialOuter r M a D))) =
        coeff n (diagU (ω.compose R) * gridExpand p l))
    (hstrip' : ∀ n, n < M * p →
      coeff n (diagU (ω.rotate.compose (rotate (trialOuter r M a D)))) =
        coeff n (diagU (ω.rotate.compose (rotate R)) * gridExpand p l')) :
    (StripRows (projOp (Prof.span (cellProfile (ω.compose (trialOuter r M a D))).2)
        (bdL (ω.compose (trialOuter r M a D))) jtSeries) p M ∧
      StripPeriodic (projOp (Prof.span (cellProfile (ω.compose (trialOuter r M a D))).2)
        (bdL (ω.compose (trialOuter r M a D))) jtSeries) p M) ∧
    (StripRows (projOp (Prof.span (cellProfile (ω.compose (trialOuter r M a D))).2)
        (antiT (bdL (ω.compose (trialOuter r M a D)))) jtSeries) p M ∧
      StripPeriodic (projOp (Prof.span (cellProfile (ω.compose (trialOuter r M a D))).2)
        (antiT (bdL (ω.compose (trialOuter r M a D)))) jtSeries) p M) :=
  compositeStrip_full hω hp hf hph hph' (trialOuter_connected hlay) hR (trialOuter_span hlay) hspR
    hMN hRrow hl0 hl0' hstrip hstrip'

end SkewRestorationClock.Probes
