-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedFlags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedFlags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedFlags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.TwoCopyWords

/-!
# The flags of a mixed finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:mixed-flags`): for a legal marked inner `J` of case
(d), period `r`, width `v` and phases `(s, t)`,
`X_J = X_W ⊔ B₋ ⊔ (r + X_W)` and `Y_J = (Y_W ∪ {s}) ⊔ C₋ ⊔ (r + (Y_W \ {t}))`.

* `mixed_phases`: `0 ≤ t < s ≤ v` and `v ≥ 1`.
* `mixed_period`: on `[1, v - 1]` both closed words of `J` repeat at distance `r`, the column word
  except at the slots `s, t`.
* `mixed_Xw_high`, `mixed_Yw_high`: the closed words of `J` on its upper window `[r, r + v]`.  The
  two ends `r` and `r + v` are not covered by the periodicity of the coding lemma; they are read off
  the heights, which are `1` at the singleton diagonals `v`, `r - 1` and `r + v - 1`, against the
  two slot defects `Y_J(s) - Y_J(r + s) = Y_J(t) - Y_J(r + t) = 1` of the port table.
* `legal_low_card`, `legal_mid_card`: for every legal mark, on `[0, v]` the column word has exactly
  one more one than the row word, and on `(v, r)` the two words have equally many; in case (d)
  this makes the blocks `JT(X_W, (Y_W \ {t}) ∪ {s})` and `JT(B₋, C₋)` square.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

section Finer

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

/-- The phases of a mixed (d) mark: `0 ≤ t < s ≤ v`, with `v ≥ 1`. -/
theorem mixed_phases : 0 ≤ t ∧ t < s ∧ s ≤ μ.width ∧ 1 ≤ (μ.width : ℤ) := by
  rcases hph with ⟨hW, rfl, rfl⟩ | ⟨hW, hp⟩
  · exfalso
    rcases hl.1.2 with he | hn
    · rw [he.2.2] at hc; cases hc
    · exact (Finset.nonempty_iff_ne_empty.mp hn.1) hW
  · have hn : μ.IsLegalNonempty := ⟨hl, hW⟩
    have hlt := hn.phases_lt (Or.inr hc) hp
    have hw := hn.width_pos
    obtain ⟨h1, h2, h3, h4, -⟩ := hp
    unfold MarkedInner.widthZ at h2 h4 hw
    exact ⟨h3, hlt, h2, hw⟩

/-- Away from the slots, the closed words of `J` repeat at distance `r` on `[1, v - 1]`. -/
theorem mixed_period {x : ℤ} (h1 : 1 ≤ x) (h2 : x ≤ μ.width - 1) :
    Xw μ.E (μ.period + x) = Xw μ.E x ∧
      (x ≠ s → x ≠ t → Yw μ.E (μ.period + x) = Yw μ.E x) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hA, hB⟩ := hl.periodExcept_both hph cell1_connected
  have hC : μ.compose cell1 = translate (μ.origin {(0, 0)} (0, 0)) μ.E := by
    unfold cell1; exact MarkedInner.compose_singleton' μ (0, 0)
  rw [hC] at hA hB
  have hspC : span (translate (μ.origin {(0, 0)} (0, 0)) μ.E) = span μ.E := span_translate _
  rw [hspC] at hA hB
  have hL : (((span μ.E - 1 : ℕ) : ℤ)) - ((μ.period.toNat : ℕ) : ℤ) = μ.width - 1 := by
    have : 1 ≤ span μ.E := by exact_mod_cast span_pos hE
    rw [Nat.cast_sub this, Int.toNat_of_nonneg (by omega)]
    push_cast; omega
  have hmod : x % ((μ.period.toNat : ℕ) : ℤ) = x := by
    rw [Int.toNat_of_nonneg (by omega)]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hx : x ∈ Finset.Icc (1 : ℤ) (((span μ.E - 1 : ℕ) : ℤ) - ((μ.period.toNat : ℕ) : ℤ)) := by
    rw [hL, Finset.mem_Icc]; exact ⟨h1, h2⟩
  have hp : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  refine ⟨?_, fun hs ht => ?_⟩
  · have := hB x hx (by rw [hmod, hc]; simp [holesB])
    rw [hp, wordB_translate hE _ h1 (by omega), wordB_translate hE _ (by omega) (by omega)] at this
    rw [Xw_of_mem (by omega) (by omega), Xw_of_mem h1 (by omega), add_comm]
    exact this.symm
  · have := hA x hx (by rw [hmod, hc]; simp [holesA, hs, ht])
    rw [hp, wordA_translate hE _ h1 (by omega), wordA_translate hE _ (by omega) (by omega)] at this
    rw [Yw_of_mem (by omega) (by omega), Yw_of_mem h1 (by omega), add_comm]
    exact this.symm

/-- The slot values of the port table: `Y_J(s) = Y_J(t) = 1`, `Y_J(r + s) = Y_J(r + t) = 0`. -/
theorem mixed_slots :
    Yw μ.E s = 1 ∧ Yw μ.E t = 1 ∧ Yw μ.E (μ.period + s) = 0 ∧ Yw μ.E (μ.period + t) = 0 := by
  have h0 := port_zero hl hph
  have h1 := port_one hl hph
  rw [hc] at h0 h1
  simp only [portDecode, Prod.mk.injEq, zero_mul, one_mul, zero_add] at h0 h1
  omega

end Finer

/-- The height of a singleton diagonal. -/
theorem hwd_of_singleton {P : Diagram} (hP : IsConnectedSkew P) {k : ℤ} (h1 : 0 ≤ k)
    (h2 : k < (span P : ℤ)) (hs : diagLo P (minContent P + k) = diagHi P (minContent P + k)) :
    hwd P k = 1 := by
  rw [hwd_eq_height hP h1 h2]
  unfold height
  omega

/-- A sum of `{0,1}`-words over an interval: the sum of `Yw - Xw` splits as a difference of
filtered cardinalities. -/
theorem sum_word_card {P : Diagram} (hP : IsConnectedSkew P) {a b : ℤ} (ha : 0 ≤ a)
    (hb : b ≤ (span P : ℤ)) :
    ∑ i ∈ Finset.Icc a b, (Yw P i - Xw P i)
      = (((Finset.Icc a b).filter (fun i => Yw P i = 1)).card : ℤ)
        - (((Finset.Icc a b).filter (fun i => Xw P i = 1)).card : ℤ) := by
  rw [Finset.sum_sub_distrib, Finset.card_filter, Finset.card_filter]
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rcases Yw_bit hP (k := i) (by omega) (by omega) with h | h <;> simp [h]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rcases Xw_bit hP (k := i) (by omega) (by omega) with h | h <;> simp [h]

section Finer

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

omit hc hph in
/-- The heights `1` at the private diagonals `v` and `r - 1` and at the top diagonal. -/
theorem mixed_heights :
    hwd μ.E μ.width = 1 ∧ hwd μ.E (μ.period - 1) = 1 ∧
      hwd μ.E (μ.period + μ.width - 1) = 1 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨s1, s2⟩ := hl.private_singletons
  unfold MarkedInner.lo MarkedInner.hi at s1 s2
  unfold MarkedInner.widthZ at s1
  refine ⟨hwd_of_singleton hE (by omega) (by omega) s1,
    hwd_of_singleton hE (by omega) (by omega) s2, ?_⟩
  have h0 := hwd_span hE
  have h1 := hwd_succ μ.E (k := μ.period + μ.width - 1) (by omega)
  rw [show μ.period + μ.width - 1 + 1 = (span μ.E : ℤ) by omega, Xw_span (span_pos hE),
    Yw_span (span_pos hE)] at h1
  omega

/-- The upper-window identity `a(r) - a(v) = [s < v] + [0 < t]` for `a = Y_J - X_J`. -/
theorem mixed_end_steps :
    (Yw μ.E μ.period - Xw μ.E μ.period) - (Yw μ.E μ.width - Xw μ.E μ.width)
      = (if s < μ.width then 1 else 0) + (if 0 < t then 1 else 0) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨ht0, hts, hsv, hv⟩ := mixed_phases hl hc hph
  obtain ⟨hY1, hY2, hY3, hY4⟩ := mixed_slots hl hc hph
  obtain ⟨hv1, hr1, -⟩ := mixed_heights hl
  have htop := (mixed_heights hl).2.2
  set v : ℤ := (μ.width : ℤ)
  set r := μ.period
  -- `∑_{1 ≤ i ≤ v} a(i) = 0` and `∑_{r ≤ i ≤ r + v - 1} a(i) = 0`
  have e1 := hwd_sub μ.E (k₁ := 0) (k₂ := v) le_rfl (by omega)
  rw [hv1, hwd_zero, zero_add, sub_self] at e1
  have e2 := hwd_sub μ.E (k₁ := r - 1) (k₂ := r + v - 1) (by omega) (by omega)
  rw [htop, hr1, sub_self, show r - 1 + 1 = r by ring] at e2
  have hI1 : Finset.Icc (1 : ℤ) v = insert v (Finset.Icc 1 (v - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hI2 : Finset.Icc r (r + v - 1) =
      insert r ((Finset.Icc (1 : ℤ) (v - 1)).map (addLeftEmbedding r)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, addLeftEmbedding_apply]
    constructor
    · intro hx
      by_cases hxr : x = r
      · exact Or.inl hxr
      · exact Or.inr ⟨x - r, ⟨by omega, by omega⟩, by ring⟩
    · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
  rw [hI1, Finset.sum_insert (by simp)] at e1
  rw [hI2, Finset.sum_insert (by simp), Finset.sum_map] at e2
  simp only [addLeftEmbedding_apply] at e2
  -- the two inner sums differ by the slot defects
  have hdiff : ∑ x ∈ Finset.Icc (1 : ℤ) (v - 1), (Yw μ.E x - Xw μ.E x)
      - ∑ x ∈ Finset.Icc (1 : ℤ) (v - 1), (Yw μ.E (r + x) - Xw μ.E (r + x))
      = ∑ x ∈ Finset.Icc (1 : ℤ) (v - 1),
          ((if x = s then 1 else 0) + (if x = t then 1 else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_Icc] at hx
    obtain ⟨hX, hYp⟩ := mixed_period hl hc hph (x := x) hx.1 hx.2
    rw [hX]
    by_cases hxs : x = s
    · subst hxs; rw [ite_eq_left rfl, ite_eq_right (by omega), hY3, hY1]; ring
    · by_cases hxt : x = t
      · subst hxt; rw [ite_eq_right hxs, ite_eq_left rfl, hY4, hY2]; ring
      · rw [ite_eq_right hxs, ite_eq_right hxt, hYp hxs hxt]; ring
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hdiff
  simp only [Finset.mem_Icc] at hdiff
  have : (if 1 ≤ s ∧ s ≤ v - 1 then (1 : ℤ) else 0) = if s < v then 1 else 0 := by
    by_cases h : s < v
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  rw [this] at hdiff
  have : (if 1 ≤ t ∧ t ≤ v - 1 then (1 : ℤ) else 0) = if 0 < t then 1 else 0 := by
    by_cases h : 0 < t
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  rw [this] at hdiff
  linarith

/-- **`ph:mixed-flags`, rows.**  The row word of `J` on its upper window repeats the lower one:
`X_J(r + x) = X_J(x)` for `0 ≤ x ≤ v`. -/
theorem mixed_Xw_high {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ μ.width) :
    Xw μ.E (μ.period + x) = Xw μ.E x := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨ht0, hts, hsv, hv⟩ := mixed_phases hl hc hph
  have hst := mixed_end_steps hl hc hph
  have hYv : s = μ.width → Yw μ.E μ.width = 1 := fun h => by
    rw [← h]; exact (mixed_slots hl hc hph).1
  have hYr : t = 0 → Yw μ.E μ.period = 0 := fun h => by
    have := (mixed_slots hl hc hph).2.2.2; rwa [h, add_zero] at this
  have b1 := Xw_bit hE (k := μ.period) (by omega) (by omega)
  have b2 := Xw_bit hE (k := (μ.width : ℤ)) (by omega) (by omega)
  have b3 := Yw_bit hE (k := μ.period) (by omega) (by omega)
  have b4 := Yw_bit hE (k := (μ.width : ℤ)) (by omega) (by omega)
  rcases h0.lt_or_eq with h0 | rfl
  · rcases h1.lt_or_eq with h1 | rfl
    · exact (mixed_period hl hc hph (x := x) h0 (by omega)).1
    · rw [show μ.period + μ.width = (span μ.E : ℤ) by omega, Xw_span (span_pos hE)]
      split_ifs at hst with h5 h6 h6
      · omega
      · omega
      · omega
      · omega
  · rw [add_zero, Xw_zero]
    split_ifs at hst with h5 h6 h6
    · omega
    · have := hYr (by omega); omega
    · have := hYv (by omega); omega
    · have := hYv (by omega); have := hYr (by omega); omega

/-- **`ph:mixed-flags`, columns.**  On its upper window the column word of `J` repeats the lower
one off the slots, and vanishes at them: `Y_J(r + x) = [x ≠ s, t] Y_J(x)` for `0 ≤ x ≤ v`. -/
theorem mixed_Yw_high {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ μ.width) :
    Yw μ.E (μ.period + x) = if x = s ∨ x = t then 0 else Yw μ.E x := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨ht0, hts, hsv, hv⟩ := mixed_phases hl hc hph
  obtain ⟨hY1, hY2, hY3, hY4⟩ := mixed_slots hl hc hph
  have hst := mixed_end_steps hl hc hph
  have hYv : s = μ.width → Yw μ.E μ.width = 1 := fun h => by rw [← h]; exact hY1
  have hYr : t = 0 → Yw μ.E μ.period = 0 := fun h => by rwa [h, add_zero] at hY4
  have b1 := Xw_bit hE (k := μ.period) (by omega) (by omega)
  have b2 := Xw_bit hE (k := (μ.width : ℤ)) (by omega) (by omega)
  have b3 := Yw_bit hE (k := μ.period) (by omega) (by omega)
  have b4 := Yw_bit hE (k := (μ.width : ℤ)) (by omega) (by omega)
  by_cases hxs : x = s
  · subst hxs; rw [ite_eq_left (Or.inl rfl), hY3]
  by_cases hxt : x = t
  · subst hxt; rw [ite_eq_left (Or.inr rfl), hY4]
  rw [ite_eq_right (by tauto)]
  rcases h0.lt_or_eq with h0 | rfl
  · rcases h1.lt_or_eq with h1 | rfl
    · exact (mixed_period hl hc hph (x := x) h0 (by omega)).2 hxs hxt
    · rw [show μ.period + μ.width = (span μ.E : ℤ) by omega, Yw_span (span_pos hE)]
      split_ifs at hst with h5 h6 h6
      · omega
      · have := hYr (by omega); omega
      · omega
      · omega
  · rw [add_zero, Yw_zero]
    split_ifs at hst with h5 h6 h6
    · omega
    · omega
    · have := hYv (by omega); omega
    · omega

omit hc hph in
/-- On `[0, v]` the column word of `J` carries one more one than the row word. -/
theorem legal_low_card :
    (((Finset.Icc (0 : ℤ) μ.width).filter (fun i => Yw μ.E i = 1)).card : ℤ)
      = (((Finset.Icc (0 : ℤ) μ.width).filter (fun i => Xw μ.E i = 1)).card : ℤ) + 1 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hE := hl.1.1
  have hv := (mixed_heights hl).1
  unfold hwd at hv
  rw [sum_word_card hE le_rfl (by omega)] at hv
  linarith

omit hc hph in
/-- On `(v, r)` the two words of `J` carry equally many ones. -/
theorem legal_mid_card :
    (((Finset.Ioo (μ.width : ℤ) μ.period).filter (fun i => Yw μ.E i = 1)).card : ℤ)
      = (((Finset.Ioo (μ.width : ℤ) μ.period).filter (fun i => Xw μ.E i = 1)).card : ℤ) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hv1, hr1, -⟩ := mixed_heights hl
  have h := hwd_sub μ.E (k₁ := μ.width) (k₂ := μ.period - 1) (by omega) (by omega)
  rw [hv1, hr1, sub_self, sum_word_card hE (by omega) (by omega)] at h
  have e : Finset.Icc ((μ.width : ℤ) + 1) (μ.period - 1) = Finset.Ioo (μ.width : ℤ) μ.period := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioo]; omega
  rw [e] at h
  linarith

end Finer

end SkewRibbonRecognition.Comparison
