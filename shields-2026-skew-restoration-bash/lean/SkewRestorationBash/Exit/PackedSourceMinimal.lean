/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.PackedInstance
import SkewRestorationBash.Exit.PackedStep
import SkewRestorationBash.TerminalNativeDictionary

/-!
# The packed multiple-noncell chart is source-minimal

The parent `packedH` has span `19`.  Every proper legal chart of it has a period `p` with
`2 p ≤ 19`, and its score is `(19 mod p, p + 19 mod p)`, which is below the score `(1, 4)` of
`packedChart` only for `p = 2`.  A period-2 chart has width `1`, so every position of the parent is
in a native window and the closed words there are those of a one-cell mark outside the port
residues (`terminal_native_word_nonport`); the words of `packedH` at positions `1`, `2` and `3`
contradict that in each of the four attachment cases.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

theorem packedH_Xw_one : Xw packedH 1 = 0 := by rw [packedH_eq]; decide +kernel
theorem packedH_Xw_two : Xw packedH 2 = 1 := by rw [packedH_eq]; decide +kernel
theorem packedH_Yw_three : Yw packedH 3 = 1 := by rw [packedH_eq]; decide +kernel

/-- **The packed parent has no proper legal chart of period 2.**  A period-2 chart of a span-19
parent has width 1, so every grid position is in a native window, and the closed words there are
those of the one-cell mark outside the port residues; the words of `packedH` at positions `1`, `2`
and `3` rule out each attachment case. -/
theorem packedH_no_period_two {χ : Chart} (h : χ.IsProperLegal) (hc : χ.IsChartOf packedH)
    (hp : χ.period.toNat = 2) : False := by
  have hD : IsConnectedSkew χ.D := h.1
  have hωL : χ.ω.IsLegal := h.2.2.2
  have hpZ : χ.ω.period = 2 := by
    have h1 : (χ.period.toNat : ℤ) = χ.period := h.period_toNat
    have h2 : χ.period = χ.ω.period := rfl
    rw [hp] at h1; omega
  have hf : 2 ≤ χ.ω.period := by omega
  obtain ⟨t0, ht0⟩ := hc
  have hspan := MarkedInner.span_compose hD hωL
  have hM2 : 2 ≤ span χ.D := two_le_span_of_two_le_card hD h.2.1
  have h19 : (span χ.parent : ℤ) = 19 := by
    have := congrArg span ht0
    rw [span_translate, packedH_span] at this
    exact_mod_cast this.symm
  have hlt : (χ.ω.width : ℤ) < χ.ω.period := hωL.2.2.1.2
  have hw1 : (χ.ω.width : ℤ) = 1 := by
    have hspan' : (span χ.parent : ℤ) = span χ.D * χ.ω.period + χ.ω.width := hspan
    rw [hpZ] at hspan' hlt
    omega
  have hWne : χ.ω.W.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : χ.ω.width = 0 := by
      unfold MarkedInner.width; rw [hne]; simp [span, contents]
    omega
  have hωn : χ.ω.IsLegalNonempty := ⟨hωL, hWne⟩
  have hWc : IsConnectedSkew χ.ω.W := hωn.nonemptyMark.2.1
  obtain ⟨s, t, hph⟩ := hωn.exists_phases
  have hwz : χ.ω.widthZ = 1 := hw1
  have hs1 : s = 1 := by have := hph.1; have := hph.2.1; omega
  have ht1 : t = 0 := by have := hph.2.2.1; have := hph.2.2.2.1; omega
  have hA : IsConnectedSkew (χ.ω.compose χ.D) := hωL.isConnectedSkew_compose hD
  have hspanA : span (χ.ω.compose χ.D) = 19 := by
    have : (span χ.parent : ℤ) = 19 := h19
    exact_mod_cast this
  have hXH : ∀ k : ℤ, 0 ≤ k → k ≤ 19 → Xw packedH k = Xw (χ.ω.compose χ.D) k := fun k h0 h1 => by
    rw [ht0]; exact Xw_translate' hA t0 h0 (by rw [hspanA]; exact_mod_cast h1)
  have hYH : ∀ k : ℤ, 0 ≤ k → k ≤ 19 → Yw packedH k = Yw (χ.ω.compose χ.D) k := fun k h0 h1 => by
    rw [ht0]; exact Yw_translate' hA t0 h0 (by rw [hspanA]; exact_mod_cast h1)
  have WX : ∀ j x : ℤ, 0 ≤ j → j ≤ (span χ.D : ℤ) → 0 ≤ x → x ≤ 1 →
      (x ∉ holesB χ.ω.case s t → Xw (χ.ω.compose χ.D) (j * 2 + x) = Xw χ.ω.W x) ∧
      (x ∉ holesA χ.ω.case s t → Yw (χ.ω.compose χ.D) (j * 2 + x) = Yw χ.ω.W x) := by
    intro j x hj hjm hx hx1
    have := terminal_native_word_nonport hωn hph hf hD hj hjm hx (by rw [hwz]; exact hx1)
    rwa [hpZ] at this
  have hspW : (span χ.ω.W : ℤ) = 1 := hw1
  have hW1x : Xw χ.ω.W 1 = 1 := by
    have := Xw_span (P := χ.ω.W) (span_pos hWc)
    have e : (span χ.ω.W : ℤ) = 1 := hspW
    rwa [e] at this
  have hW1y : Yw χ.ω.W 1 = 0 := by
    have := Yw_span (P := χ.ω.W) (span_pos hWc)
    have e : (span χ.ω.W : ℤ) = 1 := hspW
    rwa [e] at this
  have hM2' : (1 : ℤ) ≤ span χ.D := by exact_mod_cast (by omega : 1 ≤ span χ.D)
  subst hs1 ht1
  rcases hcase : χ.ω.case
  · -- case a: the word X at position 2
    have h1 := (WX 1 0 (by norm_num) hM2' le_rfl (by norm_num)).1 (by simp [holesB, hcase])
    rw [Xw_zero] at h1
    have := hXH 2 (by norm_num) (by norm_num)
    rw [packedH_Xw_two] at this
    norm_num at h1
    omega
  · -- case b: the word X at position 1
    have h1 := (WX 0 1 le_rfl (by omega) (by norm_num) le_rfl).1 (by simp [holesB, hcase])
    rw [hW1x] at h1
    have := hXH 1 (by norm_num) (by norm_num)
    rw [packedH_Xw_one] at this
    norm_num at h1
    omega
  · -- case c: the word Y at position 3
    have h1 := (WX 1 1 (by norm_num) hM2' (by norm_num) le_rfl).2 (by simp [holesA, hcase])
    rw [hW1y] at h1
    have := hYH 3 (by norm_num) (by norm_num)
    rw [packedH_Yw_three] at this
    norm_num at h1
    omega
  · -- case d: the word X at position 2
    have h1 := (WX 1 0 (by norm_num) hM2' le_rfl (by norm_num)).1 (by simp [holesB, hcase])
    rw [Xw_zero] at h1
    have := hXH 2 (by norm_num) (by norm_num)
    rw [packedH_Xw_two] at this
    norm_num at h1
    omega

/-- **The packed chart is source-minimal.**  Every proper legal chart of the span-19 parent has a
period between 2 and 9, and the only period scoring below 3 is 2, which has no chart. -/
theorem packedChart_isSourceMinimal : packedChart.IsSourceMinimal packedH := by
  refine ⟨packedChart_properLegal, packedChart_isChartOf, fun χ' h' hc' => ?_⟩
  have hs1 := packedChart_properLegal.score_eq packedChart_isChartOf
  have hs2 := h'.score_eq hc'
  have hper : packedChart.period.toNat = 3 := by
    have : packedChart.period = 3 := packedMark_period
    rw [this]; rfl
  rw [hs1, hs2, packedH_span, hper]
  by_contra hlt
  rw [not_le, score_lt_iff] at hlt
  have h2 := h'.two_le_period
  have h9 := h'.two_mul_period_le hc'
  rw [packedH_span] at h9
  have hp : χ'.period.toNat = 2 := by
    generalize χ'.period.toNat = p at h2 h9 hlt
    have h9' : p ≤ 9 := by omega
    interval_cases p <;> simp_all
  exact packedH_no_period_two h' hc' hp

end SkewRestorationBash
