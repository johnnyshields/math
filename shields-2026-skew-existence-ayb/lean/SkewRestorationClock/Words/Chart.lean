/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/Chart.lean (the cited two-slot proposition)
import SkewRestorationClock.Words.Decode
import SkewRestorationClock.Words.ChartHV
import SkewRestorationClock.Words.ChartVV
import SkewRestorationClock.Words.Score

/-!
# The chart of a diagram with at most two varying residues

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`, `prop:two-slots`, `eq:samples`).

`two_slots_chart`: let `B` be connected of span `N = M p + w`, `p, M ≥ 2`, `0 ≤ w < p`, with at
most two varying labeled residues modulo `p`.  Then `B` has a proper legal chart of pitch `p` and
width `w` with outer of span `M`, inner of span `p + w`, both factors with strictly fewer cells
than `B`, and `H_A(j) = H_B(j p + w) = H_B((j + 1) p - 1) > 0` for `0 ≤ j < M`.  The chart is the
empty-mark chart for `w = 0` (`exists_chart_empty`) and for `w > 0` of the type HH, VV, HV or VH
read off the varying residues (`slot_phases`).

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

variable {p M w : ℕ}

theorem wordX_translate {D : Diagram} (hD : IsConnectedSkew D) (t : ℤ × ℤ) {k : ℕ}
    (hk : k ≤ span D) : wordX (translate t D) k = wordX D k := by
  have hc := isConnectedSkew_translate t hD
  have hsp := span_translate (D := D) t
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [wordX_zero, wordX_zero]
  rcases hk.lt_or_eq with hlt | rfl
  · rw [wordX_internal hk0 (by omega), wordX_internal hk0 hlt]
    exact wordB_translate hD t (k := (k : ℤ)) (by omega) (by omega)
  · have h1 := wordX_span hc
    rw [hsp] at h1
    rw [h1, wordX_span hD]

theorem wordY_translate {D : Diagram} (hD : IsConnectedSkew D) (t : ℤ × ℤ) {k : ℕ}
    (hk : k ≤ span D) : wordY (translate t D) k = wordY D k := by
  have hc := isConnectedSkew_translate t hD
  have hsp := span_translate (D := D) t
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [wordY_zero, wordY_zero]
  rcases hk.lt_or_eq with hlt | rfl
  · rw [wordY_internal hk0 (by omega), wordY_internal hk0 hlt]
    exact wordA_translate hD t (k := (k : ℤ)) (by omega) (by omega)
  · have h1 := wordY_span hc
    rw [hsp] at h1
    rw [h1, wordY_span hD]

theorem heightB_translate {D : Diagram} (hD : IsConnectedSkew D) (t : ℤ × ℤ) {k : ℕ}
    (hk : k ≤ span D) : heightB (translate t D) k = heightB D k := by
  unfold heightB wordHeight
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [wordX_translate hD t (by omega), wordY_translate hD t (by omega)]

/-- **Numerics, samples and sizes of a proper legal chart.**  For a proper legal chart `χ` of `B`
of pitch `p` and width `w`, `B` of span `M p + w`, `M ≥ 2`: the outer has span `M`, the inner
`p + w`, both have fewer cells than `B`, and `H_A(j) = H_B(j p + w) = H_B((j + 1) p - 1) > 0`. -/
theorem chart_facts {B : Diagram} (hB : IsConnectedSkew B) {χ : Chart} (hχ : χ.IsProperLegal)
    (hch : χ.IsChartOf B) (hper : χ.period = p) (hwid : χ.ω.width = w) (hp : 2 ≤ p)
    (hM : 2 ≤ M) (hw : w < p) (hN : span B = M * p + w) :
    span χ.D = M ∧ span χ.ω.E = p + w ∧ χ.D.card < B.card ∧ χ.ω.E.card < B.card ∧
      ∀ j, j < M → heightB χ.D j = heightB B (j * p + w) ∧
        heightB B (j * p + w) = heightB B ((j + 1) * p - 1) ∧ 0 < heightB χ.D j := by
  have hperZ : (p : ℤ) = χ.period := hper.symm
  obtain ⟨-, -, -, -, hw1, hM1, hE1, -⟩ := chart_numerics hperZ hχ
  obtain ⟨hwmod, hMdiv⟩ := width_eq_mod_of_span hw hN
  have hDM : span χ.D = M := by
    have := chart_numerics_of_isChartOf hperZ hχ hch
    obtain ⟨-, -, h3, -⟩ := this
    rw [h3, ← hMdiv]
  have hEw : span χ.ω.E = p + w := by rw [hE1, hwid]
  obtain ⟨hD, hc2, hE2, hleg⟩ := hχ
  obtain ⟨u, hu0⟩ := hch
  have hu : B = translate u (χ.ω.compose χ.D) := hu0
  have hCc : IsConnectedSkew (χ.ω.compose χ.D) := hleg.isConnectedSkew_compose hD
  have hf : 2 ≤ χ.ω.period := by
    have : χ.period = χ.ω.period := rfl
    omega
  have hperω : χ.ω.period = (p : ℤ) := hperZ.symm
  have hwidZ : χ.ω.widthZ = (w : ℤ) := by unfold MarkedInner.widthZ; rw [hwid]
  have hBC : ∀ k, k ≤ span B → heightB B k = heightB (χ.ω.compose χ.D) k := by
    intro k hk
    have e : span B = span (χ.ω.compose χ.D) := by rw [hu, span_translate]
    rw [hu, heightB_translate hCc u (by omega)]
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hsamp : ∀ j, j < M → heightB χ.D j = heightB B (j * p + w) ∧
      heightB B (j * p + w) = heightB B ((j + 1) * p - 1) := by
    intro j hj
    have hj1 : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hj
    have hjp : 1 ≤ (j + 1) * p := by nlinarith
    have hpr := hleg.hwd_compose_private hf hD (j := (j : ℤ)) (by positivity)
      (by rw [hDM]; exact_mod_cast hj)
    rw [hperω, hwidZ] at hpr
    have e1 : (j : ℤ) * p + w = ((j * p + w : ℕ) : ℤ) := by push_cast; ring
    have e2 : (j : ℤ) * p + p - 1 = (((j + 1) * p - 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hjp]; ring
    have hspC : span (χ.ω.compose χ.D) = span B := by rw [hu, span_translate]
    rw [e1, e2, hwd_eq_heightB hCc (by nlinarith), hwd_eq_heightB hCc (by omega),
      hwd_eq_heightB hD (by omega)] at hpr
    rw [hBC _ (by nlinarith), hBC _ (by omega)]
    exact ⟨hpr.1.symm, hpr.1.trans hpr.2.symm⟩
  have hcw := closedWord_wordX_wordY hD
  have hsz := MarkedInner.decoder_sizes hleg hf hD hB hu (fun j hj0 hj => by
    obtain ⟨j', rfl⟩ := Int.eq_ofNat_of_zero_le hj0
    have hj' : j' < M := by rw [hDM] at hj; exact_mod_cast hj
    have := (hsamp j' hj').1
    rw [hperω, hwidZ]
    have e1 : ((j' : ℕ) : ℤ) * p + w = ((j' * p + w : ℕ) : ℤ) := by push_cast; ring
    rw [e1, hwd_eq_heightB hD (by omega), hwd_eq_heightB hB (by nlinarith)]
    exact this) (by omega)
  refine ⟨hDM, hEw, hsz.2.2.1, hsz.2.2.2, fun j hj => ⟨(hsamp j hj).1, (hsamp j hj).2, ?_⟩⟩
  exact hcw.height_pos j (by omega)

/-- **`prop:two-slots`, construction.**  Let `B` be connected of span `N = M p + w`, `p, M ≥ 2`,
`0 ≤ w < p`, with at most two varying labeled residues modulo `p`.  Then `B` has a proper legal
chart of pitch `p` and width `w`, with outer of span `M`, inner of span `p + w`, both factors with
strictly fewer cells than `B`, and `H_A(j) = H_B(j p + w) = H_B((j + 1) p - 1) > 0` for
`0 ≤ j < M` (`eq:samples`). -/
theorem two_slots_chart {B : Diagram} (hB : IsConnectedSkew B) (hp : 2 ≤ p) (hM : 2 ≤ M)
    (hw : w < p) (hN : span B = M * p + w) (hV : (diagramVariesSet B p).card ≤ 2) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B ∧ χ.period = p ∧ χ.ω.width = w ∧
      span χ.D = M ∧ span χ.ω.E = p + w ∧ χ.D.card < B.card ∧ χ.ω.E.card < B.card ∧
      ∀ j, j < M → heightB χ.D j = heightB B (j * p + w) ∧
        heightB B (j * p + w) = heightB B ((j + 1) * p - 1) ∧ 0 < heightB χ.D j := by
  by_cases hw0 : w = 0
  · subst hw0
    obtain ⟨χ, h1, h2, h3, hW, h4, h5, h6, h7, h8⟩ :=
      exists_chart_empty hB hp hM (by simpa using hN) hV
    refine ⟨χ, h1, h2, h3, ?_, h4, by simpa using h5, h6, h7, by simpa using h8⟩
    simp [MarkedInner.width, hW, span, contents]
  · have hw0' : 0 < w := Nat.pos_of_ne_zero hw0
    have hcw := closedWord_wordX_wordY hB
    obtain ⟨cs, s, t, hset, hr, hmix, -, hta, htb⟩ := slot_phases hcw hp hM hw hN hV
    obtain ⟨hs1, hsw, htw⟩ := hr hw0'
    have hset' : diagramVariesSet B p = portSlots cs s t := hset
    have key : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B ∧ χ.period = p ∧ χ.ω.width = w := by
      cases cs
      · obtain ⟨χ, h1, h2, h3, -, -, h4⟩ :=
          exists_chart_hh hB hp hM hw0' hw hN hV hset' hs1 hsw htw (hta rfl)
        exact ⟨χ, h1, h2, h3, h4⟩
      · obtain ⟨χ, h1, h2, h3, -, -, h4⟩ :=
          exists_chart_vv hB hp hM hw0' hw hN hset' hs1 hsw htw (htb rfl)
        exact ⟨χ, h1, h2, h3, h4⟩
      · obtain ⟨χ, h1, h2, h3, -, -, h4⟩ :=
          exists_chart_hv hB hp hM hw0' hw hN hset' hsw (hmix (Or.inl rfl))
        exact ⟨χ, h1, h2, h3, h4⟩
      · obtain ⟨χ, h1, h2, h3, -, -, h4⟩ :=
          exists_chart_vh hB hp hM hw0' hw hN hV hset' hsw (hmix (Or.inr rfl))
        exact ⟨χ, h1, h2, h3, h4⟩
    obtain ⟨χ, h1, h2, h3, h4⟩ := key
    obtain ⟨f1, f2, f3, f4, f5⟩ := chart_facts hB h1 h2 h3 h4 hp hM hw hN
    exact ⟨χ, h1, h2, h3, h4, f1, f2, f3, f4, f5⟩

/-! ## Non-vacuity

The chart figure `domino ∘_ω E` of the gluing development has span `8 = 2 · 3 + 2`, pitch `3`,
width `2` and two varying labeled residues; `two_slots_chart` applies to it. -/

example : ∃ χ : Chart, χ.IsProperLegal ∧
    χ.IsChartOf (MarkedInner.compose domino chartFigureInner) ∧ χ.period = 3 ∧ χ.ω.width = 2 ∧
      span χ.D = 2 ∧ span χ.ω.E = 3 + 2 := by
  have hB : IsConnectedSkew (MarkedInner.compose domino chartFigureInner) := by decide +kernel
  have hN : span (MarkedInner.compose domino chartFigureInner) = 2 * 3 + 2 := by decide +kernel
  have hV : (diagramVariesSet (MarkedInner.compose domino chartFigureInner) 3).card ≤ 2 := by
    decide +kernel
  obtain ⟨χ, h1, h2, h3, h4, h5, h6, -⟩ :=
    two_slots_chart (p := 3) (M := 2) (w := 2) hB (by norm_num) le_rfl (by norm_num) hN hV
  exact ⟨χ, h1, h2, h3, h4, h5, h6⟩

end SkewRestorationClock.Words
