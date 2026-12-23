/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/MixedFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.MixedChain

/-!
# The last step of `lem:order-two`: even selected columns give a pitch-two chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`, last paragraph).

`alternating_of_out`: for a mixed chart of a domino composite whose word `Y` has no drop and whose
selected columns are the even positive ones, `Y` is the indicator of the even positions on all of
`[0, span]` (the labeled residues of `Y` do not vary: in HV there is no `Y` slot).
`pitchTwo_of_evens`: then the parent has a proper legal chart of pitch `2`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

theorem alternating_of_out (hThm : ThmPitch) {p : ℕ} {χ : Chart} (hχ : IsProperLegalOfPitch χ p)
    (hD : IsDominoOuter χ.D) (hmix : χ.ω.case.IsMixed) (hpe : Even p)
    (hnd : ¬ YDrop χ.parent p)
    (hC : ∀ i : Fin p, 0 < (i : ℕ) → (i ∈ neutralC (cellProfile χ.parent).2 p ↔ Even (i : ℕ))) :
    ∀ k, k ≤ span χ.parent → (wordY χ.parent k = 1 ↔ Even k) := by
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  have hV := varies_le_two hThm hχ
  have hD2 := span_eq_two_of_card_two hD.1 hD.2
  obtain ⟨hF, -, -, hp2, hw⟩ := hχ.span_data hch
  rw [hD2] at hF
  set w := χ.ω.width with hwdef
  -- the chart is of type HV
  have hcase : χ.ω.case = .c := by
    have h1 := yDrop_iff_chart hFc hχ.1 hch hχ.2 rfl hp2 hw hF hV
    have hee : wordX χ.D 1 = wordY χ.D 1 := by
      rcases outer_bits hD.1 hD2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    have hbin : wordY χ.D 1 = 0 ∨ wordY χ.D 1 = 1 := by
      rcases outer_bits hD.1 hD2 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [b]
    rcases hmix with hc | hc
    · exact hc
    · exfalso
      apply hnd
      rw [h1]
      simp only [hc, chartYDrop, hee]
      rcases hbin with h | h <;> simp [h]
  obtain ⟨s, t, hph, hsw, htw, hset, hports⟩ :=
    chart_phases hFc hχ.1 hch hχ.2 rfl hp2 (M := 2) le_rfl hw hF hV
  -- `Y` does not vary
  have hnv : ∀ r, r < p →
      ¬ Varies (span χ.parent) p (wordX χ.parent) (wordY χ.parent) Label.Y r := by
    intro r hr hv
    have : (Label.Y, r) ∈ diagramVariesSet χ.parent p := mem_variesSet.mpr ⟨hr, hv⟩
    rw [hset, hcase] at this
    simp [portSlots] at this
  have hp0 : 0 < p := by omega
  have hrep : ∀ k, k ≤ span χ.parent → wordY χ.parent k = wordY χ.parent (p + k % p) := by
    intro k hk
    have hlt := Nat.mod_lt k hp0
    exact (not_varies_iff.mp (hnv (k % p) hlt)) k (p + k % p) hk (by omega) rfl
      (by rw [Nat.add_mod_left, Nat.mod_mod])
  -- the value of `Y` at the middle band
  have hmid : ∀ i : Fin p, wordY χ.parent (p + i) = 1 ↔ Even (i : ℕ) := by
    intro i
    by_cases hi0 : (i : ℕ) = 0
    · have : wordY χ.parent p = 1 := by
        by_contra hne
        exact hnd ⟨0, by omega, by simp [wordY_zero], by simpa using hne⟩
      simp [hi0, this]
    · have h1 := hC i (Nat.pos_of_ne_zero hi0)
      simp only [neutralC, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      rw [← wordY_cellProfile hFc] at h1
      exact h1
  intro k hk
  rw [hrep k hk]
  have hlt := Nat.mod_lt k hp0
  have := hmid ⟨k % p, hlt⟩
  simp only at this
  rw [this]
  have e : k % p % 2 = k % 2 := Nat.mod_mod_of_dvd k (even_iff_two_dvd.mp hpe)
  simp only [Nat.even_iff, e]

/-- No proper legal chart of pitch `2` exists for a source-minimal chart of even pitch `p > 2`. -/
theorem no_pitchTwo {p : ℕ} {χ : Chart} (hχ : IsProperLegalOfPitch χ p)
    (hmin : χ.IsSourceMinimal χ.parent)
    (hp : 2 < p) (hpe : Even p) {χ'' : Chart} (h2 : IsProperLegalOfPitch χ'' 2)
    (hch : χ''.IsChartOf χ.parent) : False := by
  have hchF : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hs1 : χ.score = score (span χ.parent) p := hχ.score_eq hchF
  have hs2 : χ''.score = score (span χ.parent) 2 := h2.score_eq hch
  have hle := hmin.2.2 χ'' h2.1 hch
  have hlt := score_lt_of_dvd (N := span χ.parent) (even_iff_two_dvd.mp hpe) hp
  rw [hs1, hs2] at hle
  exact absurd hle (not_le.mpr hlt)

/-- **The mixed case of `lem:order-two`, from the even selection.** -/
theorem mixedContrast_false (hThm : ThmPitch) {p r : ℕ} {PF PG : Profile (r + 1)}
    {χ χ' : Chart} {S T : AnyStrip LambdaField p jtSeries}
    (h : MixedContrast PF PG χ χ' S T)
    (c6 : (S.isInp = false → SelectsEvens (neutralC (cellProfile χ.parent).2 p)) ∧
      (T.isInp = false → SelectsEvens (neutralC (cellProfile χ'.parent).2 p))) : False := by
  obtain ⟨hχ, hχ', hs⟩ := h.base.pair
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hch' : χ'.IsChartOf χ'.parent := ⟨0, (translate_zero).symm⟩
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  have hGc := hχ'.1.isConnectedSkew_parent_of hch'
  obtain ⟨w, hp2, hw, hNF, hNH, hwid, hwid'⟩ := domino_numerics hχ hχ' hs h.base.dom h.base.dom'
  have hSnm : S.isInp = false ∨ T.isInp = false := by
    have hk := h.kinds_ne
    revert hk
    cases S.isInp <;> cases T.isInp <;> simp
  rcases hSnm with hSo | hTo
  · have hnd : ¬ YDrop χ.parent p := fun hd => by
      have := h.kS.mpr hd; rw [hSo] at this; exact Bool.false_ne_true this
    have hC := c6.1 hSo
    have hY := alternating_of_out hThm hχ h.base.dom h.mixed h.p_even hnd (fun i hi => hC i hi)
    obtain ⟨χ'', h2, hch2⟩ := pitchTwo_chart hFc (by omega) hY
    exact no_pitchTwo hχ h.hmin h.p_gt h.p_even h2 hch2
  · have hnd : ¬ YDrop χ'.parent p := fun hd => by
      have := h.kT.mpr hd; rw [hTo] at this; exact Bool.false_ne_true this
    have hmix' : χ'.ω.case.IsMixed :=
      ((samePitchReadout hThm p r PF PG χ χ' h.base h.hmin).1).mp h.mixed
    have hC := c6.2 hTo
    have hY := alternating_of_out hThm hχ' h.base.dom' hmix' h.p_even hnd (fun i hi => hC i hi)
    obtain ⟨χ'', h2, hch2⟩ := pitchTwo_chart hGc (by omega) hY
    obtain ⟨-, χ3, h3, hch3, -⟩ := hThm χ'.parent χ'' 2 h2 hch2 χ.parent hFc hs.symm
    exact no_pitchTwo hχ h.hmin h.p_gt h.p_even h3 hch3

end SkewRestorationClock.Domino
