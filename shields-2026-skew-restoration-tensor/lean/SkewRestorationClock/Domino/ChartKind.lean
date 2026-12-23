/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ChartKind.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.CanonicalStrips
import SkewRestorationClock.Words.ChartInner
import SkewRestorationClock.Domino.DominoOuter
import SkewRestorationClock.Words.Transform

/-!
# The seat kind of a domino chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `eq:signals`: "A row in HH or column in VV restores the input, the other two choices
the output").

`yDrop_iff_chart`: for a proper legal chart of `B` with outer of span `2`, the word `Y` of `B` drops
between the first two bands (`YDrop`) exactly when the port table says so: in HH when `y₁ ≠ 1`, in
VV when `1 - x₁ ≠ 1`, never in HV, and in VH when either holds.  Here `(x₁, y₁)` are the bits of
the outer at `1`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words

/-- The `Y` drop of a chart in terms of the case of its mark and the outer bits `(x₁, y₁)`. -/
def chartYDrop : AttachCase → ℤ → ℤ → Prop
  | .a, _, y => y ≠ 1
  | .b, x, _ => 1 - x ≠ 1
  | .c, _, _ => False
  | .d, x, y => y ≠ 1 ∨ 1 - x ≠ 1

/-- **The seat kind of a chart.** -/
theorem yDrop_iff_chart {B : Diagram} (hB : IsConnectedSkew B) {χ : Chart}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B) {p w : ℕ} (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hp : 2 ≤ p) (hw : w < p) (hN : span B = 2 * p + w)
    (hV : (diagramVariesSet B p).card ≤ 2) :
    YDrop B p ↔ chartYDrop χ.ω.case (wordX χ.D 1) (wordY χ.D 1) := by
  obtain ⟨s, t, hph, hsw, htw, hset, hports⟩ :=
    chart_phases hB hχ hch hper hwid hp (M := 2) le_rfl hw hN hV
  have h0 := hports 0 (by omega)
  have h1 := hports 1 (by omega)
  unfold PortEquations at h0 h1
  simp only [zero_mul, zero_add, one_mul, wordX_zero, wordY_zero] at h0 h1
  -- a residue that is not a `Y` port gives no drop
  have hnp : ∀ r, r < p → (Label.Y, r) ∉ portSlots χ.ω.case s t → wordY B r = wordY B (p + r) := by
    intro r hr hnot
    have hnv : ¬ Varies (span B) p (wordX B) (wordY B) Label.Y r := by
      intro hv
      apply hnot
      rw [← hset]
      exact mem_variesSet.mpr ⟨hr, hv⟩
    exact (not_varies_iff.mp hnv) r (p + r) (by omega) (by omega) (Nat.mod_eq_of_lt hr)
      (by rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt hr)
  -- a drop is a drop between the first two bands at a residue below `p`
  have hred : YDrop B p ↔ ∃ r, r < p ∧ wordY B r = 1 ∧ wordY B (p + r) ≠ 1 := by
    constructor
    · rintro ⟨k, hk, h1', h2'⟩
      by_cases hkp : k < p
      · exact ⟨k, hkp, h1', by rwa [Nat.mod_eq_of_lt hkp] at h2'⟩
      · exfalso
        apply h2'
        have : p + k % p = k := by
          have := Nat.div_add_mod k p
          have hd : k / p = 1 := by
            apply le_antisymm
            · have : k / p < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
              omega
            · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          rw [hd] at this; omega
        rw [this]; exact h1'
    · rintro ⟨r, hr, h1', h2'⟩
      exact ⟨r, by omega, h1', by rwa [Nat.mod_eq_of_lt hr]⟩
  rw [hred]
  have hts : t < p := by omega
  have hss : s < p := by omega
  cases hc : χ.ω.case
  · -- HH: `X_s`, `Y_t`
    simp only [hc] at h0 h1
    simp only [chartYDrop]
    constructor
    · rintro ⟨r, hr, e1, e2⟩
      by_contra hno
      by_cases hrt : r = t
      · subst hrt; apply e2; rw [h1.2]; exact hno
      · have := hnp r hr (by simp [hc, portSlots, hrt])
        exact e2 (by rw [← this]; exact e1)
    · intro h
      exact ⟨t, hts, by rw [h0.2], by rw [h1.2]; exact h⟩
  · -- VV: `X_t`, `Y_s`
    simp only [hc] at h0 h1
    simp only [chartYDrop]
    constructor
    · rintro ⟨r, hr, e1, e2⟩
      by_contra hno
      by_cases hrs : r = s
      · subst hrs; apply e2; rw [h1.2]; exact hno
      · have := hnp r hr (by simp [hc, portSlots, hrs])
        exact e2 (by rw [← this]; exact e1)
    · intro h
      exact ⟨s, hss, by rw [h0.2]; ring, by rw [h1.2]; exact h⟩
  · -- HV: no `Y` slot
    simp only [hc] at h0 h1
    simp only [chartYDrop, iff_false]
    rintro ⟨r, hr, e1, e2⟩
    have := hnp r hr (by simp [hc, portSlots])
    exact e2 (by rw [← this]; exact e1)
  · -- VH: `Y_t`, `Y_s`
    simp only [hc] at h0 h1
    simp only [chartYDrop]
    constructor
    · rintro ⟨r, hr, e1, e2⟩
      by_contra hno
      push Not at hno
      by_cases hrt : r = t
      · subst hrt; apply e2; rw [h1.1]; exact hno.1
      · by_cases hrs : r = s
        · subst hrs; apply e2; rw [h1.2]; omega
        · have := hnp r hr (by simp [hc, portSlots, hrt, hrs])
          exact e2 (by rw [← this]; exact e1)
    · rintro (h | h)
      · exact ⟨t, hts, by rw [h0.1], by rw [h1.1]; exact h⟩
      · exact ⟨s, hss, by rw [h0.2]; ring, by rw [h1.2]; exact h⟩

/-- **The kind of the turned chart.**  For a proper legal chart of `B` with a domino outer, the word
`Y` of the half-turn of `B` drops exactly when the chart is of the opposite mixed type: in the
ordinary cases HH, VV the kind is unchanged, HV has no drop and its turn does, and VH drops and its
turn does not. -/
theorem yDrop_rotate_iff {B : Diagram} (hB : IsConnectedSkew B) {χ : Chart}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B) {p w : ℕ} (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hp : 2 ≤ p) (hw : w < p) (hN : span B = 2 * p + w)
    (hV : (diagramVariesSet B p).card ≤ 2) (hD2 : span χ.D = 2) :
    (χ.ω.case = .a ∨ χ.ω.case = .b → (YDrop (rotate B) p ↔ YDrop B p)) ∧
      (χ.ω.case = .c → ¬ YDrop B p ∧ YDrop (rotate B) p) ∧
      (χ.ω.case = .d → YDrop B p ∧ ¬ YDrop (rotate B) p) := by
  have hrB := isConnectedSkew_rotate hB
  have hch' : χ.rotate.IsChartOf (rotate B) := SkewGluing.TwoRoots.chart_rotate hχ hch
  have hrN : span (rotate B) = 2 * p + w := by rw [span_rotate]; exact hN
  have hrV : (diagramVariesSet (rotate B) p).card ≤ 2 :=
    (card_varies_rotate hB (by omega) (by omega)).trans hV
  have h1 := yDrop_iff_chart hB hχ hch hper hwid hp hw hN hV
  have h2 := yDrop_iff_chart hrB hχ.rotate hch' (by exact hper)
    ((MarkedInner.width_rotate χ.ω).trans hwid) hp hw hrN hrV
  have hD := hχ.1
  have hx : wordX (rotate χ.D) 1 = wordY χ.D 1 := by
    rw [wordX_rotate hD (by omega), hD2]
  have hy : wordY (rotate χ.D) 1 = wordX χ.D 1 := by
    rw [wordY_rotate hD (by omega), hD2]
  have hee : wordX χ.D 1 = wordY χ.D 1 := by
    rcases outer_bits hD hD2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  have hbin : wordY χ.D 1 = 0 ∨ wordY χ.D 1 = 1 := by
    rcases outer_bits hD hD2 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [b]
  have h2' : YDrop (rotate B) p ↔ chartYDrop χ.ω.case.rotate (wordY χ.D 1) (wordY χ.D 1) := by
    rw [h2]
    show chartYDrop χ.ω.case.rotate (wordX (rotate χ.D) 1) (wordY (rotate χ.D) 1) ↔ _
    rw [hx, hy, hee]
  rw [hee] at h1
  refine ⟨fun h => ?_, fun hc => ?_, fun hc => ?_⟩
  · rcases h with hc | hc <;> rw [h2', h1] <;> simp [hc, AttachCase.rotate]
  · rw [h2', h1]; simp only [hc, AttachCase.rotate, chartYDrop]
    rcases hbin with h | h <;> simp [h]
  · rw [h2', h1]; simp only [hc, AttachCase.rotate, chartYDrop]
    rcases hbin with h | h <;> simp [h]

end SkewRestorationClock.Domino
