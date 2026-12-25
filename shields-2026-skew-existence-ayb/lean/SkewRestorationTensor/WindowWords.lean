/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/WindowWords.lean (cited tensor)
import SkewRestorationClock.Words.ChartInner
import SkewRestorationClock.Words.Transform
import SkewGluing.MixedPairs

/-!
# Reconstruction from end windows

A connected skew diagram of span less than twice the window length is determined up to
translation by the closed words in its first window and the first window of its half-turn.
This is the window-identification step of `lem:divisor-test`.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words

/-- Overlapping end windows determine a connected skew diagram up to translation. -/
theorem translate_of_end_words {A B : Diagram} {g : ℕ}
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hspan : span A = span B) (hshort : span A < 2 * g)
    (hfirst : ∀ k, k < g → k ≤ span A →
      wordX A k = wordX B k ∧ wordY A k = wordY B k)
    (hlast : ∀ k, k < g → k ≤ span A →
      wordX A (span A - k) = wordX B (span B - k) ∧
      wordY A (span A - k) = wordY B (span B - k)) :
    ∃ v, B = translate v A := by
  have hwords : ∀ k, k < span A → wordX A k = wordX B k ∧ wordY A k = wordY B k := by
    intro k hk
    by_cases hkg : k < g
    · exact hfirst k hkg (by omega)
    · have ht : span A - k < g := by omega
      have he := hlast (span A - k) ht (by omega)
      rw [← hspan, Nat.sub_sub_self (by omega)] at he
      exact he
  apply eq_translate_of_bits hA hB hspan
  · intro k hk hkA
    have he := (hwords k hkA).2
    rw [wordY_internal hk hkA, wordY_internal hk (by omega)] at he
    exact he
  · intro k hk hkA
    have he := (hwords k hkA).1
    rw [wordX_internal hk hkA, wordX_internal hk (by omega)] at he
    exact he

/-- The two readings' first windows determine a connected skew diagram up to translation. -/
theorem translate_of_two_readings {A B : Diagram} {g : ℕ}
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hspan : span A = span B) (hshort : span A < 2 * g)
    (hfirst : ∀ k, k < g → k ≤ span A →
      wordX A k = wordX B k ∧ wordY A k = wordY B k)
    (hturned : ∀ k, k < g → k ≤ span A →
      wordX (rotate A) k = wordX (rotate B) k ∧
      wordY (rotate A) k = wordY (rotate B) k) :
    ∃ v, B = translate v A := by
  apply translate_of_end_words hA hB hspan hshort hfirst
  intro k hkg hk
  have he := hturned k hkg hk
  rw [wordX_rotate hA hk, wordY_rotate hA hk,
    wordX_rotate hB (by omega), wordY_rotate hB (by omega)] at he
  exact ⟨he.2, he.1⟩

/-- The southwest-normalized representatives of the two diagrams are equal. -/
theorem normalize_eq_of_two_readings {A B : Diagram} {g : ℕ}
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hspan : span A = span B) (hshort : span A < 2 * g)
    (hfirst : ∀ k, k < g → k ≤ span A →
      wordX A k = wordX B k ∧ wordY A k = wordY B k)
    (hturned : ∀ k, k < g → k ≤ span A →
      wordX (rotate A) k = wordX (rotate B) k ∧
      wordY (rotate A) k = wordY (rotate B) k) :
    normalize B = normalize A := by
  obtain ⟨v, rfl⟩ := translate_of_two_readings hA hB hspan hshort hfirst hturned
  exact normalize_translate hA.2.1 v

/-- A proper chart's inner and parent have the same first window. -/
theorem chart_inner_first_window {B : Diagram} {χ : Chart} {p M w : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (hwid : χ.ω.width = w)
    (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p) (hN : span B = M * p + w)
    {k : ℕ} (hk : k < p) :
    wordX χ.ω.E k = wordX B k ∧ wordY χ.ω.E k = wordY B k := by
  have h := chart_inner_words hB hχ hch hper hwid hp hM hw hN k (by omega)
  simpa only [innerSel_lt hk] using h

/-- A proper chart has the same first window in the half-turn reading as its parent. -/
theorem chart_inner_turned_window {B : Diagram} {χ : Chart} {p M w : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (hwid : χ.ω.width = w)
    (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p) (hN : span B = M * p + w)
    {k : ℕ} (hk : k < p) :
    wordX (rotate χ.ω.E) k = wordX (rotate B) k ∧
      wordY (rotate χ.ω.E) k = wordY (rotate B) k := by
  have hperR : χ.rotate.period = p := by
    change χ.ω.rotate.period = p
    rw [MarkedInner.period_rotate]
    exact hper
  have hwidR : χ.rotate.ω.width = w := by
    change χ.ω.rotate.width = w
    rw [MarkedInner.width_rotate]
    exact hwid
  have hNR : span (rotate B) = M * p + w := by
    rw [span_rotate]
    exact hN
  have h := chart_inner_first_window (isConnectedSkew_rotate hB) hχ.rotate
    (TwoRoots.chart_rotate hχ hch) hperR hwidR hp hM hw hNR hk
  exact h

/-- Two proper charts with common two-reading parent windows have translated inners. -/
theorem chart_inners_translate_of_windows {B C : Diagram} {χ ψ : Chart} {p M L w : ℕ}
    (hB : IsConnectedSkew B) (hC : IsConnectedSkew C)
    (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hχB : χ.IsChartOf B) (hψC : ψ.IsChartOf C)
    (hχp : χ.period = p) (hψp : ψ.period = p)
    (hχw : χ.ω.width = w) (hψw : ψ.ω.width = w)
    (hp : 2 ≤ p) (hM : 2 ≤ M) (hL : 2 ≤ L) (hw : w < p)
    (hBspan : span B = M * p + w) (hCspan : span C = L * p + w)
    (hfirst : ∀ k, k < p → wordX B k = wordX C k ∧ wordY B k = wordY C k)
    (hturned : ∀ k, k < p →
      wordX (rotate B) k = wordX (rotate C) k ∧
      wordY (rotate B) k = wordY (rotate C) k) :
    ∃ v, ψ.ω.E = translate v χ.ω.E := by
  have hχspan : span χ.ω.E = p + w := by
    rw [← hχw]
    exact (chart_numerics hχp.symm hχ).2.2.2.2.2.2.1
  have hψspan : span ψ.ω.E = p + w := by
    rw [← hψw]
    exact (chart_numerics hψp.symm hψ).2.2.2.2.2.2.1
  apply translate_of_two_readings (g := p) hχ.2.2.2.1.1 hψ.2.2.2.1.1
    (hχspan.trans hψspan.symm) (by omega)
  · intro k hk _
    have h1 := chart_inner_first_window hB hχ hχB hχp hχw hp hM hw hBspan hk
    have h2 := chart_inner_first_window hC hψ hψC hψp hψw hp hL hw hCspan hk
    have h3 := hfirst k hk
    exact ⟨h1.1.trans (h3.1.trans h2.1.symm), h1.2.trans (h3.2.trans h2.2.symm)⟩
  · intro k hk _
    have h1 := chart_inner_turned_window hB hχ hχB hχp hχw hp hM hw hBspan hk
    have h2 := chart_inner_turned_window hC hψ hψC hψp hψw hp hL hw hCspan hk
    have h3 := hturned k hk
    exact ⟨h1.1.trans (h3.1.trans h2.1.symm), h1.2.trans (h3.2.trans h2.2.symm)⟩

/-- Divisor-pitch charts of a parent and its inner have the same inner up to translation. -/
theorem divisor_chart_inners_translate {B : Diagram} {η χ ψ : Chart} {p g : ℕ}
    (hB : IsConnectedSkew B)
    (hη : η.IsProperLegal) (hηB : η.IsChartOf B) (hηp : η.period = p)
    (hχ : χ.IsProperLegal) (hχB : χ.IsChartOf B) (hχg : χ.period = g)
    (hψ : ψ.IsProperLegal) (hψE : ψ.IsChartOf η.ω.E) (hψg : ψ.period = g)
    (hg : 2 ≤ g) (hgp : g < p) (hdiv : g ∣ p) :
    ∃ v, ψ.ω.E = translate v χ.ω.E := by
  obtain ⟨_, hp, hηM, hηw, _, _, hηEspan, _⟩ := chart_numerics hηp.symm hη
  have hBN := (chart_numerics_of_isChartOf hηp.symm hη hηB).1
  obtain ⟨_, _, hχM, hχw, _, _, _, _⟩ := chart_numerics hχg.symm hχ
  obtain ⟨_, _, hψM, _, _, _, _, _⟩ := chart_numerics hψg.symm hψ
  have hχnum := chart_numerics_of_isChartOf hχg.symm hχ hχB
  have hψnum := chart_numerics_of_isChartOf hψg.symm hψ hψE
  have hmod : span B % g = span η.ω.E % g := by
    rw [hBN, hηEspan]
    have hpg : p % g = 0 := Nat.mod_eq_zero_of_dvd hdiv
    simp [Nat.add_mod, Nat.mul_mod, hpg]
  have hwidth : χ.ω.width = ψ.ω.width := by
    rw [hχnum.2.1, hψnum.2.1, hmod]
  have hψspan : span η.ω.E = span ψ.D * g + χ.ω.width := by
    rw [hwidth]
    exact hψnum.1
  apply chart_inners_translate_of_windows hB hη.2.2.2.1.1 hχ hψ hχB hψE
    hχg hψg rfl hwidth.symm hg hχM hψM hχw hχnum.1 hψspan
  · intro k hk
    have h := chart_inner_first_window hB hη hηB hηp rfl hp hηM hηw hBN
      (lt_trans hk hgp)
    exact ⟨h.1.symm, h.2.symm⟩
  · intro k hk
    have h := chart_inner_turned_window hB hη hηB hηp rfl hp hηM hηw hBN
      (lt_trans hk hgp)
    exact ⟨h.1.symm, h.2.symm⟩

end SkewRestorationTensor
