/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/ChartInner.lean (coherent two-slot recognition dependency)
import SkewGluing.Lines.FirstWindow
import SkewGluing.Decoder
import SkewRestorationClock.Words.Chart
import SkewRestorationClock.Words.ChartVH
import SkewRestorationClock.Words.Ports

/-!
# The inner of a chart reads the first and last windows of the parent

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`, `prop:two-slots`: "inner words taken from `[0, p - 1]` and `[M p, N]` of
`B`").

For a proper legal chart `χ` of a connected `B` of span `M p + w` and pitch `p`, width `w`, the
closed words of the inner `χ.ω.E` are those of `B` on the first window and on the last window:
`wordX E k = wordX B k` for `1 ≤ k < p` (`chart_inner_first`) and
`wordX E k = wordX B ((M - 1) p + k)` for `w + 1 ≤ k < p + w` (`chart_inner_last`); the same for
`Y`.  Together (`chart_inner_words`): the words of `E` are `innerSel p M` of the words of `B`
at every position `0 ≤ k ≤ p + w`.

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

/-- A window at the bottom: if `Y` and `X` agree up to the translation `o` on the contents
`≤ c`, their diagonals agree there. -/
theorem diag_of_window_first {X Y : Diagram} {o : ℤ × ℤ} {c : ℤ}
    (h : ∀ y : ℤ × ℤ, content y ≤ c → (y ∈ Y ↔ y - o ∈ X)) {k : ℤ} (hk : k ≤ c)
    (hkX : k - content o ∈ contents X) :
    diagLo Y k = diagLo X (k - content o) + o.1 ∧ diagHi Y k = diagHi X (k - content o) + o.1 := by
  have hc : content o = o.2 - o.1 := rfl
  have key : ∀ i : ℤ, (i, i + k) ∈ Y ↔ (i - o.1, (i - o.1) + (k - content o)) ∈ X := by
    intro i
    have e : ((i, i + k) : ℤ × ℤ) - o = (i - o.1, (i - o.1) + (k - content o)) := by
      ext
      · simp
      · simp only [Prod.snd_sub]; omega
    rw [← e]
    exact h _ (by simp only [content]; omega)
  constructor
  · apply diagLo_eq_of
    · rw [key]
      have := diagLo_mem hkX
      convert this using 2 <;> ring
    · intro i hi
      have := diagLo_le (D := X) (k := k - content o) ((key i).mp hi) (by ring)
      omega
  · apply diagHi_eq_of
    · rw [key]
      have := diagHi_mem hkX
      convert this using 2 <;> ring
    · intro i hi
      have := le_diagHi (D := X) (k := k - content o) ((key i).mp hi) (by ring)
      omega

variable {ω : MarkedInner} {D : Diagram}

/-- The boundary words of the composite on the first window are those of the inner. -/
theorem words_compose_first (hω : ω.IsLegal) (hD : IsConnectedSkew D) {k : ℤ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ ω.period - 1) :
    wordA (ω.compose D) k = wordA ω.E k ∧ wordB (ω.compose D) k = wordB ω.E k := by
  have hq := hω.period_pos
  have hmin := hω.minContent_compose hD
  have hco := hω.content_origin_sw hD
  have hcE := hω.1.contents_eq
  have hspE : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
  have win : ∀ y : ℤ × ℤ, content y ≤ minContent (ω.compose D) + ω.period - 1 →
      (y ∈ ω.compose D ↔ y - ω.origin D (sw D) ∈ ω.E) := fun y hy =>
    hω.first_window_mem hD hy
  have hmem : ∀ j : ℤ, 0 ≤ j → j ≤ ω.period - 1 →
      minContent (ω.compose D) + j - content (ω.origin D (sw D)) ∈ contents ω.E := by
    intro j h1 h2
    rw [hco, hcE, Finset.mem_Icc, hmin]
    have : 0 ≤ (ω.width : ℤ) := by positivity
    constructor <;> nlinarith
  have d1 := diag_of_window_first win (k := minContent (ω.compose D) + (k - 1))
    (by omega) (by simpa [add_assoc] using hmem (k - 1) (by omega) (by omega))
  have d2 := diag_of_window_first win (k := minContent (ω.compose D) + k)
    (by omega) (by simpa [add_assoc] using hmem k (by omega) (by omega))
  have e1 : minContent (ω.compose D) + (k - 1) - content (ω.origin D (sw D)) =
      minContent ω.E + k - 1 := by rw [hco, hmin]; ring
  have e2 : minContent (ω.compose D) + k - content (ω.origin D (sw D)) =
      minContent ω.E + k := by rw [hco, hmin]; ring
  have e3 : minContent (ω.compose D) + k - 1 = minContent (ω.compose D) + (k - 1) := by ring
  rw [e1] at d1
  rw [e2] at d2
  unfold wordA wordB bitA bitB
  rw [e3, d1.1, d2.1, d1.2, d2.2]
  constructor <;> ring

variable {p M w : ℕ}

/-- **Gap: the inner of a chart.**  For a proper legal chart of `B` of pitch `p`, width `w`, `B`
of span `M p + w`, `M ≥ 2`: the closed words of the inner are those of `B` on `[0, p - 1]` and
`[M p, N]`, that is `innerSel p M`. -/
theorem chart_inner_words {B : Diagram} (hB : IsConnectedSkew B) {χ : Chart}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B) (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p) (hN : span B = M * p + w) :
    ∀ k, k ≤ p + w → wordX χ.ω.E k = innerSel p M (wordX B) k ∧
      wordY χ.ω.E k = innerSel p M (wordY B) k := by
  obtain ⟨hDM, hEw, -, -, -⟩ := chart_facts hB hχ hch hper hwid hp hM hw hN
  obtain ⟨hD, -, -, hleg⟩ := hχ
  obtain ⟨u, hu0⟩ := hch
  have hu : B = translate u (χ.ω.compose χ.D) := hu0
  have hCc : IsConnectedSkew (χ.ω.compose χ.D) := hleg.isConnectedSkew_compose hD
  have hEc : IsConnectedSkew χ.ω.E := hleg.1.1
  have hperω : χ.ω.period = (p : ℤ) := hper
  have hspC : span (χ.ω.compose χ.D) = span B := by rw [hu, span_translate]
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hBC : ∀ k, k ≤ span B → wordX B k = wordX (χ.ω.compose χ.D) k ∧
      wordY B k = wordY (χ.ω.compose χ.D) k := fun k hk => by
    rw [hu]
    exact ⟨wordX_translate hCc u (by omega), wordY_translate hCc u (by omega)⟩
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [innerSel_lt (by omega), innerSel_lt (by omega), wordX_zero, wordY_zero, wordX_zero,
      wordY_zero]
    exact ⟨rfl, rfl⟩
  by_cases hkp : k < p
  · rw [innerSel_lt hkp, innerSel_lt hkp, (hBC k (by omega)).1, (hBC k (by omega)).2]
    have h := words_compose_first hleg hD (k := (k : ℤ)) (by exact_mod_cast hk0)
      (by rw [hperω]; omega)
    rw [wordX_internal hk0 (by omega), wordY_internal hk0 (by omega),
      wordX_internal hk0 (by omega), wordY_internal hk0 (by omega)]
    exact ⟨h.2.symm, h.1.symm⟩
  · obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hmp : (m + 1) * p = m * p + p := by ring
    rcases (by omega : k < p + w ∨ k = p + w) with hlt | rfl
    · rw [innerSel_ge (by omega), innerSel_ge (by omega)]
      simp only [Nat.add_sub_cancel]
      have hk' : m * p + k < span B := by omega
      have hk1 : 1 ≤ m * p + k := by omega
      rw [(hBC _ hk'.le).1, (hBC _ hk'.le).2]
      have h := hleg.words_compose_last hD (k := ((m * p + k : ℕ) : ℤ))
        (by rw [hDM]; rw [hperω]; push_cast; nlinarith) (by rw [hspC]; omega)
      rw [hDM] at h
      have e : ((m * p + k : ℕ) : ℤ) - (((m + 1 : ℕ) : ℤ) - 1) * (p : ℤ) = (k : ℤ) := by
        push_cast; ring
      rw [hperω, e] at h
      rw [wordX_internal hk0 (by omega), wordY_internal hk0 (by omega)]
      have hX := wordB_eq_wordX (B := χ.ω.compose χ.D) hk1 (by omega)
      have hY := wordA_eq_wordY (B := χ.ω.compose χ.D) hk1 (by omega)
      rw [← hX, ← hY]
      exact ⟨h.2.symm, h.1.symm⟩
    · rw [innerSel_ge (by omega), innerSel_ge (by omega)]
      simp only [Nat.add_sub_cancel]
      have hNe : m * p + (p + w) = span B := by omega
      rw [hNe, (hBC _ le_rfl).1, (hBC _ le_rfl).2, ← hspC,
        wordX_span hCc, wordY_span hCc, ← hEw, wordX_span hEc, wordY_span hEc]
      exact ⟨rfl, rfl⟩

/-- A labeled residue `r ≤ w` whose entries at `r` and at `M p + r` differ varies. -/
theorem mem_variesSet_of_ends {N : ℕ} {X Y : ℕ → ℤ} {ℓ : Label} {r : ℕ}
    (hN : N = M * p + w) (hw : w < p) (hr : r ≤ w)
    (h : word X Y ℓ r ≠ word X Y ℓ (M * p + r)) : (ℓ, r) ∈ variesSet N p X Y := by
  refine mem_variesSet.mpr ⟨by omega, r, Finset.mem_range.mpr (by omega), M * p + r,
    Finset.mem_range.mpr (by omega), Nat.mod_eq_of_lt (by omega), ?_, h⟩
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- **Gap: the phases of the chart.**  For a proper legal chart of `B` of pitch `p`, width `w`,
with at most two varying labeled residues, the chart's mark has phases `(s, t)` with
`s, t ≤ w` such that the varying labeled residues of `B` are exactly the variable slots
`portSlots` of its attachment case, and the equations of `eq:ports` hold on `B` for every block. -/
theorem chart_phases {B : Diagram} (hB : IsConnectedSkew B) {χ : Chart}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B) (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p) (hN : span B = M * p + w)
    (hV : (diagramVariesSet B p).card ≤ 2) :
    ∃ s t : ℕ, χ.ω.HasPhases s t ∧ s ≤ w ∧ t ≤ w ∧
      diagramVariesSet B p = portSlots χ.ω.case s t ∧
      ∀ j, j ≤ M → PortEquations χ.ω.case (wordX B) (wordY B) p s t j
        (wordX χ.D j) (wordY χ.D j) := by
  obtain ⟨hDM, -, -, -, -⟩ := chart_facts hB hχ hch hper hwid hp hM hw hN
  obtain ⟨hD, -, -, hleg⟩ := hχ
  obtain ⟨u, hu0⟩ := hch
  have hu : B = translate u (χ.ω.compose χ.D) := hu0
  have hCc : IsConnectedSkew (χ.ω.compose χ.D) := hleg.isConnectedSkew_compose hD
  have hperω : χ.ω.period = (p : ℤ) := hper
  have hspC : span (χ.ω.compose χ.D) = span B := by rw [hu, span_translate]
  obtain ⟨s0, t0, hph0⟩ := MarkedInner.IsLegal.exists_hasPhases hleg
  obtain ⟨⟨hs0, hs1, ht0, ht1⟩, -, -, hmix, hw0, hwp⟩ := MarkedInner.HasPhases.facts hleg hph0
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hwZ : (χ.ω.widthZ : ℤ) = (w : ℤ) := by unfold MarkedInner.widthZ; rw [hwid]
  have hsw : s ≤ w := by omega
  have htw : t ≤ w := by omega
  have hports : ∀ j, j ≤ M → PortEquations χ.ω.case (wordX B) (wordY B) p s t j
      (wordX χ.D j) (wordY χ.D j) := by
    intro j hj
    have h := compose_ports_words hleg hperω hph0 hD (j := j) (by omega)
    have hjp : j * p ≤ M * p := Nat.mul_le_mul_right p hj
    have hs' : j * p + s ≤ span (χ.ω.compose χ.D) := by omega
    have ht' : j * p + t ≤ span (χ.ω.compose χ.D) := by omega
    unfold PortEquations at h ⊢
    have eX : ∀ k, k ≤ span B → wordX B k = wordX (χ.ω.compose χ.D) k := fun k hk => by
      rw [hu]; exact wordX_translate hCc u (by omega)
    have eY : ∀ k, k ≤ span B → wordY B k = wordY (χ.ω.compose χ.D) k := fun k hk => by
      rw [hu]; exact wordY_translate hCc u (by omega)
    cases hc : χ.ω.case <;> simp only [hc] at h ⊢ <;>
      simp only [eX _ (by omega : j * p + s ≤ span B), eX _ (by omega : j * p + t ≤ span B),
        eY _ (by omega : j * p + s ≤ span B), eY _ (by omega : j * p + t ≤ span B)] <;> exact h
  have e0X : wordX χ.D 0 = 0 := wordX_zero _
  have e0Y : wordY χ.D 0 = 1 := wordY_zero _
  have eMX : wordX χ.D M = 1 := by rw [← hDM]; exact wordX_span hD
  have eMY : wordY χ.D M = 0 := by rw [← hDM]; exact wordY_span hD
  have h0 := hports 0 (by omega)
  have hM' := hports M le_rfl
  have hset : portSlots χ.ω.case s t ⊆ diagramVariesSet B p := by
    unfold PortEquations at h0 hM'
    simp only [zero_mul, zero_add] at h0
    have key : ∀ (ℓ : Label) (r : ℕ), r ≤ w → word (wordX B) (wordY B) ℓ r ≠
        word (wordX B) (wordY B) ℓ (M * p + r) → (ℓ, r) ∈ diagramVariesSet B p :=
      fun ℓ r hr h => mem_variesSet_of_ends hN hw hr h
    intro a ha
    cases hc : χ.ω.case <;> simp only [hc, portSlots, Finset.mem_insert,
      Finset.mem_singleton] at ha h0 hM' <;> rcases ha with rfl | rfl <;>
      apply key _ _ (by omega) <;> simp only [word] <;> omega
  have hdist : (portSlots χ.ω.case s t).card = 2 := by
    cases hc : χ.ω.case <;> simp only [portSlots]
    · exact Finset.card_pair (by simp)
    · exact Finset.card_pair (by simp)
    · refine Finset.card_pair ?_
      have := hmix (by rw [hc]; simp [AttachCase.IsMixed])
      simpa using fun h => this (by omega)
    · refine Finset.card_pair ?_
      have := hmix (by rw [hc]; simp [AttachCase.IsMixed])
      simpa using fun h => this (by omega)
  exact ⟨s, t, hph0, hsw, htw,
    (Finset.eq_of_subset_of_card_le hset (by omega)).symm, hports⟩

end SkewRestorationClock.Words
