/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmitConverseMark.lean (dependency closure of the cell admission)
import SkewRestorationClock.Strip.WordsPorts
import SkewRestorationClock.Words.AdmitConverse
import SkewRestorationClock.Cell.Admission

/-!
# The inner of any legal mark satisfies the support inclusion

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:admit-test`): the converse of the construction, for the inner of a legal mark.

`terminalInInitial_of_legal`: for a legal mark `ω` of period `p ≥ 2` and width `w`, the inner
`ω.E` has `H(w) = H(p - 1) = 1` and its terminal head support is contained in its initial head
support (`TerminalInInitial p w ω.E`).  The mark is read as the chart `(domino, ω)`: its parent
`B = ω ∘ domino` has at most two varying labeled residues (`card_diagramVariesSet_compose_le`), the
words of the inner are the words of `B` on the first and last windows (`chart_inner_words`), and the
descending slots of `B` are the only residues whose support differs at the two ends
(`two_slots_count`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Words

theorem terminalInInitial_of_legal {ω : MarkedInner} (hω : ω.IsLegal) {p w : ℕ}
    (hper : ω.period = p) (hwid : ω.width = w) (hp : 2 ≤ p) :
    heightB ω.E w = 1 ∧ heightB ω.E (p - 1) = 1 ∧ TerminalInInitial p w ω.E := by
  have hD : IsConnectedSkew domino := by decide +kernel
  have hw : w < p := hwid ▸ Strip.width_lt_of_legal hω hper
  set B : Diagram := ω.compose domino with hBdef
  have hB : IsConnectedSkew B := hω.isConnectedSkew_compose hD
  have hN : span B = 2 * p + w := by
    have h := MarkedInner.span_compose hD hω
    have h2 : span domino = 2 := by decide +kernel
    rw [h2, hper, hwid] at h
    exact_mod_cast h
  obtain ⟨s, t, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s to ℕ using hs0
  lift t to ℕ using ht0
  have hV : (diagramVariesSet B p).card ≤ 2 :=
    Strip.card_diagramVariesSet_compose_le hω hper hp hph hD
  have hEcard : 2 ≤ ω.E.card := by
    have h1 := hω.1.span_eq
    have h2 : span ω.E ≤ ω.E.card := Finset.card_image_le
    have : span ω.E = p + w := by
      have : (span ω.E : ℤ) = p + w := by rw [h1, hper, hwid]
      exact_mod_cast this
    omega
  have hdc : 2 ≤ domino.card := by decide +kernel
  have hχ : (Chart.mk domino ω).IsProperLegal := ⟨hD, hdc, hEcard, hω⟩
  have hch : (Chart.mk domino ω).IsChartOf B := ⟨0, (SkewGluing.translate_zero (D := B)).symm⟩
  have hwords := chart_inner_words hB hχ hch hper hwid hp (le_refl 2) hw hN
  have hcw := closedWord_wordX_wordY hB
  have hV' : (variesSet (span B) p (wordX B) (wordY B)).card ≤ 2 := hV
  obtain ⟨-, hdesc, hHw, -, hHp, -, -⟩ := two_slots_count hcw hp (le_refl 2) hw hN hV'
  have hs1 : ∀ ℓ r, r < p → support (wordX ω.E) (wordY ω.E) ℓ r =
      support (wordX B) (wordY B) ℓ r := by
    intro ℓ r hr
    have := hwords r (by omega)
    rw [innerSel_lt hr, innerSel_lt hr] at this
    cases ℓ <;> simp [support, this.1, this.2]
  have hs2 : ∀ ℓ r, r ≤ w → support (wordX ω.E) (wordY ω.E) ℓ (p + r) =
      support (wordX B) (wordY B) ℓ (2 * p + r) := by
    intro ℓ r hr
    have := hwords (p + r) (by omega)
    rw [innerSel_ge (by omega), innerSel_ge (by omega)] at this
    have e : (2 - 1) * p + (p + r) = 2 * p + r := by omega
    rw [e] at this
    cases ℓ <;> simp [support, this.1, this.2]
  have hconst : ∀ ℓ r, r ≤ w → (ℓ, r) ∉ diagramVariesSet B p →
      support (wordX B) (wordY B) ℓ r = support (wordX B) (wordY B) ℓ (2 * p + r) := by
    intro ℓ r hr hnv
    have hnv' : ¬ Varies (span B) p (wordX B) (wordY B) ℓ r := fun hv =>
      hnv (mem_variesSet.mpr ⟨by omega, hv⟩)
    have := not_varies_iff.mp hnv' r (2 * p + r) (by omega) (by omega)
      (Nat.mod_eq_of_lt (by omega))
      (by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)])
    rw [varies_iff_support] at *
    cases ℓ <;> simp only [word, support] at this ⊢ <;> omega
  have hh : ∀ k, k < p → wordHeight (wordX ω.E) (wordY ω.E) k =
      wordHeight (wordX B) (wordY B) k := by
    intro k hk
    unfold wordHeight
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hwords i (by have := Finset.mem_range.mp hi; omega)
    rw [innerSel_lt (by have := Finset.mem_range.mp hi; omega),
      innerSel_lt (by have := Finset.mem_range.mp hi; omega)] at this
    rw [this.1, this.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [heightB, hh w hw]; exact hHw
  · rw [heightB, hh (p - 1) (by omega)]; exact hHp
  · intro ℓ r hr h
    rw [hs2 ℓ r hr] at h
    rw [hs1 ℓ r (by omega)]
    by_cases hv : (ℓ, r) ∈ diagramVariesSet B p
    · obtain ⟨-, -, h0⟩ := hdesc (ℓ, r) hv
      have h0' : support (wordX B) (wordY B) ℓ (2 * p + r) = 0 := h0
      omega
    · rw [hconst ℓ r hr hv]; exact h

/-- **The conclusion of `prop:admission` carries the two heights and the support inclusion**, for
a connected cell `K` read up to translation. -/
theorem terminalInInitial_of_admits {K : Diagram} {p w : ℕ} (hK : IsConnectedSkew K)
    (hp : 2 ≤ p) (h : AdmitsLegalMark p w K) :
    heightB K w = 1 ∧ heightB K (p - 1) = 1 ∧ TerminalInInitial p w K := by
  obtain ⟨ω, hω, hper, hwid, u, hE⟩ := h
  obtain ⟨h1, h2, h3⟩ := terminalInInitial_of_legal hω hper hwid hp
  have hspan : span K = p + w := by
    have h1 := hω.1.span_eq
    have : (span ω.E : ℤ) = p + w := by rw [h1, hper, hwid]
    have h2 : span ω.E = p + w := by exact_mod_cast this
    rw [hE, span_translate] at h2
    exact h2
  rw [hE] at h1 h2 h3
  rw [heightB_translate hK u (by omega)] at h1
  rw [heightB_translate hK u (by omega)] at h2
  refine ⟨h1, h2, fun ℓ r hr hs => ?_⟩
  have hw1 : ∀ k, k ≤ p + w → wordX (translate u K) k = wordX K k ∧
      wordY (translate u K) k = wordY K k := fun k hk =>
    ⟨wordX_translate hK u (by omega), wordY_translate hK u (by omega)⟩
  have := h3 ℓ r hr
  have e1 := hw1 (p + r) (by omega)
  have e2 := hw1 r (by omega)
  cases ℓ <;> simp only [support, e1.1, e1.2, e2.1, e2.2] at this hs ⊢ <;> exact this hs

/-- **The test of `lem:admit-test` is exact** on a connected cell of span `p + w` with `w < p`: a
legal mark of pitch `p` and width `w` with inner `K` exists iff the two heights are one and the
terminal head support lies in the initial one. -/
theorem admitsLegalMark_iff {K : Diagram} {p w : ℕ} (hK : IsConnectedSkew K) (hp : 2 ≤ p)
    (hw : w < p) (hspan : span K = p + w) :
    AdmitsLegalMark p w K ↔
      heightB K w = 1 ∧ heightB K (p - 1) = 1 ∧ TerminalInInitial p w K :=
  ⟨terminalInInitial_of_admits hK hp, fun ⟨h1, h2, h3⟩ =>
    admitsLegalMark_of_inclusion hK hp hw hspan h1 h2 h3⟩

end SkewRestorationClock.Cell
