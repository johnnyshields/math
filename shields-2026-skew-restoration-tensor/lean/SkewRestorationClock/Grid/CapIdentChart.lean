/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CapIdentChart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeHeadNativeFlags
import SkewRestorationClock.Probes.WindowEndWords
import SkewRestorationClock.Strip.RowOuter
import SkewRestorationClock.Strip.WordsPorts
import SkewRestorationClock.Windows.BordersWinClosing

/-!
# The cap table of `K` is the cap table of the mate's end heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers» (`eq:cap-table`) with
«Whole components and the two end windows» (`lem:windows`): the end windows of the mate are those of `K`.

`capTable_full_of_diagram`: `Ribbon.capTable_of_diagram` with the full head lists (the column `0` and the row `w`
included) at the blocks `0` and `M`, from `Ribbon.endHeads_eq`.  `headLists_ends_of_windowsAgree`: two connected
diagrams of spans `a p + w`, `b p + w` with the end windows of each other have the same head lists at the blocks `0`
and at the last block.  `capIdentification_of_mark`: for a legal mark `ω` of pitch `p` with `span ω.E = p + w` and a
connected `H` of span `M p + w` with `WindowsAgree p ω.E H`, the head lists of `H` at `0` and `M` are the caps
`slotHead cs s t R C 0 1`, `slotHead cs s t R C 1 0` of a base `IsBase cs s t R C`.  No head of the interior of `H` is
used.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Compensation

theorem capTable_full_of_diagram {B : Diagram} (hB : IsConnectedSkew B) {p M w : ℕ} (hp : 2 ≤ p)
    (hM : 2 ≤ M) (hw : w < p) (hN : span B = M * p + w)
    (hV : (diagramVariesSet B p).card ≤ 2) :
    ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C ∧
      headLists (wordX B) (wordY B) p w 0 = slotHead cs s t R C 0 1 ∧
      headLists (wordX B) (wordY B) p w M = slotHead cs s t R C 1 0 := by
  obtain ⟨-, χ, h1, h2, h3, h4, hDM, -, -, -, -, -, -, -, s, t, hph, hs, ht, hset, hports⟩ :=
    prop_two_slots hB hp hM hw hN hV
  have hcw := closedWord_wordX_wordY hB
  have hmix : s ≠ t ∨ ¬ χ.ω.case.IsMixed := by
    obtain ⟨⟨-, -, -, -⟩, -, -, hm, -, -⟩ := MarkedInner.HasPhases.facts h1.2.2.2 hph
    by_cases hc : χ.ω.case.IsMixed
    · exact Or.inl (by have := hm hc; omega)
    · exact Or.inr hc
  have hpb : ∀ j, j ≤ M → j * p + w ≤ span B := fun j hj => by
    have : j * p ≤ M * p := Nat.mul_le_mul_right p hj
    omega
  have hrep : ∀ j, j ≤ M → ∀ r, r ≤ w →
      (r ∉ rowSlots χ.ω.case s t → wordX B (j * p + r) = wordX B r) ∧
      (r ∉ colSlots χ.ω.case s t → wordY B (j * p + r) = wordY B r) := by
    intro j hj r hr
    have hmod : (j * p + r) % p = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have key : ∀ ℓ : Label, (ℓ, r) ∉ portSlots χ.ω.case s t →
        word (wordX B) (wordY B) ℓ (j * p + r) = word (wordX B) (wordY B) ℓ r := by
      intro ℓ hℓ
      have hnv : ¬ Varies (span B) p (wordX B) (wordY B) ℓ r := fun hv => hℓ (by
        rw [← hset]; exact mem_variesSet.mpr ⟨by omega, hv⟩)
      exact not_varies_iff.mp hnv (j * p + r) r (by have := hpb j hj; omega) (by omega) hmod
        (Nat.mod_eq_of_lt (by omega))
    exact ⟨fun h => key .X (by rwa [← mem_rowSlots_iff]), fun h => key .Y (by
      rwa [← mem_colSlots_iff])⟩
  have h0 : PortEquations χ.ω.case (wordX B) (wordY B) p s t 0 0 1 := by
    have := hports 0 (by omega)
    simpa [wordX_zero, wordY_zero] using this
  have hMp : PortEquations χ.ω.case (wordX B) (wordY B) p s t M 1 0 := by
    have := hports M (by omega)
    have e1 := wordX_span h1.1
    have e2 := wordY_span h1.1
    rw [hDM] at e1 e2
    rwa [e1, e2] at this
  obtain ⟨hb, hI, hT⟩ := endHeads_eq (cs := χ.ω.case) (M := M) hs ht hmix
    (fun j hj r hr => hrep j (by rcases hj with rfl | rfl <;> omega) r hr) h0 hMp
  exact ⟨χ.ω.case, s, t, _, _, hb, hI, hT⟩

/-- **Head lists at the end blocks from the end windows.** -/
theorem headLists_ends_of_windowsAgree {K H : Diagram} (hK : IsConnectedSkew K) (hH : IsConnectedSkew H)
    {p w a b : ℕ} (hp : 0 < p) (hw : w < p) (hsK : span K = a * p + w) (hsH : span H = b * p + w)
    (hpK : p ≤ span K) (hpH : p ≤ span H) (hwin : WindowsAgree p K H) :
    headLists (wordX K) (wordY K) p w 0 = headLists (wordX H) (wordY H) p w 0 ∧
      headLists (wordX K) (wordY K) p w a = headLists (wordX H) (wordY H) p w b := by
  obtain ⟨wf, wl⟩ := Probes.endWords_of_windowsAgree hK hH hp hpK hpH hwin
  have hxK := wordX_span hK
  have hyK := wordY_span hK
  have hxH := wordX_span hH
  have hyH := wordY_span hH
  constructor
  · unfold headLists
    refine Prod.ext (Finset.filter_congr fun r hr => ?_) (Finset.filter_congr fun r hr => ?_) <;>
      rw [Finset.mem_range] at hr <;> simp only [zero_mul, zero_add]
    · rcases Nat.eq_zero_or_pos r with rfl | h0
      · rw [wordX_zero, wordX_zero]
      · rw [(wf r h0 (by omega)).1]
    · rcases Nat.eq_zero_or_pos r with rfl | h0
      · rw [wordY_zero, wordY_zero]
      · rw [(wf r h0 (by omega)).2]
  · unfold headLists
    have key : ∀ r, r < w + 1 → (a * p + r = span K - (w - r)) ∧ (b * p + r = span H - (w - r)) := by
      intro r hr; omega
    refine Prod.ext (Finset.filter_congr fun r hr => ?_) (Finset.filter_congr fun r hr => ?_) <;>
      rw [Finset.mem_range] at hr <;> obtain ⟨k1, k2⟩ := key r hr <;> rw [k1, k2]
    · rcases Nat.eq_zero_or_pos (w - r) with h0 | h0
      · simp only [h0, Nat.sub_zero, hxK, hxH]
      · rw [(wl (w - r) h0 (by omega)).1]
    · rcases Nat.eq_zero_or_pos (w - r) with h0 | h0
      · simp only [h0, Nat.sub_zero, hyK, hyH]
      · rw [(wl (w - r) h0 (by omega)).2]

/-- **The cap table of the end heads of the mate from a legal mark with the windows of the mate.** -/
theorem capIdentification_of_mark {ω : MarkedInner} {H : Diagram} {p w M : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hspE : span ω.E = p + w) (hp2 : 2 ≤ p) (hHc : IsConnectedSkew H)
    (hsH : span H = M * p + w) (hM : 1 ≤ M) (hwin : WindowsAgree p ω.E H) :
    ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C ∧
      headLists (wordX H) (wordY H) p w 0 = slotHead cs s t R C 0 1 ∧
      headLists (wordX H) (wordY H) p w M = slotHead cs s t R C 1 0 := by
  have hwid : ω.width = w := by
    have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hp, hspE] at h
    exact_mod_cast (by omega : (ω.width : ℤ) = w)
  have hw : w < p := hwid ▸ width_lt_of_legal hω hp
  have hE : IsConnectedSkew ω.E := hω.1.1
  have hR := rowOuter_connected 2 (by norm_num)
  have hspR := span_rowOuter 2 (by norm_num)
  have hB := hω.isConnectedSkew_compose hR
  have hsB : span (ω.compose (rowOuter 2 (by norm_num))) = 2 * p + w := by
    rw [span_compose_nat hω hp hR, hspR, hwid]
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s0 to ℕ using hs0
  lift t0 to ℕ using ht0
  have hV := card_diagramVariesSet_compose_le hω hp hp2 hph hR
  obtain ⟨cs, s, t, R, C, hb, hI, hT⟩ := capTable_full_of_diagram hB hp2 le_rfl hw hsB hV
  have hBE : WindowsAgree p (ω.compose (rowOuter 2 (by norm_num))) ω.E :=
    windowsAgree_composite_inner (u := 0) hω hR hp (by rw [translate_zero])
  obtain ⟨b1, b2⟩ := headLists_ends_of_windowsAgree hB hE (by omega) hw hsB
    (by rw [hspE]; omega : span ω.E = 1 * p + w) (by omega) (by omega) hBE
  obtain ⟨h1, h2⟩ := headLists_ends_of_windowsAgree hHc hE (by omega) hw hsH
    (by rw [hspE]; omega : span ω.E = 1 * p + w) (by rw [hsH]; nlinarith) (by omega) hwin.symm
  refine ⟨cs, s, t, R, C, hb, ?_, ?_⟩
  · rw [← hI, b1, h1]
  · rw [← hT, b2, h2]

theorem capTable_full_bdd_of_diagram {B : Diagram} (hB : IsConnectedSkew B) {p M w : ℕ} (hp : 2 ≤ p)
    (hM : 2 ≤ M) (hw : w < p) (hN : span B = M * p + w)
    (hV : (diagramVariesSet B p).card ≤ 2) :
    ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C ∧
      headLists (wordX B) (wordY B) p w 0 = slotHead cs s t R C 0 1 ∧
      headLists (wordX B) (wordY B) p w M = slotHead cs s t R C 1 0 ∧
      s < w + 1 ∧ t < w + 1 ∧ (∀ r ∈ R, r < w + 1) ∧ (∀ c ∈ C, c < w + 1) := by
  obtain ⟨-, χ, h1, h2, h3, h4, hDM, -, -, -, -, -, -, -, s, t, hph, hs, ht, hset, hports⟩ :=
    prop_two_slots hB hp hM hw hN hV
  have hcw := closedWord_wordX_wordY hB
  have hmix : s ≠ t ∨ ¬ χ.ω.case.IsMixed := by
    obtain ⟨⟨-, -, -, -⟩, -, -, hm, -, -⟩ := MarkedInner.HasPhases.facts h1.2.2.2 hph
    by_cases hc : χ.ω.case.IsMixed
    · exact Or.inl (by have := hm hc; omega)
    · exact Or.inr hc
  have hpb : ∀ j, j ≤ M → j * p + w ≤ span B := fun j hj => by
    have : j * p ≤ M * p := Nat.mul_le_mul_right p hj
    omega
  have hrep : ∀ j, j ≤ M → ∀ r, r ≤ w →
      (r ∉ rowSlots χ.ω.case s t → wordX B (j * p + r) = wordX B r) ∧
      (r ∉ colSlots χ.ω.case s t → wordY B (j * p + r) = wordY B r) := by
    intro j hj r hr
    have hmod : (j * p + r) % p = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have key : ∀ ℓ : Label, (ℓ, r) ∉ portSlots χ.ω.case s t →
        word (wordX B) (wordY B) ℓ (j * p + r) = word (wordX B) (wordY B) ℓ r := by
      intro ℓ hℓ
      have hnv : ¬ Varies (span B) p (wordX B) (wordY B) ℓ r := fun hv => hℓ (by
        rw [← hset]; exact mem_variesSet.mpr ⟨by omega, hv⟩)
      exact not_varies_iff.mp hnv (j * p + r) r (by have := hpb j hj; omega) (by omega) hmod
        (Nat.mod_eq_of_lt (by omega))
    exact ⟨fun h => key .X (by rwa [← mem_rowSlots_iff]), fun h => key .Y (by
      rwa [← mem_colSlots_iff])⟩
  have h0 : PortEquations χ.ω.case (wordX B) (wordY B) p s t 0 0 1 := by
    have := hports 0 (by omega)
    simpa [wordX_zero, wordY_zero] using this
  have hMp : PortEquations χ.ω.case (wordX B) (wordY B) p s t M 1 0 := by
    have := hports M (by omega)
    have e1 := wordX_span h1.1
    have e2 := wordY_span h1.1
    rw [hDM] at e1 e2
    rwa [e1, e2] at this
  obtain ⟨hb, hI, hT⟩ := endHeads_eq (cs := χ.ω.case) (M := M) hs ht hmix
    (fun j hj r hr => hrep j (by rcases hj with rfl | rfl <;> omega) r hr) h0 hMp
  refine ⟨χ.ω.case, s, t, _, _, hb, hI, hT, by omega, by omega, ?_, ?_⟩
  · intro r hr
    unfold slotHead at hr
    simp only [Finset.mem_union, Finset.mem_filter] at hr
    rcases hr with ⟨h, -⟩ | ⟨h, -⟩
    · simp only [headLists, Finset.mem_filter, Finset.mem_range] at h; exact h.1
    · have := rowSlots_le hs ht h; omega
  · intro r hr
    unfold slotHead at hr
    simp only [Finset.mem_union, Finset.mem_filter] at hr
    rcases hr with ⟨h, -⟩ | ⟨h, -⟩
    · simp only [headLists, Finset.mem_filter, Finset.mem_range] at h; exact h.1
    · have := colSlots_le hs ht h; omega

/-- **The cap table of the end heads of the mate from a legal mark with the windows of the mate.** -/
theorem capIdentification_of_mark_bdd {ω : MarkedInner} {H : Diagram} {p w M : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hspE : span ω.E = p + w) (hp2 : 2 ≤ p) (hHc : IsConnectedSkew H)
    (hsH : span H = M * p + w) (hM : 1 ≤ M) (hwin : WindowsAgree p ω.E H) :
    ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C ∧
      headLists (wordX H) (wordY H) p w 0 = slotHead cs s t R C 0 1 ∧
      headLists (wordX H) (wordY H) p w M = slotHead cs s t R C 1 0 ∧
      s < w + 1 ∧ t < w + 1 ∧ (∀ r ∈ R, r < w + 1) ∧ (∀ c ∈ C, c < w + 1) := by
  have hwid : ω.width = w := by
    have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hp, hspE] at h
    exact_mod_cast (by omega : (ω.width : ℤ) = w)
  have hw : w < p := hwid ▸ width_lt_of_legal hω hp
  have hE : IsConnectedSkew ω.E := hω.1.1
  have hR := rowOuter_connected 2 (by norm_num)
  have hspR := span_rowOuter 2 (by norm_num)
  have hB := hω.isConnectedSkew_compose hR
  have hsB : span (ω.compose (rowOuter 2 (by norm_num))) = 2 * p + w := by
    rw [span_compose_nat hω hp hR, hspR, hwid]
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s0 to ℕ using hs0
  lift t0 to ℕ using ht0
  have hV := card_diagramVariesSet_compose_le hω hp hp2 hph hR
  obtain ⟨cs, s, t, R, C, hb, hI, hT, h1b, h2b, h3b, h4b⟩ := capTable_full_bdd_of_diagram hB hp2 le_rfl hw hsB hV
  have hBE : WindowsAgree p (ω.compose (rowOuter 2 (by norm_num))) ω.E :=
    windowsAgree_composite_inner (u := 0) hω hR hp (by rw [translate_zero])
  obtain ⟨b1, b2⟩ := headLists_ends_of_windowsAgree hB hE (by omega) hw hsB
    (by rw [hspE]; omega : span ω.E = 1 * p + w) (by omega) (by omega) hBE
  obtain ⟨h1, h2⟩ := headLists_ends_of_windowsAgree hHc hE (by omega) hw hsH
    (by rw [hspE]; omega : span ω.E = 1 * p + w) (by rw [hsH]; nlinarith) (by omega) hwin.symm
  refine ⟨cs, s, t, R, C, hb, ?_, ?_, h1b, h2b, h3b, h4b⟩
  · rw [← hI, b1, h1]
  · rw [← hT, b2, h2]

end SkewRestorationClock.Grid
