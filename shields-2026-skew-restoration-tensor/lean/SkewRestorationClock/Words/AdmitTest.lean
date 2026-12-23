/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/AdmitTest.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Words.AdmitWord

/-!
# A legal mark on the inner from the support inclusion

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:admit-test`, second paragraph: "The two head populations differ by two.  On a
new interval of span `2p + w` put these end heads, the actual private interval twice, and in the
middle head switch off either one of the two descending labels from the initial head. [...]
`prop:two-slots` gives a legal mark whose inner is precisely `K`").

`admit_test`: let `K` be a connected skew diagram of span `p + w`, `0 < w < p`, with
`H_K(w) = H_K(p - 1) = 1` and with the terminal head support contained in the initial head
support (`support ℓ (p + r) = 1 → support ℓ r = 1` for `r ≤ w`).  Then `K` is the inner of a legal
mark of pitch `p` and width `w`, up to translation.  The inclusion hypothesis is the conclusion
of the analytic half of `lem:admit-test` ("the actual terminal support pair is contained in the
initial pair") and the two heights are those of the private singletons of `K`.

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

/-- The varying labeled residues depend only on the words on `[0, N]`. -/
theorem variesSet_congr {N p : ℕ} {X Y X' Y' : ℕ → ℤ}
    (hX : ∀ k, k ≤ N → X k = X' k) (hY : ∀ k, k ≤ N → Y k = Y' k) :
    variesSet N p X Y = variesSet N p X' Y' := by
  ext ⟨ℓ, r⟩
  rw [mem_variesSet, mem_variesSet]
  refine and_congr_right fun _ => ?_
  unfold Varies
  refine exists_congr fun i => and_congr_right fun hi => exists_congr fun j =>
    and_congr_right fun hj => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  cases ℓ <;> simp only [word, hX i (by omega), hX j (by omega), hY i (by omega),
    hY j (by omega)]

variable {p w : ℕ}

/-- **`lem:admit-test`, construction.** -/
theorem admit_test {K : Diagram} (hK : IsConnectedSkew K) (hp : 2 ≤ p) (hw : w < p)
    (hspan : span K = p + w) (hHw : heightB K w = 1)
    (hHp : heightB K (p - 1) = 1)
    (hincl : ∀ ℓ r, r ≤ w → support (wordX K) (wordY K) ℓ (p + r) = 1 →
      support (wordX K) (wordY K) ℓ r = 1) :
    ∃ ω : MarkedInner, ω.IsLegal ∧ ω.period = p ∧ ω.width = w ∧
      ∃ u, ω.E = translate u K := by
  have hcw : ClosedWord (p + w) (wordX K) (wordY K) := hspan ▸ closedWord_wordX_wordY hK
  have hcard := slotSet_card hcw hw hHw hHp hincl
  obtain ⟨a1, a2, hne, hS⟩ := Finset.card_eq_two.mp hcard
  have ha1 : a1 ∈ slotSet p w (wordX K) (wordY K) := by rw [hS]; simp
  have haux := closedWord_aux hcw hw (by omega) hHp ha1
  obtain ⟨B, hB, hspB, hwordsB, -⟩ := exists_connectedSkew_of_closedWord haux
  have hN : span B = 2 * p + w := hspB
  have hvar : diagramVariesSet B p = slotSet p w (wordX K) (wordY K) := by
    unfold diagramVariesSet
    rw [hspB, variesSet_congr (fun k hk => (hwordsB k hk).1) (fun k hk => (hwordsB k hk).2)]
    exact variesSet_aux hcw hw (by omega) hincl ha1
  have hV : (diagramVariesSet B p).card ≤ 2 := by rw [hvar, hcard]
  obtain ⟨-, χ, h1, h2, h3, h4, f1, f2, -, -, -, -, -, hwords, -⟩ :=
    prop_two_slots hB hp (le_refl 2) hw hN hV
  have hEw : ∀ k, k ≤ p + w → wordX χ.ω.E k = wordX K k ∧ wordY χ.ω.E k = wordY K k := by
    intro k hk
    obtain ⟨e1, e2⟩ := hwords k hk
    rw [e1, e2]
    by_cases hkp : k < p
    · rw [innerSel_lt hkp, innerSel_lt hkp, (hwordsB k (by omega)).1, (hwordsB k (by omega)).2,
        auxX_first hkp, auxY_first hkp]
      exact ⟨rfl, rfl⟩
    · have e : (2 - 1) * p + k = p + k := by omega
      rw [innerSel_ge (by omega), innerSel_ge (by omega), e,
        (hwordsB (p + k) (by omega)).1, (hwordsB (p + k) (by omega)).2,
        auxX_last (by omega) (by omega), auxY_last (by omega) (by omega),
        show p + k - p = k by omega]
      exact ⟨rfl, rfl⟩
  have hEc : IsConnectedSkew χ.ω.E := h1.2.2.2.1.1
  obtain ⟨v, hv⟩ := eq_translate_of_bits hK hEc (by rw [hspan, f2])
    (fun k hk1 hk => by
      have := (hEw k (by omega)).2
      rw [wordY_internal hk1 (by omega), wordY_internal hk1 (by omega)] at this
      exact this.symm)
    (fun k hk1 hk => by
      have := (hEw k (by omega)).1
      rw [wordX_internal hk1 (by omega), wordX_internal hk1 (by omega)] at this
      exact this.symm)
  exact ⟨χ.ω, h1.2.2.2, h3, h4, v, hv⟩

/-! ## Non-vacuity

The inner of the chart figure (span `5 = 3 + 2`) satisfies the hypotheses. -/

example : ∃ ω : MarkedInner, ω.IsLegal ∧ ω.period = 3 ∧ ω.width = 2 ∧
    ∃ u, ω.E = translate u chartFigureInner.E := by
  have hK : IsConnectedSkew chartFigureInner.E := by decide +kernel
  have hs : span chartFigureInner.E = 3 + 2 := by decide +kernel
  have h1 : heightB chartFigureInner.E 2 = 1 := by decide +kernel
  have h2 : heightB chartFigureInner.E (3 - 1) = 1 := by decide +kernel
  have h3 : ∀ ℓ r, r ≤ 2 → support (wordX chartFigureInner.E) (wordY chartFigureInner.E) ℓ
      (3 + r) = 1 → support (wordX chartFigureInner.E) (wordY chartFigureInner.E) ℓ r = 1 := by
    decide +kernel
  exact admit_test (p := 3) (w := 2) hK (by norm_num) (by norm_num) hs h1 h2 h3

end SkewRestorationClock.Words
