/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/CoveredWords.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Probes.EndCuts
import SkewRestorationClock.Words.AdmitConverse

/-!
# Covered private windows from a matched component

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and «Calibration on the pitch grid» (`lem:private-return`, "the covered words were
already known").

* `winSel_eq_of_words`: the equality of window selections of two boards (`hsel` of
  `Grid.lem_private_return`) is the equality of the words of the two diagrams on the window; this is
  the converse of `Grid.words_eq_of_boardWords`.  The content of `hsel` for a whole large interval is
  therefore that the words of the mate on `[a p, a p + l p + w]` are those of the matched component.
* `privateWindowWords_of_component`: a matched component `Y` of span `l p + w`, `l ≥ 2`, with at most
  two varying labeled residues, carries on every private window the words of the inner `E` of its
  chart (`Words.prop_two_slots`: the inner word is the word of `Y` on `[0, p - 1]`, and the private
  residues do not vary).
* `covered_of_component`: if the private words of the mate inside the whole large interval are those
  of the component, the covered windows carry the words of `E`.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words

/-- **Equal words on a window give equal window selections.** -/
theorem winSel_eq_of_words {m : ℕ} {A B : Diagram} {CA IA CB IB : Finset (Fin (m + 1))}
    (hA : BoardWords A CA IA) (hB : BoardWords B CB IB) {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hwords : ∀ y ≤ w, wordY A (a + y) = wordY B (a + y) ∧ wordX A (a + y) = wordX B (a + y))
    (ha : 0 < a) (hs : a + w < m) :
    winSel a w hw CA = winSel a w hw CB ∧ winSel a w hw IA = winSel a w hw IB := by
  have key : ∀ y : Fin (w + 1), ((winEmb a w hw y : Fin (m + 1)) : ℕ) = a + y := fun y => rfl
  have n0 : ∀ y : Fin (w + 1), winEmb a w hw y ≠ 0 := fun y h => by
    have := congrArg Fin.val h; rw [key] at this; simp at this; omega
  have nl : ∀ y : Fin (w + 1), winEmb a w hw y ≠ Fin.last m := fun y h => by
    have := congrArg Fin.val h; rw [key] at this; simp at this; have := y.2; omega
  constructor
  · ext y
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hA.1, hB.1, key]
    simp only [n0 y, ne_eq, not_false_eq_true, and_true]
    rw [(hwords y (by have := y.2; omega)).1]
  · ext y
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hA.2, hB.2, key]
    simp only [nl y, ne_eq, not_false_eq_true, and_true]
    rw [(hwords y (by have := y.2; omega)).2]

/-- **The private windows of a matched component carry the words of the inner of its chart.** -/
theorem privateWindowWords_of_component {Y : Diagram} {p w l : ℕ} (hY : IsConnectedSkew Y)
    (hp : 2 ≤ p) (hl : 2 ≤ l) (hw : w < p) (hN : span Y = l * p + w)
    (hV : (diagramVariesSet Y p).card ≤ 2) :
    ∃ E : Diagram, ∀ i < l, PrivateWindowWords Y E p w i := by
  obtain ⟨-, χ, -, -, -, -, -, -, -, -, -, -, -, hwords, hphase⟩ := prop_two_slots hY hp hl hw hN hV
  obtain ⟨⟨-, hvar, -, -⟩, -⟩ := prop_two_slots hY hp hl hw hN hV
  refine ⟨χ.ω.E, fun i hi r hr1 hr2 => ?_⟩
  have hnv : ¬ Varies (span Y) p (wordX Y) (wordY Y) Label.X r ∧
      ¬ Varies (span Y) p (wordX Y) (wordY Y) Label.Y r := by
    constructor <;> intro hv <;> have := hvar (_, r) (mem_variesSet.mpr ⟨hr2, hv⟩) <;> simp at this <;>
      omega
  have hpos : i * p + r ≤ span Y := by
    have := Nat.mul_le_mul_right p (show i + 1 ≤ l by omega)
    rw [Nat.add_mul] at this
    omega
  have hr : r ≤ span Y := by omega
  have e := hwords r (by omega)
  rw [innerSel_lt hr2, innerSel_lt hr2] at e
  have hX := not_varies_iff.mp hnv.1
  have hY' := not_varies_iff.mp hnv.2
  have hm1 : (i * p + r) % p = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr2]
  have hm2 : r % p = r := Nat.mod_eq_of_lt hr2
  refine ⟨?_, ?_⟩
  · rw [e.1]
    exact hX _ _ hpos hr hm1 hm2
  · rw [e.2]
    exact hY' _ _ hpos hr hm1 hm2

/-- **The covered windows from a matched component.**  If the private words of `H` on the windows
`a, …, a + l - 1` are those of the component `Y` on its windows `0, …, l - 1`, then they are the
words of the inner `E` of the chart of `Y`. -/
theorem covered_of_component {H Y E : Diagram} {p w a l : ℕ}
    (hY : ∀ i < l, PrivateWindowWords Y E p w i)
    (hcomp : ∀ i < l, ∀ r, w < r → r < p →
      wordX H ((a + i) * p + r) = wordX Y (i * p + r) ∧
        wordY H ((a + i) * p + r) = wordY Y (i * p + r)) :
    ∀ i, a ≤ i → i < a + l → PrivateWindowWords H E p w i := by
  intro i h1 h2 r hr1 hr2
  obtain ⟨j, rfl⟩ : ∃ j, i = a + j := ⟨i - a, by omega⟩
  have := hcomp j (by omega) r hr1 hr2
  have h3 := hY j (by omega) r hr1 hr2
  exact ⟨this.1.trans h3.1, this.2.trans h3.2⟩

/-- **The private windows of a matched component carry the words of `K`** when the first window of
the component carries them (the inner is the single literal diagram `K` of `lem:windows`). -/
theorem privateWindowWords_of_matched {Y K : Diagram} {p w l : ℕ} (hY : IsConnectedSkew Y)
    (hp : 2 ≤ p) (hl : 2 ≤ l) (hw : w < p) (hN : span Y = l * p + w)
    (hV : (diagramVariesSet Y p).card ≤ 2)
    (hK : ∀ r, w < r → r < p → wordX K r = wordX Y r ∧ wordY K r = wordY Y r) :
    ∀ i < l, PrivateWindowWords Y K p w i := by
  obtain ⟨E, hE⟩ := privateWindowWords_of_component hY hp hl hw hN hV
  intro i hi r hr1 hr2
  have h0 := hE 0 (by omega) r hr1 hr2
  have h1 := hE i hi r hr1 hr2
  simp only [zero_mul, zero_add] at h0
  obtain ⟨k1, k2⟩ := hK r hr1 hr2
  exact ⟨h1.1.trans (h0.1.symm.trans k1.symm), h1.2.trans (h0.2.symm.trans k2.symm)⟩

end SkewRestorationClock.Grid

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock

/-- **The layout inputs with the covered windows given as words.**  As `NonribbonLayout`, with the
covered windows stated directly (`Grid.covered_of_component` and
`Grid.privateWindowWords_of_matched` produce them from matched components; `Grid.coveredWindowWords`
from a trial board). -/
def NonribbonLayoutW : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F →
        ∃ (K : Diagram) (large : ℕ → ℕ → Prop),
          (∀ a l, large a l → ∀ i, a ≤ i → i < a + l →
            Grid.PrivateWindowWords H K p χ.ω.width i) ∧
          (∀ i < span χ.D, (∀ a l, large a l → ¬ (a ≤ i ∧ i < a + l)) →
            (i = 0 ∨ ¬ ∀ a l, large a l → ¬ (a ≤ i - 1 ∧ i - 1 < a + l)) →
            Grid.PrivateWindowWords H K p χ.ω.width i) ∧
          ∀ {m : ℕ} (PH : Profile m) (v : ℤ × ℤ), H = translate v PH.cells →
            ∀ i, i + 1 < span χ.D → (∀ a l, large a l → ¬ (a ≤ i ∧ i < a + l)) →
              (∀ a l, large a l → ¬ (a ≤ i + 1 ∧ i + 1 < a + l)) →
              Grid.RunChain PH H v p χ.ω.width i

/-- **`NonribbonRuns` from the layout inputs with covered words.** -/
theorem nonribbonRuns_of_layoutW (h : NonribbonLayoutW) : NonribbonRuns := by
  intro n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨K, large, hcov, hstart, hrun⟩ := h n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨m, PH, v, hHeq⟩ := hH.exists_profile
  refine ⟨K, fun i => ∀ a l, large a l → ¬ (a ≤ i ∧ i < a + l), ?_, hstart, ?_⟩
  · intro i hi hnf
    push Not at hnf
    obtain ⟨a, l, hl, h1, h2⟩ := hnf
    exact hcov a l hl i h1 h2
  · intro i hi hf1 hf2 r hr1 hr2
    exact Grid.words_of_runChain (hrun PH v hHeq i hi hf1 hf2) r hr1 hr2

end SkewRestorationClock.Ribbon
