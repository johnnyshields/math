-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Two/EmptyChartWords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Two/EmptyChartWords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Two/EmptyChartWords.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.CoprimeCutsLine
import SkewRibbonPeriod.Empty.SeamWords
import SkewRibbonPeriod.Empty.SeamRibbon

/-!
# The words of a ribbon with a line empty chart

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:mark-pair`): "These are proper, of coprime periods, and of strict area
`L < n`.  The fresh-minimum/line-fiber argument in `lem:empty-seams` makes both natives lines in the
same orientation."

* `ribbon_chart_empty_w`: `ribbon_chart_empty` with the empty mark `W = ∅` recorded.
* `words_of_empty_chart`: off the multiples of the period, the word of a ribbon with an empty chart
  is the word of the native.
* `cuts_of_row_chart`, `cuts_of_column_chart`: with a row native, the cut set of the ribbon of a
  cut set lies in the multiples of the period; with a column native it contains every other
  position.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

/-- A ribbon of span `M B` whose word is `B`-periodic off the multiples of `B` carries a proper
legal empty chart of period `B`. -/
theorem ribbon_chart_empty_w {R : Diagram} (hR : IsConnectedSkew R) (hI : interior R = ∅)
    {B M : ℕ} (hM : 2 ≤ M) (hB : 2 ≤ B) (hspan : span R = M * B)
    (hper : ∀ j : ℕ, 1 ≤ j → j + B < span R → j % B ≠ 0 →
      wordA R ((j + B : ℕ) : ℤ) = wordA R j) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf R ∧ χ.period = (B : ℤ) ∧ χ.ω.W = ∅ := by
  set G : ℕ → ℤ := fun x => wordA R x with hG
  set G0 : ℕ → ℤ := fun x => if x = 0 then 0 else G x with hG0
  have hB0 : 0 < B := by omega
  have pm := periodic_mod (G := G) hB0 (L := span R) hper
  have hew : OrdinaryFold.EmptyWords G G G0 G0 (span R) B M := by
    refine ⟨hspan, hM, hB, wordData_ribbon hR, fun x h1 h2 h0 => ?_, fun x h1 h2 h0 => ?_, rfl,
      rfl, heightWord_self _ _, heightWord_self _ _⟩ <;>
    · simp only [hG0, h0, ite_false]; exact pm x h1 h2 h0
  exact hew.exists_root hR rfl (fun _ _ _ => rfl)
    (fun x h1 h2 => (words_eq_of_ribbon hR hI (k := (x : ℤ)) (by exact_mod_cast h1)
      (by exact_mod_cast h2)).symm)

/-- **Off the multiples of the period, the word of a ribbon with an empty chart is the word of
the native.** -/
theorem words_of_empty_chart {χ : Chart} {F : Diagram} (hχ : χ.IsProperLegal)
    (hF : χ.IsChartOf F) (hW : χ.ω.W = ∅) {x : ℕ} (h1 : 1 ≤ x) (h2 : x < span F)
    (h0 : x % χ.ω.period.toNat ≠ 0) :
    wordA F (x : ℤ) = wordA χ.ω.E ((x % χ.ω.period.toNat : ℕ) : ℤ) := by
  have hle : χ.ω.IsLegalEmpty := ⟨hχ.2.2.2, hW⟩
  have hsp := span_parent_eq_of_chartOf hF
  rw [wordA_of_chartOf hχ hF h1 (by omega)]
  exact wordA_compose_empty_off hle hχ.1 h1 (by rw [hsp] at h2; exact h2) h0

/-- With a row native of period `A`, a ribbon whose word is the indicator of `C` has no cut
off the multiples of `A`. -/
theorem cuts_of_row_chart {χ : Chart} {L : ℕ} {C : Finset ℕ} (hL : 0 < L)
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf (cutRibbon L C)) (hW : χ.ω.W = ∅)
    (hrow : IsRowDiagram χ.ω.E) {x : ℕ} (h1 : 1 ≤ x) (h2 : x < L)
    (h0 : x % χ.ω.period.toNat ≠ 0) : x ∉ C := by
  have hle : χ.ω.IsLegalEmpty := ⟨hχ.2.2.2, hW⟩
  have hE : IsConnectedSkew χ.ω.E := hχ.2.2.2.1.1
  have e := words_of_empty_chart hχ hF hW h1 (by rw [span_cutRibbon hL]; exact h2) h0
  rw [wordA_cutRibbon hL h1 h2] at e
  have hm := Nat.mod_lt x (period_toNat_pos_of_empty hle)
  have hr := (words_row hE hrow (k := ((x % χ.ω.period.toNat : ℕ) : ℤ))
    (by have := Nat.pos_of_ne_zero h0; exact_mod_cast this)
    (by rw [span_E_of_isLegalEmpty hle]; exact_mod_cast hm)).1
  rw [hr] at e
  intro hx
  simp [cutWord, hx] at e

/-- With a column native of period `A`, the cut set contains every position that is not a
multiple of `A`. -/
theorem cuts_of_column_chart {χ : Chart} {L : ℕ} {C : Finset ℕ} (hL : 0 < L)
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf (cutRibbon L C)) (hW : χ.ω.W = ∅)
    (hcol : IsColumnDiagram χ.ω.E) {x : ℕ} (h1 : 1 ≤ x) (h2 : x < L)
    (h0 : x % χ.ω.period.toNat ≠ 0) : x ∈ C := by
  have hle : χ.ω.IsLegalEmpty := ⟨hχ.2.2.2, hW⟩
  have hE : IsConnectedSkew χ.ω.E := hχ.2.2.2.1.1
  have e := words_of_empty_chart hχ hF hW h1 (by rw [span_cutRibbon hL]; exact h2) h0
  rw [wordA_cutRibbon hL h1 h2] at e
  have hm := Nat.mod_lt x (period_toNat_pos_of_empty hle)
  have hr := (words_column hE hcol (k := ((x % χ.ω.period.toNat : ℕ) : ℤ))
    (by have := Nat.pos_of_ne_zero h0; exact_mod_cast this)
    (by rw [span_E_of_isLegalEmpty hle]; exact_mod_cast hm)).1
  rw [hr] at e
  by_contra hx
  simp [cutWord, hx] at e

end SkewRibbonPeriod
