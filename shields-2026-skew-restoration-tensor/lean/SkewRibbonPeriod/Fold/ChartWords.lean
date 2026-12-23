-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Fold/ChartWords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Fold/ChartWords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Fold/ChartWords.lean (dependency closure of the cell admission)
import SkewGluing.Coding
import SkewGluing.OrdinaryDrift
import SkewRibbonPeriod.Fold.GenericBits

/-!
# Generic bits of the boundary words of a chart

Formalizes `shields-2026-skew-ribbon-period.tex`, "A fold from one original line chart"
(`sec:fold`, `thm:fold`), the generic bits `A⁰`, `B⁰` of the synchronized words.

For a proper legal chart `χ` of period `p = A g` and width `c < g` of a diagram `F` of span
`L g + c` whose boundary words are `g`-periodic on the interior `c < k < L g`, each word follows
one function of the residue modulo `g` at every position that is not an exceptional residue of the
coding table (`SkewGluing.holesA`, `SkewGluing.holesB`).  `exists_generic_words` is the statement;
`generic_words_translate` moves the words between `F` and the parent of `χ`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

variable {χ : Chart} {F : Diagram}

/-- The words of `F`, a translate of the parent of `χ`, are those of the parent. -/
theorem wordA_of_chartOf (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) {n : ℕ} (h1 : 1 ≤ n)
    (h2 : n < span χ.parent) : wordA F (n : ℤ) = wordA χ.parent (n : ℤ) := by
  obtain ⟨t0, ht0⟩ := hF
  have hP : IsConnectedSkew χ.parent := hχ.2.2.2.isConnectedSkew_compose hχ.1
  rw [ht0]
  exact wordA_translate hP t0 (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem wordB_of_chartOf (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) {n : ℕ} (h1 : 1 ≤ n)
    (h2 : n < span χ.parent) : wordB F (n : ℤ) = wordB χ.parent (n : ℤ) := by
  obtain ⟨t0, ht0⟩ := hF
  have hP : IsConnectedSkew χ.parent := hχ.2.2.2.isConnectedSkew_compose hχ.1
  rw [ht0]
  exact wordB_translate hP t0 (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem span_parent_eq_of_chartOf (hF : χ.IsChartOf F) : span F = span χ.parent := by
  obtain ⟨t0, ht0⟩ := hF
  rw [ht0]; exact span_translate _

/-- A word that is periodic of period `p` except at a set of residues, in the `PeriodExcept` form
over `ℤ`, in the form over `ℕ` consumed by `exists_generic_bits`. -/
theorem periodExcept_nat {W : ℤ → ℤ} {N p : ℕ} {S : Finset ℤ}
    (h : PeriodWords.PeriodExcept (N - 1) p S W) :
    ∀ x : ℕ, 1 ≤ x → x + p < N → ¬ (((x % p : ℕ) : ℤ) ∈ S) → W ((x + p : ℕ) : ℤ) = W (x : ℤ) := by
  intro x h1 h2 h3
  have := h (x : ℤ) (by rw [Finset.mem_Icc]; push_cast; omega)
    (by rw [← Int.natCast_mod]; exact h3)
  push_cast
  exact this.symm

variable {s t : ℤ} {g A c L : ℕ}

/-- **Generic bits.**  The words of `F` follow one function of the residue modulo `g` off the
exceptional residues of the coding table. -/
theorem exists_generic_words (hχ : χ.IsProperLegal) (hW : χ.ω.W.Nonempty) (hF : χ.IsChartOf F)
    (hph : χ.ω.IsPhases s t) (hper : χ.ω.period = ((A * g : ℕ) : ℤ)) (hA : 2 ≤ A) (hg : 0 < g)
    (hcg : c < g) (hL : 2 * A ≤ L) (hN : span F = L * g + c)
    (hgA : GPeriodicOn (fun k => wordA F (k : ℤ)) g c L)
    (hgB : GPeriodicOn (fun k => wordB F (k : ℤ)) g c L) :
    ∃ VA VB : ℕ → ℤ,
      (∀ x : ℕ, 1 ≤ x → x < span F → ¬ (((x % (A * g) : ℕ) : ℤ) ∈ holesA χ.ω.case s t) →
        wordA F (x : ℤ) = VA (x % g)) ∧
      (∀ x : ℕ, 1 ≤ x → x < span F → ¬ (((x % (A * g) : ℕ) : ℤ) ∈ holesB χ.ω.case s t) →
        wordB F (x : ℤ) = VB (x % g)) := by
  have hl : MarkedInner.IsLegalNonempty χ.ω := ⟨hχ.2.2.2, hW⟩
  have hpt : χ.ω.period.toNat = A * g := by rw [hper]; exact Int.toNat_natCast _
  have hspF := span_parent_eq_of_chartOf hF
  obtain ⟨cA, cB⟩ := MarkedInner.IsLegalNonempty.gluing_coding_periodic hl hχ.1 hph
  rw [hpt] at cA cB
  have pA := periodExcept_nat cA
  have pB := periodExcept_nat cB
  have hspF' : span (χ.ω.compose χ.D) = span F := hspF.symm
  have hsp : span χ.parent = L * g + c := hspF.symm.trans hN
  rw [hspF'] at pA pB
  have hperA : ∀ x : ℕ, 1 ≤ x → x + A * g < span F →
      ¬ (((x % (A * g) : ℕ) : ℤ) ∈ holesA χ.ω.case s t) →
      wordA F ((x + A * g : ℕ) : ℤ) = wordA F (x : ℤ) := by
    intro x h1 h2 h3
    rw [hN] at h2
    rw [wordA_of_chartOf hχ hF (by omega) (by omega), wordA_of_chartOf hχ hF h1 (by omega)]
    exact pA x h1 (by omega) h3
  have hperB : ∀ x : ℕ, 1 ≤ x → x + A * g < span F →
      ¬ (((x % (A * g) : ℕ) : ℤ) ∈ holesB χ.ω.case s t) →
      wordB F ((x + A * g : ℕ) : ℤ) = wordB F (x : ℤ) := by
    intro x h1 h2 h3
    rw [hN] at h2
    rw [wordB_of_chartOf hχ hF (by omega) (by omega), wordB_of_chartOf hχ hF h1 (by omega)]
    exact pB x h1 (by omega) h3
  obtain ⟨VA, hVA⟩ := exists_generic_bits (W := fun k => wordA F (k : ℤ)) (g := g) (c := c)
    (L := L) (H := fun r => (r : ℤ) ∈ holesA χ.ω.case s t) hg hA hcg hL hN hperA hgA
  obtain ⟨VB, hVB⟩ := exists_generic_bits (W := fun k => wordB F (k : ℤ)) (g := g) (c := c)
    (L := L) (H := fun r => (r : ℤ) ∈ holesB χ.ω.case s t) hg hA hcg hL hN hperB hgB
  exact ⟨VA, VB, fun x h1 h2 h3 => hVA x h1 h2 h3, fun x h1 h2 h3 => hVB x h1 h2 h3⟩

end SkewRibbonPeriod
