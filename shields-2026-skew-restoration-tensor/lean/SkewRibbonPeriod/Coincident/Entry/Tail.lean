-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/Tail.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/Tail.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/Tail.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Fold.FoldChart
import SkewRibbonPeriod.Fold.Cycles

/-!
# From synchronized words to the forbidden finer chart

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`), the end of its proof: once the boundary words of the
coincident source `S` are `A g`-periodic (the original `A`-periodic slot word) and invariant under
the shift by `B g` (the literal marked slots and private records of period `B` in band indices),
coprimality of `A` and `B` makes them `g`-periodic, and the fold constructs a proper legal chart
of the same source of score `(u, g + u)`, which contradicts the held minimum `(u, A g + u)`.

`words_gPeriodic` is the synchronization of the two periods in either ordering of `A`, `B`; it is
`lem:cycles` with the period `P` the larger of `A g`, `B g`.  `coincident_tail` is the
contradiction, with `b = 0`, `c = u` in `fold_chart`.

**Differs from the paper's route.**  The paper synchronizes the marked slots by the cyclic
residue argument of its arithmetic step and the private records separately; here the words
themselves, marked and private positions together, are synchronized by `lem:cycles`, since both
the original periodicity and the shift equality are statements about the same words.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- Two periods `A g` and `B g` of a word on the interior `c < k < L g`, with `A`, `B` coprime and
`2 max(A, B) ≤ L`, give the period `g`. -/
theorem gPeriodicOn_of_two_periods {α : Type*} [PartialOrder α] {W : ℕ → α} {g A B c L : ℕ}
    (hA : 2 ≤ A) (hB : 2 ≤ B) (hco : Nat.Coprime A B) (hc : c + 1 ≤ g)
    (hLA : 2 * A ≤ L) (hLB : 2 * B ≤ L)
    (hpA : ∀ k, c < k → k + A * g < L * g → W (k + A * g) = W k)
    (hpB : ∀ k, c < k → k + B * g < L * g → W (k + B * g) = W k) :
    ∀ k, c < k → k + g < L * g → W (k + g) = W k := by
  have hg : 1 ≤ g := by omega
  have hne : A ≠ B := by
    rintro rfl
    have := Nat.coprime_self A
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hgcd : Nat.gcd (B * g) (A * g) = g := by
      rw [Nat.gcd_mul_right, Nat.coprime_comm.mp hco, one_mul]
    refine gPeriodicOn_of_cycles (A := B) (q := A * g) hLB (by omega) ?_ hc hgcd hpB
      (Or.inl fun k hk1 hk2 => le_of_eq (hpA k hk1 hk2))
    nlinarith
  · have hgcd : Nat.gcd (A * g) (B * g) = g := by
      rw [Nat.gcd_mul_right, hco, one_mul]
    refine gPeriodicOn_of_cycles (A := A) (q := B * g) hLA (by omega) ?_ hc hgcd hpA
      (Or.inl fun k hk1 hk2 => le_of_eq (hpB k hk1 hk2))
    nlinarith

variable {F : Diagram} {χ : Chart} {g A B c L u m : ℕ}

/-- **The forbidden finer chart.**  A source-minimal chart `χ` of `F` of period `A g`, width
`u` (`0 < u < g`) and outer of `m ≥ 2` cells, with `L = m A`, cannot have both boundary words of
`F` invariant under the shifts by `A g` and by `B g`, for coprime `A`, `B ≥ 2` with
`2 B ≤ L`, on the interior `u < k < L g`. -/
theorem coincident_tail (hmin : χ.IsSourceMinimal F)
    (hper : χ.ω.period = ((A * g : ℕ) : ℤ)) (hwid : χ.ω.width = u)
    (hu : 0 < u) (hug : u < g) (hm : span χ.D = m) (hm2 : 2 ≤ m) (hL : L = m * A)
    (hA : 2 ≤ A) (hB : 2 ≤ B) (hco : Nat.Coprime A B) (hLB : 2 * B ≤ L)
    (hpA : ∀ k, u < k → k + A * g < L * g →
      wordA F ((k + A * g : ℕ) : ℤ) = wordA F (k : ℤ))
    (hpB : ∀ k, u < k → k + A * g < L * g →
      wordB F ((k + A * g : ℕ) : ℤ) = wordB F (k : ℤ))
    (hsA : ∀ k, u < k → k + B * g < L * g →
      wordA F ((k + B * g : ℕ) : ℤ) = wordA F (k : ℤ))
    (hsB : ∀ k, u < k → k + B * g < L * g →
      wordB F ((k + B * g : ℕ) : ℤ) = wordB F (k : ℤ)) : False := by
  obtain ⟨hχ, hF, hleast⟩ := hmin
  have hg : 0 < g := by omega
  have hl : MarkedInner.IsLegalNonempty χ.ω := by
    refine ⟨hχ.2.2.2, ?_⟩
    by_contra hcon
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hcon)
    omega
  have hLA : 2 * A ≤ L := by rw [hL]; nlinarith
  have hgA := gPeriodicOn_of_two_periods (W := fun k => wordA F (k : ℤ)) (g := g) (A := A)
    (B := B) (c := u) hA hB hco (by omega) hLA hLB hpA hsA
  have hgB := gPeriodicOn_of_two_periods (W := fun k => wordB F (k : ℤ)) (g := g) (A := A)
    (B := B) (c := u) hA hB hco (by omega) hLA hLB hpB hsB
  obtain ⟨χ', h1, h2, hW', h3, hw', hsp', -, -⟩ :=
    fold_chart (b := 0) (M := m) (c := u) hχ hl.2 hF hper (by rw [hwid]; ring) hA hu hug hm hm2
      (by rw [hL]; ring) hgA hgB
  have hlt := chart_score_lt (b := 0) hg hA hw' hsp'
  have := hleast χ' h1 h2
  have hs : χ.score = toLex (0 * g + u, A * g + (0 * g + u)) := by
    unfold Chart.score
    have h4 := hl.span_eq
    rw [hper] at h4
    have hwz : χ.ω.widthZ = ((u : ℕ) : ℤ) := by unfold MarkedInner.widthZ; rw [hwid]
    rw [hwz] at h4
    have : span χ.ω.E = A * g + u := by exact_mod_cast h4
    rw [hwid, this]
    simp
  rw [hs] at this
  exact absurd hlt (not_lt.mpr this)

end SkewRibbonPeriod
