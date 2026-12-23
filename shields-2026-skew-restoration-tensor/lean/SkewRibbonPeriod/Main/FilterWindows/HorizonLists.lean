-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/HorizonLists.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/HorizonLists.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/HorizonLists.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.HorizonCap
import SkewRibbonPeriod.Main.PhaseConfinement
import SkewRibbonPeriod.Response.Producers2.SumHorizon

/-!
# The lists at the sum horizon

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:sum-horizon`) and section "Periodic cores and actual boundary
comparisons" (`lem:phase-confinement`).

For `S ∈ {F, AT F}` of a `CapCtx`, both boundary words are `p`-periodic on the open middle
(`words_periodic_source`, from `phaseConfinementWords_of_wholeParentP` and the complement formulas
`wordA (AT F) = 1 - wordB F`, `wordB (AT F) = 1 - wordA F`).  Hence the reference and lower
reference lists of `S` at the horizon `(A + B) g` are those at `B g` (`horizon_lists`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response

section Lists

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- Both boundary words of `F` are `A g`-periodic on the open middle. -/
theorem words_periodic_F (x : CapCtx c A B g L r σ τ) :
    ∀ k : ℤ, (r : ℤ) < k → k + ((A * g : ℕ) : ℤ) < (span F : ℤ) - r →
      wordA F (k + ((A * g : ℕ) : ℤ)) = wordA F k ∧ wordB F (k + ((A * g : ℕ) : ℤ)) = wordB F k := by
  have h := phaseConfinementWords_of_wholeParentP wholeParentP c x.hd1 x.hd2 x.hDl x.hCl x.hpA
    x.hqB x.hBA x.hB2 x.hcop x.hspan x.hr0 x.hrg
  intro k hk hkp
  have hL : (span F : ℤ) = (L : ℤ) * g + r := by exact_mod_cast x.hspan
  have hk0 : 0 ≤ k := by omega
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, (Int.toNat_of_nonneg hk0).symm⟩
  have e : ((m + A * g : ℕ) : ℤ) = (m : ℤ) + ((A * g : ℕ) : ℤ) := by push_cast; ring
  have hmr : r < m := by exact_mod_cast hk
  have hmL : m + A * g < L * g := by
    have : ((m + A * g : ℕ) : ℤ) < ((L * g : ℕ) : ℤ) := by
      rw [e]; push_cast at hkp ⊢; omega
    exact_mod_cast this
  rw [← e]
  exact ⟨h.1 m hmr hmL, h.2 m hmr hmL⟩

/-- Both boundary words of `S ∈ {F, AT F}` are `A g`-periodic on the open middle. -/
theorem words_periodic_source (x : CapCtx c A B g L r σ τ) (S : Diagram)
    (hS : S = F ∨ S = antitranspose F) :
    ∀ k : ℤ, (r : ℤ) < k → k + ((A * g : ℕ) : ℤ) < (span S : ℤ) - r →
      wordA S (k + ((A * g : ℕ) : ℤ)) = wordA S k ∧ wordB S (k + ((A * g : ℕ) : ℤ)) = wordB S k := by
  rcases hS with rfl | rfl
  · exact words_periodic_F x
  · intro k hk hkp
    rw [span_antitranspose] at hkp
    have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
    obtain ⟨h1, h2⟩ := words_periodic_F x k hk hkp
    have hr0 : (0 : ℤ) < r := by exact_mod_cast x.hr0
    have a1 : (1 : ℤ) ≤ k := by omega
    have a2 : k < (span F : ℤ) := by omega
    have b1 : (1 : ℤ) ≤ k + ((A * g : ℕ) : ℤ) := by omega
    have b2 : k + ((A * g : ℕ) : ℤ) < (span F : ℤ) := by omega
    rw [wordA_antitranspose hFc b1 b2, wordA_antitranspose hFc a1 a2,
      wordB_antitranspose hFc b1 b2, wordB_antitranspose hFc a1 a2]
    exact ⟨by rw [h2], by rw [h1]⟩

/-- **The lists at the sum horizon** (`lem:sum-horizon`).  The reference, lower reference lists of
`S ∈ {F, AT F}` at the horizon `(A + B) g` are those at `B g`. -/
theorem horizon_lists (x : CapCtx c A B g L r σ τ) (S : Diagram)
    (hS : S = F ∨ S = antitranspose F) :
    refRowsOf S (((A + B) * g : ℕ) : ℤ) r = refRowsOf S ((B * g : ℕ) : ℤ) r ∧
    refColsOf S (((A + B) * g : ℕ) : ℤ) r = refColsOf S ((B * g : ℕ) : ℤ) r ∧
    lowRowsOf S (((A + B) * g : ℕ) : ℤ) r = lowRowsOf S ((B * g : ℕ) : ℤ) r ∧
    lowColsOf S (((A + B) * g : ℕ) : ℤ) r = lowColsOf S ((B * g : ℕ) : ℤ) r := by
  have hspS : span S = L * g + r := by
    rcases hS with rfl | rfl
    · exact x.hspan
    · rw [span_antitranspose]; exact x.hspan
  have hAL := hAL_source x
  have hBA := x.hBA
  have hB2 := x.hB2
  have hg : 0 < g := by have := x.hr0; have := x.hrg; omega
  have hNz : (span S : ℤ) = (L : ℤ) * g + r := by exact_mod_cast hspS
  have hpz : ((A * g : ℕ) : ℤ) = (A : ℤ) * g := by push_cast; ring
  have hqz : ((B * g : ℕ) : ℤ) = (B : ℤ) * g := by push_cast; ring
  have hsz : (((A + B) * g : ℕ) : ℤ) = (A : ℤ) * g + (B : ℤ) * g := by push_cast; ring
  have hr0 : (0 : ℤ) < r := by exact_mod_cast x.hr0
  have hrg : (r : ℤ) < g := by exact_mod_cast x.hrg
  have hABL : (A : ℤ) + B + 1 ≤ L := by
    have : A + B + 1 ≤ L := by omega
    exact_mod_cast this
  have hB1 : (1 : ℤ) ≤ B := by have : 1 ≤ B := by omega
                               exact_mod_cast this
  have hq : (r : ℤ) < (B : ℤ) * g := by nlinarith
  have ha' : (r : ℤ) < (span S : ℤ) - (A * g : ℕ) - (B * g : ℕ) - r := by
    rw [hpz, hqz, hNz]; nlinarith
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := sum_horizon (S := S) (p := ((A * g : ℕ) : ℤ))
    (q := ((B * g : ℕ) : ℤ)) (c := (r : ℤ)) (words_periodic_source x S hS) (by omega)
    (by positivity) hq ha'
  have e : ((A * g : ℕ) : ℤ) + ((B * g : ℕ) : ℤ) = (((A + B) * g : ℕ) : ℤ) := by
    rw [hsz, hpz, hqz]
  rw [e] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h3.symm
  · exact h4.symm
  · exact h1.symm
  · exact h2.symm

end Lists

end SkewRibbonPeriod
