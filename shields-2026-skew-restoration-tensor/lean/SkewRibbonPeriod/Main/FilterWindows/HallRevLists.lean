-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/HallRevLists.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/HallRevLists.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/HallRevLists.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.HallRevStrict
import SkewRibbonPeriod.Main.FilterWindows.HighPair
import SkewRibbonPeriod.Main.FilterWindows.HorizonLists

/-!
# The lists at the sum horizon, reverse ordered case

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:sum-horizon`, `prop:clocks`: "interchange parents").

The parent of the smaller chart has template period `a g` and is the deck of the ordinary zero at
the larger horizon `h g`.  Its boundary words are `a g`-periodic on the open middle, so the lists
at the sum horizon `(a + h) g` are those at `h g` (`horizon_lists_rev`), and the return setups of
an actual template at the two horizons are as in `template_lists`.

**Differs from the paper's route.**  The two orders are separate lemmas over the same
`g`-periodicity of heights, rather than one statement with the parents interchanged.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

section Pair

variable {S : Diagram} {r a h g L : ℕ} {σ τ : ℤ} {T : CapTemplate}

/-- The lists of the two return setups of an actual template, at the horizons `h g` and
`(a + h) g`. -/
theorem template_lists_rev (hSc : IsConnectedSkew S) (hPS : HasPHeights S g r)
    (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g) (hah : a < h) (hhL : 2 * h ≤ L)
    (ha : 1 ≤ a) (hlist : ∀ k : ℕ, k = h ∨ k = a + h →
      refRowsOf S ((k * g : ℕ) : ℤ) r = refRowsOf S ((h * g : ℕ) : ℤ) r ∧
      refColsOf S ((k * g : ℕ) : ℤ) r = refColsOf S ((h * g : ℕ) : ℤ) r ∧
      lowRowsOf S ((k * g : ℕ) : ℤ) r = lowRowsOf S ((h * g : ℕ) : ℤ) r ∧
      lowColsOf S ((k * g : ℕ) : ℤ) r = lowColsOf S ((h * g : ℕ) : ℤ) r)
    (d : ActualBase S r a g σ τ T)
    (hIZ : Disjoint T.I₀ (refRowsOf S ((h * g : ℕ) : ℤ) r ∩ refColsOf S ((h * g : ℕ) : ℤ) r))
    (hCZ : Disjoint T.C₀ (refRowsOf S ((h * g : ℕ) : ℤ) r ∩ refColsOf S ((h * g : ℕ) : ℤ) r))
    (hIZ' : Disjoint T.I₀ (lowRowsOf S ((h * g : ℕ) : ℤ) r ∩ lowColsOf S ((h * g : ℕ) : ℤ) r))
    (hCZ' : Disjoint T.C₀ (lowRowsOf S ((h * g : ℕ) : ℤ) r ∩ lowColsOf S ((h * g : ℕ) : ℤ) r))
    (k : ℕ) (hk : k = h ∨ k = a + h) :
    ((coreSetup T (refRowsOf S ((h * g : ℕ) : ℤ) r ∩ refColsOf S ((h * g : ℕ) : ℤ) r) hIZ hCZ).I₀ ∪
        (coreSetup T (refRowsOf S ((h * g : ℕ) : ℤ) r ∩ refColsOf S ((h * g : ℕ) : ℤ) r) hIZ hCZ).Z
        = window (flagI S) (((L * g : ℕ) : ℤ) - (k * g : ℕ)) ((span S : ℤ) - ((k * g : ℕ) : ℤ))
            (((L * g : ℕ) : ℤ) - (k * g : ℕ)) ∧
      (coreSetup T (refRowsOf S ((h * g : ℕ) : ℤ) r ∩ refColsOf S ((h * g : ℕ) : ℤ) r) hIZ hCZ).C₀ ∪
        (coreSetup T (refRowsOf S ((h * g : ℕ) : ℤ) r ∩ refColsOf S ((h * g : ℕ) : ℤ) r) hIZ hCZ).Z
        = window (flagC S) (((L * g : ℕ) : ℤ) - (k * g : ℕ)) ((span S : ℤ) - ((k * g : ℕ) : ℤ))
            (((L * g : ℕ) : ℤ) - (k * g : ℕ))) ∧
    ((coreSetup T.reflectT ((lowRowsOf S ((h * g : ℕ) : ℤ) r ∩ lowColsOf S ((h * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
          (Finset.disjoint_map _ |>.mpr hIZ')).I₀ ∪
        (coreSetup T.reflectT ((lowRowsOf S ((h * g : ℕ) : ℤ) r ∩ lowColsOf S ((h * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
          (Finset.disjoint_map _ |>.mpr hIZ')).Z
        = (window (flagC S) ((k * g : ℕ) : ℤ) (((k * g : ℕ) : ℤ) + r) ((k * g : ℕ) : ℤ)).map
            (ProjSetup.refl r) ∧
      (coreSetup T.reflectT ((lowRowsOf S ((h * g : ℕ) : ℤ) r ∩ lowColsOf S ((h * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
          (Finset.disjoint_map _ |>.mpr hIZ')).C₀ ∪
        (coreSetup T.reflectT ((lowRowsOf S ((h * g : ℕ) : ℤ) r ∩ lowColsOf S ((h * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
          (Finset.disjoint_map _ |>.mpr hIZ')).Z
        = (window (flagI S) ((k * g : ℕ) : ℤ) (((k * g : ℕ) : ℤ) + r) ((k * g : ℕ) : ℤ)).map
            (ProjSetup.refl r)) := by
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict_rev hSc hPS hspS hr0 hrg hah hhL ha d.hc d.e1 d.e2 d.e3 d.e4
  obtain ⟨l1, l2, l3, l4⟩ := hlist k hk
  have hNz : (span S : ℤ) = (L : ℤ) * g + r := by exact_mod_cast hspS
  have eL : ((span S : ℤ) - ((k * g : ℕ) : ℤ) - r) = ((L * g : ℕ) : ℤ) - (k * g : ℕ) := by
    push_cast; rw [hNz]; ring
  have e1 := (return_eq_core_union ⟨a1, a2⟩).1
  have e2 := (return_eq_core_union ⟨a1, a2⟩).2
  have e3 := (return_eq_core_union ⟨a3, a4⟩).1
  have e4 := (return_eq_core_union ⟨a3, a4⟩).2
  have hc : T.c = r := d.hc
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change T.I₀ ∪ (refRowsOf S ((h * g : ℕ) : ℤ) r ∩ refColsOf S ((h * g : ℕ) : ℤ) r) = _
    rw [← e1, ← l1]
    unfold refRowsOf
    rw [eL]
  · change T.C₀ ∪ (refRowsOf S ((h * g : ℕ) : ℤ) r ∩ refColsOf S ((h * g : ℕ) : ℤ) r) = _
    rw [← e2, ← l2]
    unfold refColsOf
    rw [eL]
  · change T.C₀.map (ProjSetup.refl T.c) ∪
      (lowRowsOf S ((h * g : ℕ) : ℤ) r ∩ lowColsOf S ((h * g : ℕ) : ℤ) r).map
        (ProjSetup.refl T.c) = _
    rw [← Finset.map_union, ← e4, ← l4, hc]
    rfl
  · change T.I₀.map (ProjSetup.refl T.c) ∪
      (lowRowsOf S ((h * g : ℕ) : ℤ) r ∩ lowColsOf S ((h * g : ℕ) : ℤ) r).map
        (ProjSetup.refl T.c) = _
    rw [← Finset.map_union, ← e3, ← l3, hc]
    rfl

end Pair

/-- **The lists at the sum horizon** (`lem:sum-horizon`), the parent having period `a g`: the
lists at `(a + h) g` are those at `h g`. -/
theorem horizon_lists_rev {S : Diagram} {g L r a h : ℕ} (hspS : span S = L * g + r)
    (hper : ∀ k : ℤ, (r : ℤ) < k → k + ((a * g : ℕ) : ℤ) < (span S : ℤ) - r →
      wordA S (k + ((a * g : ℕ) : ℤ)) = wordA S k ∧ wordB S (k + ((a * g : ℕ) : ℤ)) = wordB S k)
    (hr0 : 0 < r) (hrg : r < g) (hah : a < h) (hhL : 2 * h ≤ L) (ha : 1 ≤ a) :
    ∀ k : ℕ, k = h ∨ k = a + h →
      refRowsOf S ((k * g : ℕ) : ℤ) r = refRowsOf S ((h * g : ℕ) : ℤ) r ∧
      refColsOf S ((k * g : ℕ) : ℤ) r = refColsOf S ((h * g : ℕ) : ℤ) r ∧
      lowRowsOf S ((k * g : ℕ) : ℤ) r = lowRowsOf S ((h * g : ℕ) : ℤ) r ∧
      lowColsOf S ((k * g : ℕ) : ℤ) r = lowColsOf S ((h * g : ℕ) : ℤ) r := by
  intro k hk
  rcases hk with rfl | rfl
  · exact ⟨rfl, rfl, rfl, rfl⟩
  have hg : 0 < g := by omega
  have hNz : (span S : ℤ) = (L : ℤ) * g + r := by exact_mod_cast hspS
  have hpz : ((a * g : ℕ) : ℤ) = (a : ℤ) * g := by push_cast; ring
  have hqz : ((h * g : ℕ) : ℤ) = (h : ℤ) * g := by push_cast; ring
  have hsz : (((a + h) * g : ℕ) : ℤ) = (a : ℤ) * g + (h : ℤ) * g := by push_cast; ring
  have hr0' : (0 : ℤ) < r := by exact_mod_cast hr0
  have hrg' : (r : ℤ) < g := by exact_mod_cast hrg
  have hhL' : (2 : ℤ) * h ≤ L := by exact_mod_cast hhL
  have hq : (r : ℤ) < (h : ℤ) * g := by nlinarith
  have ha' : (r : ℤ) < (span S : ℤ) - (a * g : ℕ) - (h * g : ℕ) - r := by
    rw [hpz, hqz, hNz]
    have : (a : ℤ) + 1 ≤ h := by exact_mod_cast hah
    nlinarith
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := sum_horizon (S := S) (p := ((a * g : ℕ) : ℤ))
    (q := ((h * g : ℕ) : ℤ)) (c := (r : ℤ)) hper (by omega) (by positivity) hq ha'
  have e : ((a * g : ℕ) : ℤ) + ((h * g : ℕ) : ℤ) = (((a + h) * g : ℕ) : ℤ) := by
    rw [hsz, hpz, hqz]
  rw [e] at h1 h2 h3 h4
  exact ⟨h3.symm, h4.symm, h1.symm, h2.symm⟩

end SkewRibbonPeriod
