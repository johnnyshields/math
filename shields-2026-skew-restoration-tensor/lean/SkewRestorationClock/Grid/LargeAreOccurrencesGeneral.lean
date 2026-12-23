/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/LargeAreOccurrencesGeneral.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Grid.LargeOnGridOcc
import SkewRestorationClock.Grid.ProfileOccFlags
import SkewRestorationClock.Strip.WordsGridWitness
import SkewRestorationClock.Probes.TrialWitness4

/-!
# When the large components are the occurrences of one prime

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, first clause): "All large intervals on `H` open on the pitch grid and close at
phase `w`", where the large factors are the functions of `D_i ∘_ω E`, "once per occurrence", and
"the same multiset of large functions occurs on `H`".

A `Windows.Setting` is for one prime `f` of span `s`.  `LargeAreOccurrences S` says that every
positive component of the mate flags of span at least `p` is an occurrence of `f`.

* `largeAreOccurrences_iff`: given the maximality clause (every component of span `s` with function
  `f` is an occurrence, the output of `Grid.setting_of_component`), `LargeAreOccurrences S` holds
  exactly when every large component of the mate has span `s` and function `f`.  This is the
  weakest hypothesis: it is also necessary.
* `not_largeAreOccurrences_of_two_spans`: two large components of different spans exclude
  `LargeAreOccurrences S` for every `Setting`, whatever its prime.
* `no_largeAreOccurrences_rowInnerFour`: an instance, the mate `rowInnerFour ∘ (3,3,2,2)/(1)`
  (`p = 3`, `w = 1`) has the large components `[3, 10]` and `[12, 16]` of spans `7` and `4`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Probes
  SkewRestorationClock.Domino

/-- **The weakest hypothesis for `LargeAreOccurrences`**: every large component of the mate has the
span and the function of the prime of the `Setting`. -/
theorem largeAreOccurrences_iff {n₁ n₂ p w A₀ B₀ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    (h0 : IsPosComp (profRows P₂, profCols P₂) A₀ B₀)
    (S : Windows.Setting p w (B₀ - A₀) (compProfile h0).schur P₁ P₂)
    (hmax : ∀ A', IsPosComp (profRows P₂, profCols P₂) A' (A' + (B₀ - A₀)) →
      bd toep (window (profRows P₂) A' (A' + (B₀ - A₀) + 1))
        (window (profCols P₂) A' (A' + (B₀ - A₀) + 1)) = (compProfile h0).schur →
      ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A') :
    LargeAreOccurrences S ↔
      ∀ A B (hc : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        B - A = B₀ - A₀ ∧ (compProfile hc).schur = (compProfile h0).schur := by
  constructor
  · intro h A B hc hspan
    obtain ⟨i, hi, hA, hB⟩ := h A B hc hspan
    have he := S.O₂.e_eq i hi
    refine ⟨by omega, ?_⟩
    obtain ⟨ε, hε⟩ := S.O₂.occ_eq i hi
    rw [← hA, ← hB, ← compProfile_schur hc] at hε
    have hass : Associated (compProfile h0).schur (compProfile hc).schur :=
      ⟨Units.map (Int.castRingHom Lambda).toMonoidHom ε, by simp [hε, mul_comm]⟩
    exact (compSchur_eq_of_associated h0 hc hass).symm
  · intro h A B hc hspan
    obtain ⟨hs, hf⟩ := h A B hc hspan
    have hlt : A < B := hc.1
    obtain ⟨i, hi, hA⟩ := hmax A (by rw [← hs, Nat.add_sub_cancel' hc.1.le]; exact hc) (by
      rw [← hs, Nat.add_sub_cancel' hc.1.le, ← compProfile_schur hc]; exact hf)
    exact ⟨i, hi, hA.symm, by rw [S.O₂.e_eq i hi, hA]; omega⟩

/-- **Two large components of different spans exclude `LargeAreOccurrences`.**  The occurrences of
a `Setting` all have the span `s`. -/
theorem not_largeAreOccurrences_of_two_spans {n₁ n₂ p w s : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (S : Windows.Setting p w s f P₁ P₂) {A B A' B' : ℕ}
    (hc : IsPosComp (profRows P₂, profCols P₂) A B)
    (hc' : IsPosComp (profRows P₂, profCols P₂) A' B') (h1 : p ≤ B - A) (h2 : p ≤ B' - A')
    (hne : B - A ≠ B' - A') : ¬ LargeAreOccurrences S := by
  intro h
  obtain ⟨i, hi, hA, hB⟩ := h A B hc h1
  obtain ⟨i', hi', hA', hB'⟩ := h A' B' hc' h2
  have e1 := S.O₂.e_eq i hi
  have e2 := S.O₂.e_eq i' hi'
  omega

/-- The outer `(3, 3, 2, 2)/(1)`: the heights `1, 2, 2, 1, 2, 1` have runs of different lengths. -/
abbrev twoRunOuter : Diagram := skewOf [3, 3, 2, 2] [1]

/-- The composite `rowInnerFour ∘ (3, 3, 2, 2)/(1)`, of span `19`. -/
noncomputable abbrev twoRunMate : Diagram := rowInnerFour.compose twoRunOuter

theorem twoRunMate_connected : IsConnectedSkew twoRunMate :=
  w4_legal.isConnectedSkew_compose (by decide +kernel)

theorem twoRunMate_span : span twoRunMate = 19 := by
  rw [span_compose_nat w4_legal w4_period (by decide +kernel), show span twoRunOuter = 6 by
    decide +kernel, w4_width]

-- The `Decidable` instance of the bounded quantifiers needs a larger synthesis budget.
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem twoRunMate_heights :
    heightB twoRunMate 2 = 1 ∧ (∀ j, 3 ≤ j → j < 10 → 2 ≤ heightB twoRunMate j) ∧
      heightB twoRunMate 10 = 1 ∧ heightB twoRunMate 11 = 1 ∧
      (∀ j, 12 ≤ j → j < 16 → 2 ≤ heightB twoRunMate j) ∧ heightB twoRunMate 16 = 1 := by
  decide +kernel

/-- The component `[3, 10]` of the flags of the mate (`a = 1`, `l = 2`). -/
theorem twoRunMate_comp1 :
    IsPosComp (profRows (cellProfile twoRunMate).2, profCols (cellProfile twoRunMate).2) 3 10 := by
  obtain ⟨h1, h2, h3, -⟩ := twoRunMate_heights
  have hv := twoRunMate_connected.exists_translate_cells
  have hs := span_cellProfile twoRunMate_connected
  rw [twoRunMate_span] at hs
  exact isPosComp_of_heights _ hv (by norm_num) (by norm_num) (by rw [hs]; norm_num) h1 h2 h3

/-- The component `[12, 16]` of the flags of the mate (`a = 4`, `l = 1`). -/
theorem twoRunMate_comp2 :
    IsPosComp (profRows (cellProfile twoRunMate).2, profCols (cellProfile twoRunMate).2) 12 16 := by
  obtain ⟨-, -, -, h1, h2, h3⟩ := twoRunMate_heights
  have hv := twoRunMate_connected.exists_translate_cells
  have hs := span_cellProfile twoRunMate_connected
  rw [twoRunMate_span] at hs
  exact isPosComp_of_heights _ hv (by norm_num) (by norm_num) (by rw [hs]; norm_num) h1 h2 h3

/-- **`LargeAreOccurrences` fails for every `Setting` of the mate `rowInnerFour ∘ (3,3,2,2)/(1)`:**
its large components have the spans `7` and `4`. -/
theorem no_largeAreOccurrences_rowInnerFour {n₁ s : ℕ} {f : Lambda} {P₁ : Profile n₁}
    (S : Windows.Setting 3 1 s f P₁ (cellProfile twoRunMate).2) : ¬ LargeAreOccurrences S :=
  not_largeAreOccurrences_of_two_spans S twoRunMate_comp1 twoRunMate_comp2 (by norm_num)
    (by norm_num) (by norm_num)

end SkewRestorationClock.Grid
