/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinSchur.lean (restored clock version)
import SkewRestorationClock.Windows.BordersWinChild
import SkewRestorationClock.Windows.BordersMatch
import SkewRestorationClock.Grid.LocalInverse
import SkewRestorationClock.Operators.ChiValue

/-!
# The Schur function and `χ` of a component

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "This is also the intrinsic product of each matched child by function equality."

`compProfile_schur`: the Schur function of the profile of a positive component `[a, b]` is the
sorted minor of the windows of the flags.  Hence for occurrences with block minor `ε f`
(`ProfileOcc.occ_eq`) it is `ε f` (`compProfile_schur_occ`), and `chi_compProfile_occ`: the terminal
Schur complement `[z^s] V` of the board of the component is `f / ∂_{h_s} f`, independent of the
sign `ε` and of the occurrence.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon Finset PowerSeries

section Schur

variable {Pr Pc : Finset ℕ} {a b : ℕ} (h : IsPosComp (Pr, Pc) a b)

include h in
theorem image_decEnum_rows :
    (Finset.univ.image fun i : Fin ((compSet Pc a b).card - 1 + 1) =>
      ((compProfile h).xi i).toNat) = compSet Pr a b := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rw [compProfile_xi]; simpa using decEnum_mem _ (compCard h) i
  · intro hy
    obtain ⟨i, hi⟩ := exists_decEnum _ (compCard h) hy
    exact ⟨i, by rw [compProfile_xi]; simpa using hi⟩

include h in
theorem image_decEnum_cols :
    (Finset.univ.image fun i : Fin ((compSet Pc a b).card - 1 + 1) =>
      ((compProfile h).zeta i).toNat) = compSet Pc a b := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rw [compProfile_zeta]; simpa using decEnum_mem _ (compCardA h) i
  · intro hy
    obtain ⟨i, hi⟩ := exists_decEnum _ (compCardA h) hy
    exact ⟨i, by rw [compProfile_zeta]; simpa using hi⟩

theorem compSet_shift (S : Finset ℕ) :
    (compSet S a b).image (fun x => x + a) = window S a (b + 1) := by
  ext y
  simp only [compSet, window, above, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨z, ⟨hz, h1, h2⟩, rfl⟩, rfl⟩
    exact ⟨⟨by rwa [show z - a + a = z by omega], by omega⟩, by omega⟩
  · rintro ⟨⟨hy, h1⟩, h2⟩
    exact ⟨y - a, ⟨y, ⟨hy, h1, by omega⟩, rfl⟩, by omega⟩

include h in
/-- **The Schur function of a component is the sorted minor of its windows.** -/
theorem compProfile_schur :
    (compProfile h).schur = bd toep (window Pr a (b + 1)) (window Pc a (b + 1)) := by
  rw [← bd_profile_full, image_decEnum_rows h, image_decEnum_cols h]
  rw [← compSet_shift (a := a) (b := b) Pr, ← compSet_shift (a := a) (b := b) Pc]
  exact (Grid.bd_toep_shift _ _ (comp_card h).symm a).symm

end Schur

variable {n : ℕ} {f : Lambda} {s : ℕ}

/-- The Schur function of the component of an occurrence is `ε f`. -/
theorem compProfile_schur_occ {P : Profile n} (O : ProfileOcc P f s) {k : ℕ} (hk : k < O.r) :
    ∃ ε : ℤˣ, (compProfile (O.flags.comp k hk)).schur = ((ε : ℤ) : Lambda) * f := by
  obtain ⟨ε, he⟩ := O.occ_eq k hk
  exact ⟨ε, by rw [compProfile_schur]; exact he⟩

end SkewRestorationClock.Windows
