/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ConjBoards.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Operators.ConjSets
import SkewRestorationClock.Operators.ConjIncl
import SkewRestorationClock.Operators.WindowRegular
import SkewRestorationClock.Operators.SpanHeadChart

/-!
# Boards of conjugate profiles

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): the rows half of the support inclusion is the columns half for the
conjugate profile.

Bookkeeping for the boards of a profile and of its conjugate:

* `padded_unique`: a padded inverse is determined by its selection;
* `natSet_sel_cast`: the selection of a board transported along `m₁ = m₂` has the same values;
* `natSet_image_properCol`, `natSet_image_properRow`: the selection of the proper board of `P` has
  values `natC P`, `natR P`;
* `full_window_data`: `fullPaddedInverse P` is a padded inverse on the window selection of `P`;
* `exists_conj_succ`: the conjugate profile of a profile with `conjN P = s + 1` is a
  `Profile (s + 1)` with the beta sets of `conjProfile P`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix SkewGluing

/-- **A padded inverse is determined by its selection.** -/
theorem padded_unique {m : ℕ} {M L₁ L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (h₁ : IsPaddedInverse M L₁ C I) (h₂ : IsPaddedInverse M L₂ C I) :
    L₁ = L₂ := by
  classical
  have hcard : Fintype.card C = Fintype.card I := by
    simpa using SkewRestorationClock.Ribbon.padded_card_eq h₁
  let e : C ≃ I := Fintype.equivOfCardEq hcard
  have hdet := det_square_ne_zero h₁ e
  rw [h₁.eq_paddedInv _ e hdet, h₂.eq_paddedInv _ e hdet]

/-- The selection of a board transported along `m₁ = m₂` has the same values. -/
theorem natSet_sel_cast {m₁ m₂ : ℕ} (h : m₁ = m₂)
    {L : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) LambdaField} {C I : Finset (Fin (m₁ + 1))}
    {C₂ I₂ : Finset (Fin (m₂ + 1))} (hL : IsPaddedInverse (mulMat m₁ jtSeries) L C I)
    (hL₂ : IsPaddedInverse (mulMat m₂ jtSeries) (h ▸ L) C₂ I₂) :
    natSet C₂ = natSet C ∧ natSet I₂ = natSet I := by
  subst h
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hL hL₂
  exact ⟨rfl, rfl⟩

theorem natSet_image_properCol {n : ℕ} (P : Profile n) :
    natSet (Finset.univ.image (Prof.properCol P)) = natC P := by
  simp [natSet, natC, Finset.image_image, Function.comp_def]

theorem natSet_image_properRow {n : ℕ} (P : Profile n) :
    natSet (Finset.univ.image (Prof.properRow P)) = natR P := by
  simp [natSet, natR, Finset.image_image, Function.comp_def]

/-- **`fullPaddedInverse P` is a padded inverse on the window selection of `P`.** -/
theorem full_window_data {n w : ℕ} (P : Profile n) (hs : Prof.span P = w) :
    IsPaddedInverse (mulMat w jtSeries) (hs ▸ Prof.fullPaddedInverse P)
      (insert 0 (Prof.selC P w)) (insert (Fin.last w) (Prof.selI P w)) := by
  subst hs
  rw [Prof.selC_self, Prof.selI_self]
  exact Prof.isPaddedInverse_fullPaddedInverse P

/-- **The conjugate of a profile with at least two columns is a `Profile (s + 1)`.** -/
theorem exists_conj_succ {n s : ℕ} (P : Profile n) (h : conjN P = s + 1) :
    ∃ Q : Profile (s + 1), IsConjOf Q P ∧ Q.schur = schurInvolution P.schur := by
  have key : ∀ (c : ℕ) (Q : Profile c) (hc : c = s + 1), IsConjOf Q P →
      ∃ Q' : Profile (s + 1), IsConjOf Q' P ∧ Q'.schur = Q.schur := by
    intro c Q hc hQ
    subst hc
    exact ⟨Q, hQ, rfl⟩
  obtain ⟨Q', h1, h2⟩ := key _ (conjProfile P) h (isConjOf_conjProfile P)
  exact ⟨Q', h1, h2.trans (conjProfile_schur P)⟩

/-- The window selection of the conjugate head: the columns are the positions not among the rows. -/
theorem mem_insert_selC_conj {n w : ℕ} (P : Profile n) (hs : Prof.span P = w) (hw0 : 0 < w)
    (x : Fin (w + 1)) :
    x ∈ insert 0 (Prof.selC (conjProfile P) w) ↔ x ∉ insert (Fin.last w) (Prof.selI P w) := by
  have hQ := isConjOf_conjProfile P
  have hxC : x ∈ Prof.selC (conjProfile P) w ↔ (x : ℕ) ∈ natC (conjProfile P) := by
    rw [Prof.mem_selC]; simp [natC]
  have hxI : x ∈ Prof.selI P w ↔ (x : ℕ) ∈ natR P := by
    rw [Prof.mem_selI]; simp [natR]
  rw [Finset.mem_insert, Finset.mem_insert, hxC, hxI, mem_natC_conj hQ]
  have hpS : pSpan P = w := hs
  have hxv := x.2
  have hlast : x = Fin.last w ↔ (x : ℕ) = w := by rw [Fin.ext_iff]; simp
  have hzero : x = 0 ↔ (x : ℕ) = 0 := by rw [Fin.ext_iff]; simp
  rw [hlast, hzero]
  constructor
  · rintro (h0 | ⟨h1, h2, h3⟩)
    · rintro (h | h)
      · omega
      · have := natR_lt P h; omega
    · rintro (h | h)
      · omega
      · exact h3 h
  · intro h
    by_cases h0 : (x : ℕ) = 0
    · exact Or.inl h0
    · right
      refine ⟨by omega, ?_, fun hr => h (Or.inr hr)⟩
      by_contra hc
      exact h (Or.inl (by omega))

/-- The window selection of the conjugate head: the rows are the positions not among the columns. -/
theorem mem_insert_selI_conj {n w : ℕ} (P : Profile n) (hs : Prof.span P = w) (hw0 : 0 < w)
    (x : Fin (w + 1)) :
    x ∈ insert (Fin.last w) (Prof.selI (conjProfile P) w) ↔ x ∉ insert 0 (Prof.selC P w) := by
  have hQ := isConjOf_conjProfile P
  have hxI : x ∈ Prof.selI (conjProfile P) w ↔ (x : ℕ) ∈ natR (conjProfile P) := by
    rw [Prof.mem_selI]; simp [natR]
  have hxC : x ∈ Prof.selC P w ↔ (x : ℕ) ∈ natC P := by
    rw [Prof.mem_selC]; simp [natC]
  rw [Finset.mem_insert, Finset.mem_insert, hxI, hxC, mem_natR_conj hQ]
  have hpS : pSpan P = w := hs
  have hxv := x.2
  have hlast : x = Fin.last w ↔ (x : ℕ) = w := by rw [Fin.ext_iff]; simp
  have hzero : x = 0 ↔ (x : ℕ) = 0 := by rw [Fin.ext_iff]; simp
  rw [hlast, hzero]
  constructor
  · rintro (h0 | ⟨h1, h2, h3⟩)
    · rintro (h | h)
      · omega
      · have := natC_lt P h; omega
    · rintro (h | h)
      · omega
      · exact h3 h
  · intro h
    by_cases h0 : (x : ℕ) = w
    · exact Or.inl h0
    · right
      refine ⟨?_, by omega, fun hr => h (Or.inr hr)⟩
      by_contra hc
      exact h (Or.inl (by omega))

end SkewRestorationClock.Operators
