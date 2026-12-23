/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ConjSets.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Operators.ConjTranspose
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# The selected rows and columns of a conjugate profile

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): the rows half of the support inclusion is the columns half for the
conjugate profile.

For a profile `P` of span `m`, `natC P` and `natR P` are the selected columns and rows of the
proper square as natural numbers: `natC P = A ∖ {0}` and `natR P = B ∖ {m}` for the beta sets `A`,
`B`, both inside `[1, m - 1]`.  `IsConjOf Q P` says `Q` has the beta sets `[0, m] ∖ B`, `[0, m] ∖ A`
and span `m` (`conjProfile P` does).  Then the selected columns of `Q` are the positions of `[1, m -
1]`
not among the selected rows of `P`, and the selected rows of `Q` are the positions of `[1, m - 1]`
not
among the selected columns of `P` (`mem_natC_conj`, `mem_natR_conj`).  Counting, `Q` has a height
`1` at `p < m` exactly when `P` does (`heightB_conj_iff`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Finset SkewGluing SkewRestorationClock.Words

variable {n s : ℕ}

/-- The selected columns of the proper square of `P`, as natural numbers. -/
def natC (P : Profile n) : Finset ℕ :=
  univ.image fun j : Fin n => ((Prof.properCol P j : Fin (Prof.span P + 1)) : ℕ)

/-- The selected rows of the proper square of `P`, as natural numbers. -/
def natR (P : Profile n) : Finset ℕ :=
  univ.image fun j : Fin n => ((Prof.properRow P j : Fin (Prof.span P + 1)) : ℕ)

theorem mem_natC (P : Profile n) (y : ℕ) : y ∈ natC P ↔ y ∈ aSet P ∧ y ≠ 0 := by
  simp only [natC, aSet, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨⟨j.castSucc, rfl⟩, fun h => Prof.properPadded_zero_notMem P ?_⟩
    simp only [mem_image, mem_univ, true_and]
    exact ⟨j, Fin.ext h⟩
  · rintro ⟨⟨i, rfl⟩, hne⟩
    revert hne
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro h
      exact absurd (by simp [Profile.zeta_last]) h
    · intro _
      exact ⟨j, rfl⟩

theorem mem_natR (P : Profile n) (y : ℕ) : y ∈ natR P ↔ y ∈ bSet P ∧ y ≠ pSpan P := by
  simp only [natR, bSet, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨⟨j.succ, rfl⟩, fun h => ?_⟩
    have := xi_toNat_inj P (show (P.xi j.succ).toNat = (P.xi 0).toNat from h)
    exact Fin.succ_ne_zero j this
  · rintro ⟨⟨i, rfl⟩, hne⟩
    revert hne
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h
      exact absurd rfl h
    · intro _
      exact ⟨j, rfl⟩

theorem natC_lt (P : Profile n) {y : ℕ} (h : y ∈ natC P) : 1 ≤ y ∧ y < pSpan P := by
  rw [mem_natC] at h
  obtain ⟨hy, hne⟩ := h
  obtain ⟨i, hi⟩ := Finset.mem_image.mp hy
  refine ⟨by omega, ?_⟩
  rw [← hi.2]
  exact zeta_lt_span P i

theorem natR_lt (P : Profile n) {y : ℕ} (h : y ∈ natR P) : 1 ≤ y ∧ y < pSpan P := by
  rw [mem_natR] at h
  obtain ⟨hy, hne⟩ := h
  obtain ⟨i, hi⟩ := Finset.mem_image.mp hy
  have h1 := xi_le_span P i
  have h2 : y ≠ 0 := fun h0 => zero_notMem_bSet P (h0 ▸ hy)
  rw [hi.2] at h1
  omega

/-- `Q` is the conjugate of `P`: its beta sets are the complements of those of `P`. -/
def IsConjOf (Q : Profile s) (P : Profile n) : Prop :=
  aSet Q = range (pSpan P + 1) \ bSet P ∧ bSet Q = range (pSpan P + 1) \ aSet P ∧
    pSpan Q = pSpan P

theorem isConjOf_conjProfile (P : Profile n) : IsConjOf (conjProfile P) P :=
  ⟨aSet_conjProfile P, bSet_conjProfile P, pSpan_conjProfile P⟩

variable {Q : Profile s} {P : Profile n}

/-- The selected columns of the conjugate are the unselected rows of `[1, m - 1]`. -/
theorem mem_natC_conj (h : IsConjOf Q P) (y : ℕ) :
    y ∈ natC Q ↔ 1 ≤ y ∧ y + 1 ≤ pSpan P ∧ y ∉ natR P := by
  rw [mem_natC, h.1]
  have hm := span_mem_bSet P
  constructor
  · rintro ⟨hy, hne⟩
    obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
    have h1 := Finset.mem_range.mp hy1
    have h2 : y ≠ pSpan P := fun e => hy2 (e ▸ hm)
    refine ⟨by omega, by omega, fun hr => hy2 ((mem_natR P y).mp hr).1⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), fun hb => h3 ?_⟩, by omega⟩
    exact (mem_natR P y).mpr ⟨hb, by omega⟩

/-- The selected rows of the conjugate are the unselected columns of `[1, m - 1]`. -/
theorem mem_natR_conj (h : IsConjOf Q P) (y : ℕ) :
    y ∈ natR Q ↔ 1 ≤ y ∧ y + 1 ≤ pSpan P ∧ y ∉ natC P := by
  rw [mem_natR, h.2.1, h.2.2]
  have h0 := zero_mem_aSet P
  constructor
  · rintro ⟨hy, hne⟩
    obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
    have h1 := Finset.mem_range.mp hy1
    have h2 : y ≠ 0 := fun e => hy2 (e ▸ h0)
    refine ⟨by omega, by omega, fun hc => hy2 ((mem_natC P y).mp hc).1⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), fun ha => h3 ?_⟩, by omega⟩
    exact (mem_natC P y).mpr ⟨ha, by omega⟩

theorem card_compl_add (S : Finset ℕ) (hS : ∀ y ∈ S, 1 ≤ y) (p : ℕ) :
    (((Finset.Icc 1 p).filter fun y => y ∉ S).card + (S.filter fun y => y ≤ p).card) = p := by
  have h1 : (S.filter fun y => y ≤ p) = (Finset.Icc 1 p).filter fun y => y ∈ S := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hy, hyp⟩; exact ⟨⟨hS y hy, hyp⟩, hy⟩
    · rintro ⟨⟨_, hyp⟩, hy⟩; exact ⟨hy, hyp⟩
  rw [h1, add_comm, Finset.card_filter_add_card_filter_not]
  simp

theorem card_natR_conj_le (h : IsConjOf Q P) {p : ℕ} (hp : p + 1 ≤ pSpan P) :
    ((natR Q).filter fun y => y ≤ p).card + ((natC P).filter fun y => y ≤ p).card = p := by
  have : (natR Q).filter (fun y => y ≤ p) = (Finset.Icc 1 p).filter fun y => y ∉ natC P := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_natR_conj h]
    constructor
    · rintro ⟨⟨h1, _, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h3⟩
    · rintro ⟨⟨h1, h4⟩, h3⟩; exact ⟨⟨h1, by omega, h3⟩, h4⟩
  rw [this]
  exact card_compl_add _ (fun y hy => (natC_lt P hy).1) p

theorem card_natC_conj_le (h : IsConjOf Q P) {p : ℕ} (hp : p + 1 ≤ pSpan P) :
    ((natC Q).filter fun y => y ≤ p).card + ((natR P).filter fun y => y ≤ p).card = p := by
  have : (natC Q).filter (fun y => y ≤ p) = (Finset.Icc 1 p).filter fun y => y ∉ natR P := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_natC_conj h]
    constructor
    · rintro ⟨⟨h1, _, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h3⟩
    · rintro ⟨⟨h1, h4⟩, h3⟩; exact ⟨⟨h1, by omega, h3⟩, h4⟩
  rw [this]
  exact card_compl_add _ (fun y hy => (natR_lt P hy).1) p

theorem card_rows_filter (P : Profile n) (p : ℕ) :
    ((Finset.univ.image (Prof.properRow P)).filter fun i : Fin (Prof.span P + 1) =>
        (i : ℕ) ≤ p).card = ((natR P).filter fun y => y ≤ p).card := by
  refine Finset.card_bij (fun a _ => (a : ℕ)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, h2⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h1
    exact ⟨Prof.properRow P j, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _,
      rfl⟩, h2⟩, rfl⟩

theorem card_cols_filter (P : Profile n) (p : ℕ) :
    ((Finset.univ.image (Prof.properCol P)).filter fun i : Fin (Prof.span P + 1) =>
        (i : ℕ) ≤ p).card = ((natC P).filter fun y => y ≤ p).card := by
  refine Finset.card_bij (fun a _ => (a : ℕ)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, h2⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h1
    exact ⟨Prof.properCol P j, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _,
      rfl⟩, h2⟩, rfl⟩

/-- **The conjugate has height `1` exactly where `P` has.** -/
theorem heightB_conj_iff (h : IsConjOf Q P) {p : ℕ} (hp : p < Prof.span P) :
    heightB Q.cells p = 1 ↔ heightB P.cells p = 1 := by
  have hpQ : p < Prof.span Q := by
    have := h.2.2
    unfold Prof.span pSpan at *
    omega
  rw [← Domino.cut_iff_heightB Q hpQ, ← Domino.cut_iff_heightB P hp, card_rows_filter,
    card_cols_filter, card_rows_filter, card_cols_filter]
  have h1 := card_natR_conj_le h (p := p) (by unfold Prof.span at hp; exact hp)
  have h2 := card_natC_conj_le h (p := p) (by unfold Prof.span at hp; exact hp)
  omega

end SkewRestorationClock.Operators
