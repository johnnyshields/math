/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CutHeight.lean (dependency closure of the cell admission)
import SkewRestorationClock.Domino.WordCut
import SkewRestorationClock.Domino.Cut
import SkewRestorationClock.Ribbon.CompInv
import SkewRestorationClock.Strip.Band

/-!
# A cut of the proper padded inverse is a height one of the closed word

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:span-head`: "at a common internal cut head").

`isCut_iff_heightB`: for a profile `P` and `1 ≤ d ≤ span P`, the proper padded inverse has a cut at
`d` if and only if the closed word has height one at `d - 1`.  The direction from the height is
`Strip.isCut_properPadded_generic`.  For the converse let `A = I_{<d}`, `A' = C_{<d}`.  The rows of
the lower triangular `M` indexed by `A` meet only the columns `A'`, so `M_{A,A'} L_{A',A} = 1`
by the right identity and `|A| ≤ |A'|`; at the cut `L_{A', I_{\ge d}} = 0`, so
`L_{A',A} M_{A,A'} = 1` by the left identity and `|A'| ≤ |A|`.  The cardinalities are equal, which
is the height by `Domino.cut_iff_heightB`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words SkewRestorationClock.Strip
  Matrix Finset

section Count

variable {K : Type*} [Field K] {n : ℕ}

/-- **A cut of a padded inverse of a lower triangular matrix balances the selections.** -/
theorem card_eq_of_cut {M L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    (hL : IsPaddedInverse M L C I) (hM : ∀ i c : Fin n, (i : ℕ) < c → M i c = 0) {d : ℕ}
    (hcut : ∀ k l : Fin n, (k : ℕ) < d → d ≤ (l : ℕ) → L k l = 0) :
    (I.filter fun i : Fin n => (i : ℕ) < d).card =
      (C.filter fun c : Fin n => (c : ℕ) < d).card := by
  classical
  set A := I.filter fun i : Fin n => (i : ℕ) < d with hA
  set A' := C.filter fun c : Fin n => (c : ℕ) < d with hA'
  let X : Matrix A A' K := fun i c => M i c
  let Y : Matrix A' A K := fun c i => L c i
  have hXY : X * Y = 1 := by
    ext i i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hL.right i (Finset.mem_filter.mp i.2).1 i' (Finset.mem_filter.mp i'.2).1
    have hs : ∑ c ∈ C, M i c * L c i' = ∑ c ∈ A', M i c * L c i' := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro c hc hnc
      have : ¬ (c : ℕ) < d := fun h' => hnc (Finset.mem_filter.mpr ⟨hc, h'⟩)
      have hid : (i : ℕ) < d := (Finset.mem_filter.mp i.2).2
      rw [hM i c (by omega), zero_mul]
    rw [hs] at h
    have : ∑ c : A', X i c * Y c i' = ∑ c ∈ A', M i c * L c i' :=
      Finset.sum_coe_sort A' (fun c => M i c * L c i')
    rw [this, h]
    by_cases hh : i = i'
    · subst hh; simp
    · have hh' : ¬ ((i : Fin n) = (i' : Fin n)) := fun e => hh (Subtype.ext e)
      simp [hh, hh']
  have hYX : Y * X = 1 := by
    ext c c'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hL.left c (Finset.mem_filter.mp c.2).1 c' (Finset.mem_filter.mp c'.2).1
    have hs : ∑ i ∈ I, L c i * M i c' = ∑ i ∈ A, L c i * M i c' := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hni
      have : ¬ (i : ℕ) < d := fun h' => hni (Finset.mem_filter.mpr ⟨hi, h'⟩)
      have hcd : (c : ℕ) < d := (Finset.mem_filter.mp c.2).2
      rw [hcut c i hcd (by omega), zero_mul]
    rw [hs] at h
    have : ∑ i : A, Y c i * X i c' = ∑ i ∈ A, L c i * M i c' :=
      Finset.sum_coe_sort A (fun i => L c i * M i c')
    rw [this, h]
    by_cases hh : c = c'
    · subst hh; simp
    · have hh' : ¬ ((c : Fin n) = (c' : Fin n)) := fun e => hh (Subtype.ext e)
      simp [hh, hh']
  have h1 : Fintype.card A ≤ Fintype.card A' := by
    calc Fintype.card A = (1 : Matrix A A K).rank := (Matrix.rank_one).symm
      _ = (X * Y).rank := by rw [hXY]
      _ ≤ X.rank := Matrix.rank_mul_le_left X Y
      _ ≤ Fintype.card A' := Matrix.rank_le_card_width X
  have h2 : Fintype.card A' ≤ Fintype.card A := by
    calc Fintype.card A' = (1 : Matrix A' A' K).rank := (Matrix.rank_one).symm
      _ = (Y * X).rank := by rw [hYX]
      _ ≤ Y.rank := Matrix.rank_mul_le_left Y X
      _ ≤ Fintype.card A := Matrix.rank_le_card_width Y
  simp only [Fintype.card_coe] at h1 h2
  exact le_antisymm h1 h2

end Count

/-- **A cut of the proper padded inverse is the height one of the closed word.** -/
theorem heightB_of_isCut {n : ℕ} (P : Profile n) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ Prof.span P)
    (h : IsCut (Prof.properPaddedInverse P) d) : heightB P.cells (d - 1) = 1 := by
  classical
  have hlt : d - 1 < Prof.span P := by omega
  refine (cut_iff_heightB P hlt).mp ?_
  have hc := card_eq_of_cut (Prof.isPaddedInverse_properPaddedInverse P)
    (fun i c hic => Ribbon.mulMat_lower _ i c hic) (d := d) (fun k l hk hl => by
      have := h k l hk hl
      unfold Operators.ext at this
      rwa [dif_pos ⟨k.2, l.2⟩] at this)
  have e1 : ((Finset.univ.image (Prof.properRow P)).filter fun i : Fin (Prof.span P + 1) =>
      (i : ℕ) ≤ d - 1) =
      (Finset.univ.image (Prof.properRow P)).filter fun i : Fin (Prof.span P + 1) =>
        (i : ℕ) < d := by
    ext i; simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have e2 : ((Finset.univ.image (Prof.properCol P)).filter fun i : Fin (Prof.span P + 1) =>
      (i : ℕ) ≤ d - 1) =
      (Finset.univ.image (Prof.properCol P)).filter fun i : Fin (Prof.span P + 1) =>
        (i : ℕ) < d := by
    ext i; simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [e1, e2]; exact hc

/-- **A cut of the proper padded inverse at `d` is the height one at `d - 1`, and conversely.** -/
theorem isCut_iff_heightB {n : ℕ} (P : Profile n) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ Prof.span P) :
    IsCut (Prof.properPaddedInverse P) d ↔ heightB P.cells (d - 1) = 1 :=
  ⟨heightB_of_isCut P hd1 hd, Strip.isCut_properPadded_generic P hd1 hd⟩

end SkewRestorationClock.Domino
