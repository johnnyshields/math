/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/LastCut/Heights.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.LastCut.Diagram

/-!
# Flag positions, boundary heights, and the last common cut

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Diagrams, full flags, and coherent units»
(`sec:coframe-coordinates`) and the notions used by `sc:last-common-cut` in «The first differing
coframe coefficient» (`sec:fixed-caps`): flag membership, the boundary height
`#{y ∈ Y : y ≤ k} - #{x ∈ X : x ≤ k}`, the first differing flag position, the last position
before it at which the common height is one, and the first proper column after a position.

The proper rows and columns of a normalized connected diagram are the increasing arrays
`properRow`, `properCol`; flag membership and heights are translated to them.

Sorry-free.
-/

namespace SkewCoframeRigidity.LastCut

open SkewCofactorIndependence SkewCoframeRigidity.RowCap SkewCoframeRigidity.Coframe

section Definitions

variable {m m' : ℕ}

/-- The label `k` is a row beta of `D` (it lies in the list `X`). -/
def HasRow (D : BetaDiagram m) (k : ℤ) : Prop := ∃ i, D.row i = k

/-- The label `k` is a column beta of `D` (it lies in the list `Y`). -/
def HasCol (D : BetaDiagram m) (k : ℤ) : Prop := ∃ i, D.col i = k

/-- The boundary height at `k`: `#{y ∈ Y : y ≤ k} - #{x ∈ X : x ≤ k}`. -/
def height (D : BetaDiagram m) (k : ℤ) : ℤ :=
  ((Finset.univ.filter fun j => D.col j ≤ k).card : ℤ) -
    ((Finset.univ.filter fun i => D.row i ≤ k).card : ℤ)

/-- The full flags of the two diagrams differ at the label `k`: `k` is a row (or column) beta of
one and not of the other. -/
def FlagsDiffer (A : BetaDiagram m) (B : BetaDiagram m') (k : ℤ) : Prop :=
  ¬ (HasRow A k ↔ HasRow B k) ∨ ¬ (HasCol A k ↔ HasCol B k)

/-- The diagrams are distinct: their flag lists differ at some label. -/
def Distinct (A : BetaDiagram m) (B : BetaDiagram m') : Prop := ∃ k, FlagsDiffer A B k

/-- `k₀` is the first differing flag position of `A` and `B`. -/
def IsFirstDiff (A : BetaDiagram m) (B : BetaDiagram m') (k₀ : ℕ) : Prop :=
  FlagsDiffer A B k₀ ∧ ∀ k : ℕ, k < k₀ → ¬ FlagsDiffer A B k

/-- The boundary heights of `A` and `B` at `k` are both one. -/
def CommonHeightOne (A : BetaDiagram m) (B : BetaDiagram m') (k : ℕ) : Prop :=
  height A k = 1 ∧ height B k = 1

/-- `c` is the last position before `k₀` at which the common height is one. -/
def IsLastCut (A : BetaDiagram m) (B : BetaDiagram m') (k₀ c : ℕ) : Prop :=
  c < k₀ ∧ CommonHeightOne A B c ∧ ∀ k : ℕ, c < k → k < k₀ → ¬ CommonHeightOne A B k

/-- The first proper column strictly after `c`: the least column beta of `D` other than the last
(zero) one that exceeds `c`, and `⊤` when there is none. -/
noncomputable def firstColAfter {n : ℕ} (D : BetaDiagram (n + 1)) (c : ℕ) : ℕ∞ :=
  Finset.univ.inf fun j : Fin n =>
    if (c : ℤ) < D.col j.castSucc then (((D.col j.castSucc).toNat : ℕ) : ℕ∞) else ⊤

/-- The position `b` of `sc:last-common-cut`: the smaller of the two first proper columns after
`c`. -/
noncomputable def cutColumn {n n' : ℕ} (A : BetaDiagram (n + 1)) (B : BetaDiagram (n' + 1))
    (c : ℕ) : ℕ∞ :=
  min (firstColAfter A c) (firstColAfter B c)

end Definitions


section Translation

variable {n : ℕ} (D : BetaDiagram (n + 1))

/-- A row beta of `D` is the top row or a proper row. -/
lemma hasRow_iff (k : ℤ) : HasRow D k ↔ k = D.row 0 ∨ ∃ l, l < n ∧ properRow D l = k := by
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact Or.inl rfl
    · exact Or.inr ⟨(Fin.rev i').val, (Fin.rev i').isLt, by
        rw [properRow_fin D (Fin.rev i'), Fin.rev_rev]⟩
  · rintro (rfl | ⟨l, hl, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨(Fin.rev ⟨l, hl⟩).succ, (properRow_fin D ⟨l, hl⟩).symm⟩

/-- A column beta of a normalized `D` is zero or a proper column. -/
lemma hasCol_iff (hN : D.Normalized) (k : ℤ) :
    HasCol D k ↔ k = 0 ∨ ∃ l, l < n ∧ properCol D l = k := by
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · exact Or.inl (normalized_last hN)
    · exact Or.inr ⟨(Fin.rev i').val, (Fin.rev i').isLt, by
        rw [properCol_fin D (Fin.rev i'), Fin.rev_rev]⟩
  · rintro (rfl | ⟨l, hl, rfl⟩)
    · exact ⟨Fin.last n, normalized_last hN⟩
    · exact ⟨(Fin.rev ⟨l, hl⟩).castSucc, (properCol_fin D ⟨l, hl⟩).symm⟩

/-- The number of proper columns at most `k`. -/
def cntCol (k : ℤ) : ℕ := ((Finset.range n).filter fun l => properCol D l ≤ k).card

/-- The number of proper rows at most `k`. -/
def cntRow (k : ℤ) : ℕ := ((Finset.range n).filter fun l => properRow D l ≤ k).card

/-- The boundary height below the span is one plus the excess of proper columns over proper
rows. -/
lemma height_eq (hN : D.Normalized) {k : ℤ} (hk0 : 0 ≤ k) (hkM : k < D.row 0) :
    height D k = 1 + (cntCol D k : ℤ) - (cntRow D k : ℤ) := by
  unfold height cntCol cntRow
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_castSucc, Fin.sum_univ_succ,
    ← Fin.sum_univ_eq_sum_range (fun l => if properCol D l ≤ k then 1 else 0) n,
    ← Fin.sum_univ_eq_sum_range (fun l => if properRow D l ≤ k then 1 else 0) n,
    ← Equiv.sum_comp Fin.revPerm (fun l : Fin n => if properCol D l ≤ k then 1 else 0),
    ← Equiv.sum_comp Fin.revPerm (fun l : Fin n => if properRow D l ≤ k then 1 else 0)]
  simp only [Fin.revPerm_apply, properCol_fin, properRow_fin, Fin.rev_rev, normalized_last hN,
    hk0, ite_true, not_le.mpr hkM, ite_false, zero_add]
  push_cast
  ring

/-- The filter of an increasing array by a bound is an initial segment. -/
lemma lt_cnt_iff {f : ℕ → ℤ} (hf : ∀ i j, i < j → j < n → f i < f j) (k : ℤ) {l : ℕ}
    (hl : l < n) :
    f l ≤ k ↔ l < ((Finset.range n).filter fun l => f l ≤ k).card := by
  classical
  set S := (Finset.range n).filter fun l => f l ≤ k with hS
  have hdown : ∀ a b, a < b → b ∈ S → a ∈ S := by
    intro a b hab hb
    rw [hS, Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨by omega, (hf a b hab hb.1).le.trans hb.2⟩
  constructor
  · intro h
    have hsub : Finset.range (l + 1) ⊆ S := by
      intro a ha
      rw [Finset.mem_range] at ha
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ha) with rfl | hlt
      · rw [hS, Finset.mem_filter, Finset.mem_range]; exact ⟨hl, h⟩
      · exact hdown a l hlt (by rw [hS, Finset.mem_filter, Finset.mem_range]; exact ⟨hl, h⟩)
    have := Finset.card_le_card hsub
    simp only [Finset.card_range] at this
    omega
  · intro h
    by_contra hnot
    have hsub : S ⊆ Finset.range l := by
      intro a ha
      rw [Finset.mem_range]
      by_contra hge
      have hle : l ≤ a := by omega
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [hS, Finset.mem_filter] at ha
        exact hnot ha.2
      · exact hnot ((Finset.mem_filter.mp (hdown l a hlt ha)).2)
    have := Finset.card_le_card hsub
    simp only [Finset.card_range] at this
    omega

end Translation

end SkewCoframeRigidity.LastCut
