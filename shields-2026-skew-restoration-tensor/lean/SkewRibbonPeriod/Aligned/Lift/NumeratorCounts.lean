-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorCounts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorCounts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorCounts.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.NumeratorHeights
import SkewRibbonPeriod.Aligned.Lift.BlockUnit

/-!
# Label counts over index sets of the parent

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "These are
singleton cuts in the full source lists, including every common beta."

The index set of a skip enumeration `skip d a` on `m + 1` entries is the interval
`[a, a + m + 1]` without `d` (`mem_image_skip`).  The label count of a pair of index sets at an
absolute level `L` is `colCount - rowCount`; the height of a skip profile is that count at
`k + c` (`height_skip_count`), and separation of the proper matrix is the statement that rows from
a cut lie below every column before it (`xN_lt_zN_of_sep`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The image of a skip enumeration is the interval without the skipped index. -/
theorem mem_image_skip {d a m : ℕ} (hd : a ≤ d) (hd' : d ≤ a + m + 1) (b : ℕ) :
    b ∈ (Finset.range (m + 1)).image (Chain.skip d a) ↔ a ≤ b ∧ b ≤ a + m + 1 ∧ b ≠ d := by
  simp only [Finset.mem_image, Finset.mem_range, Chain.skip]
  constructor
  · rintro ⟨j, hj, rfl⟩
    split_ifs <;> omega
  · rintro ⟨h1, h2, h3⟩
    by_cases hb : b < d
    · exact ⟨b - a, by omega, by split_ifs <;> omega⟩
    · exact ⟨b - a - 1, by omega, by split_ifs <;> omega⟩

/-- The label count of the index sets `A` (rows) and `B` (columns) at the absolute level `L`. -/
noncomputable def labelCount {n : ℕ} (P : Profile n) (A B : Finset ℕ) (L : ℤ) : ℤ :=
  ((B.filter (fun b => zN P b ≤ L)).card : ℤ) - (A.filter (fun a => xN P a ≤ L)).card

/-- **The height of a skip profile is a label count of the parent.** -/
theorem height_skip_count {n m : ℕ} (P : Profile n) (Pr : Profile m) (dr o dc ac : ℕ) (c : ℤ)
    (h1 : ∀ i : Fin (m + 1), Pr.xi i = xN P (Chain.skip dr o i) - c)
    (h2 : ∀ i : Fin (m + 1), Pr.zeta i = zN P (Chain.skip dc ac i) - c) (k : ℤ) :
    height (Finset.univ.image Pr.xi) (Finset.univ.image Pr.zeta) k =
      labelCount P ((Finset.range (m + 1)).image (Chain.skip dr o))
        ((Finset.range (m + 1)).image (Chain.skip dc ac)) (k + c) := by
  rw [height_skip_profile P Pr dr o dc ac c h1 h2 k]
  rfl

/-- **Separation in index form.**  Rows from the cut `k` lie below every column before it. -/
theorem xN_lt_zN_of_sep {n : ℕ} (P : Profile n) {k : ℕ}
    (hsep : SeparatedAt (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) k) {a b : ℕ} (hb : b < k)
    (ha : k + 1 ≤ a) (han : a ≤ n) : xN P a < zN P b := by
  have hkn : k < n := by omega
  have := hsep ⟨a - 1, by omega⟩ ⟨b, by omega⟩ hb (by simp only; omega)
  unfold xN zN
  rw [dif_pos (by omega), dif_pos (by omega)]
  simpa [show a - 1 + 1 = a by omega] using this

/-- Two label counts agree when the index sets agree on the entries below the level. -/
theorem labelCount_congr {n : ℕ} (P : Profile n) {A A' B B' : Finset ℕ} (L : ℤ)
    (hA : ∀ a, xN P a ≤ L → (a ∈ A ↔ a ∈ A')) (hB : ∀ b, zN P b ≤ L → (b ∈ B ↔ b ∈ B')) :
    labelCount P A B L = labelCount P A' B' L := by
  unfold labelCount
  have e1 : A.filter (fun a => xN P a ≤ L) = A'.filter (fun a => xN P a ≤ L) := by
    ext a; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨(hA a h.2).1 h.1, h.2⟩, fun h => ⟨(hA a h.2).2 h.1, h.2⟩⟩
  have e2 : B.filter (fun b => zN P b ≤ L) = B'.filter (fun b => zN P b ≤ L) := by
    ext b; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨(hB b h.2).1 h.1, h.2⟩, fun h => ⟨(hB b h.2).2 h.1, h.2⟩⟩
  rw [e1, e2]

/-- Label counts add over disjoint unions of index sets. -/
theorem labelCount_union {n : ℕ} (P : Profile n) {A A' B B' : Finset ℕ} (L : ℤ)
    (hA : Disjoint A A') (hB : Disjoint B B') :
    labelCount P (A ∪ A') (B ∪ B') L = labelCount P A B L + labelCount P A' B' L := by
  unfold labelCount
  rw [Finset.filter_union, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hA),
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hB)]
  push_cast
  ring

/-- Index sets all of whose labels exceed the level contribute nothing. -/
theorem labelCount_above {n : ℕ} (P : Profile n) {A B : Finset ℕ} (L : ℤ)
    (hA : ∀ a ∈ A, L < xN P a) (hB : ∀ b ∈ B, L < zN P b) : labelCount P A B L = 0 := by
  unfold labelCount
  rw [Finset.filter_false_of_mem (fun b hb => not_le.2 (hB b hb)),
    Finset.filter_false_of_mem (fun a ha => not_le.2 (hA a ha))]
  simp

/-- Index sets all of whose labels lie at or below the level contribute their size difference. -/
theorem labelCount_below {n : ℕ} (P : Profile n) {A B : Finset ℕ} (L : ℤ)
    (hA : ∀ a ∈ A, xN P a ≤ L) (hB : ∀ b ∈ B, zN P b ≤ L) :
    labelCount P A B L = (B.card : ℤ) - A.card := by
  unfold labelCount
  rw [Finset.filter_true_of_mem hB, Finset.filter_true_of_mem hA]

/-- **The height of a profile is the label count of its whole index range.** -/
theorem parent_height_count {n : ℕ} (P : Profile n) (k : ℤ) :
    height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) k =
      labelCount P (Finset.Icc 0 n) (Finset.Icc 0 n) k := by
  have hI : (Finset.range (n + 1)).image (Chain.skip (n + 1) 0) = Finset.Icc 0 n := by
    ext a
    rw [mem_image_skip (by omega) (by omega), Finset.mem_Icc]
    omega
  have e1 : ∀ i : Fin (n + 1), P.xi i = xN P (Chain.skip (n + 1) 0 i) - 0 := fun i => by
    have : Chain.skip (n + 1) 0 i = i := by unfold Chain.skip; split_ifs <;> omega
    rw [this, sub_zero]; unfold xN; rw [dif_pos i.2]
  have e2 : ∀ i : Fin (n + 1), P.zeta i = zN P (Chain.skip (n + 1) 0 i) - 0 := fun i => by
    have : Chain.skip (n + 1) 0 i = i := by unfold Chain.skip; split_ifs <;> omega
    rw [this, sub_zero]; unfold zN; rw [dif_pos i.2]
  have := height_skip_count P P (n + 1) 0 (n + 1) 0 0 e1 e2 k
  rw [hI, add_zero] at this
  exact this

end SkewRibbonPeriod
