-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/Windows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Empty.Bodies
import SkewGluing.Diagram
import SkewGluing.GaugeExampleFacts
import SkewGluing.CellSchur

/-!
# The ribbon diagram of a composition and the gluing of near concatenation

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `prop:empty-exit`): the ribbons `P_-`, `P_+` of the near words of a body sequence.

`ribCells c e r` is the ribbon with row lengths `c = (c_0, …, c_{k-1})`, top row in row `r` with
right end in column `e`: each row below ends in the leftmost column of the row above, so
consecutive rows overlap in one column.  `ribbonOf c` is the case `e = 0`, `r = 0`.  The ribbon of a
near concatenation `a ⊙ b` is the union of the ribbon of `a` and the ribbon of `b` placed in the
last row of `a`, immediately to the left of its last row (`ribCells_nearConcat`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset SkewGluing

/-- The cells of the ribbon with row lengths `c`, top row in row `r` and right end in column `e`. -/
def ribCells : List ℕ → ℤ → ℤ → Diagram
  | [], _, _ => ∅
  | c :: rest, e, r => ((Icc (e - c + 1) e).image fun j => (r, j)) ∪ ribCells rest (e - c + 1) (r + 1)

/-- The left end of the row below the last row of `c`: the right end of the next row. -/
def nextEnd : List ℕ → ℤ → ℤ
  | [], e => e
  | c :: rest, e => nextEnd rest (e - c + 1)

/-- The ribbon of a composition. -/
def ribbonOf (c : List ℕ) : Diagram := ribCells c 0 0

theorem ribCells_nil (e r : ℤ) : ribCells [] e r = ∅ := rfl

theorem mem_ribCells_row {c : ℕ} {rest : List ℕ} {e r i j : ℤ} :
    (i, j) ∈ ribCells (c :: rest) e r ↔
      (i = r ∧ e - c + 1 ≤ j ∧ j ≤ e) ∨ (i, j) ∈ ribCells rest (e - c + 1) (r + 1) := by
  simp only [ribCells, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro (⟨j', ⟨h1, h2⟩, rfl, rfl⟩ | h)
    · exact Or.inl ⟨rfl, h1, h2⟩
    · exact Or.inr h
  · rintro (⟨rfl, h1, h2⟩ | h)
    · exact Or.inl ⟨j, ⟨h1, h2⟩, rfl, rfl⟩
    · exact Or.inr h

theorem row_of_mem_ribCells : ∀ (c : List ℕ) (e r : ℤ) (x : ℤ × ℤ), x ∈ ribCells c e r →
    r ≤ x.1 ∧ x.1 < r + c.length := by
  intro c
  induction c with
  | nil => intro e r x hx; simp [ribCells] at hx
  | cons a t ih =>
    intro e r x hx
    obtain ⟨i, j⟩ := x
    rw [mem_ribCells_row] at hx
    rcases hx with ⟨rfl, _, _⟩ | hx
    · simp
    · have := ih _ _ _ hx
      simp only [List.length_cons] at this ⊢
      push_cast
      constructor <;> linarith [this.1, this.2]

/-- The ribbon has one cell per unit of the composition. -/
theorem card_ribCells : ∀ (c : List ℕ) (e r : ℤ), (∀ x ∈ c, 1 ≤ x) →
    (ribCells c e r).card = c.sum := by
  intro c
  induction c with
  | nil => intro e r _; simp [ribCells]
  | cons a t ih =>
    intro e r hc
    have ha : 1 ≤ a := hc a (by simp)
    unfold ribCells
    rw [Finset.card_union_of_disjoint, ih _ _ (fun x hx => hc x (by simp [hx])), List.sum_cons,
      Finset.card_image_of_injective _ (fun j j' h => by simpa using h), Int.card_Icc]
    · omega
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      have := row_of_mem_ribCells _ _ _ _ hx'
      simp at this

/-- **Gluing along near concatenation.**  The ribbon of `a ⊙ b` is the union of the ribbon of `a`
and the ribbon of `b` with top row in the last row of `a`, ending one column left of its last row. -/
theorem ribCells_nearConcat : ∀ (a b : List ℕ) (e r : ℤ), a ≠ [] →
    ribCells (a ⊙ b) e r =
      ribCells a e r ∪ ribCells b (nextEnd a e - 1) (r + a.length - 1) := by
  intro a
  induction a with
  | nil => intro b e r h; exact absurd rfl h
  | cons x t ih =>
    intro b e r _
    cases t with
    | nil =>
      cases b with
      | nil =>
        simp [ribCells, nearConcat, nextEnd]
      | cons y β =>
        have h1 : e - x + 1 - 1 - y + 1 = e - ((x : ℤ) + y) + 1 := by ring
        have h2 : r + ((0 + 1 : ℕ) : ℤ) - 1 = r := by push_cast; ring
        have h3 : r + 1 - 1 + 1 = r + 1 := by ring
        have h4 : nextEnd [x] e - 1 = e - x := by simp [nextEnd]
        simp only [nearConcat, List.length_cons, List.length_nil, h4, h2]
        ext ⟨i, j⟩
        simp only [mem_ribCells_row, Finset.mem_union, ribCells_nil, Finset.notMem_empty,
          or_false]
        have h5 : e - x - y + 1 = e - ((x : ℤ) + y) + 1 := by ring
        rw [h5]
        push_cast
        constructor
        · rintro (⟨h, h6, h7⟩ | h)
          · by_cases hj : e - x + 1 ≤ j
            · exact Or.inl ⟨h, hj, h7⟩
            · exact Or.inr (Or.inl ⟨h, h6, by omega⟩)
          · exact Or.inr (Or.inr h)
        · rintro (⟨h, h6, h7⟩ | ⟨h, h6, h7⟩ | h)
          · exact Or.inl ⟨h, by omega, h7⟩
          · exact Or.inl ⟨h, h6, by omega⟩
          · exact Or.inr h
    | cons x' α =>
      have hne : (x' :: α) ≠ [] := by simp
      have key := ih b (e - x + 1) (r + 1) hne
      have e1 : nextEnd (x :: x' :: α) e = nextEnd (x' :: α) (e - x + 1) := rfl
      have e2 : r + ((x :: x' :: α).length : ℤ) - 1 = r + 1 + ((x' :: α).length : ℤ) - 1 := by
        simp only [List.length_cons]; push_cast; ring
      rw [e1, e2]
      show ribCells (x :: (x' :: α ⊙ b)) e r = _
      rw [ribCells, key]
      exact (Finset.union_assoc _ _ _).symm

theorem col_le_ribCells : ∀ (c : List ℕ) (e r : ℤ), (∀ x ∈ c, 1 ≤ x) →
    ∀ x ∈ ribCells c e r, x.2 ≤ e := by
  intro c
  induction c with
  | nil => intro e r _ x hx; simp [ribCells] at hx
  | cons a t ih =>
    intro e r hc x hx
    obtain ⟨i, j⟩ := x
    have ha : 1 ≤ a := hc a (by simp)
    rw [mem_ribCells_row] at hx
    rcases hx with ⟨_, _, h⟩ | hx
    · exact h
    · have := ih (e - a + 1) (r + 1) (fun x hx => hc x (by simp [hx])) _ hx
      simp only at this ⊢
      omega

theorem mem_ribCells_top : ∀ (c : List ℕ) (e r : ℤ), (∀ x ∈ c, 1 ≤ x) → c ≠ [] →
    (r, e) ∈ ribCells c e r := by
  intro c e r hc hne
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have ha : 1 ≤ a := hc a (by simp)
  rw [mem_ribCells_row]
  exact Or.inl ⟨rfl, by omega, le_rfl⟩

/-- Adjacency within a diagram. -/
def adjIn (D : Diagram) (a b : ℤ × ℤ) : Prop := a ∈ D ∧ b ∈ D ∧ CellAdj a b

theorem adjIn_symm (D : Diagram) : Symmetric (adjIn D) := by
  intro a b ⟨h1, h2, h3⟩
  refine ⟨h2, h1, ?_⟩
  unfold CellAdj at h3 ⊢
  rw [abs_sub_comm b.1, abs_sub_comm b.2]
  exact h3

theorem rtg_row (D : Diagram) (r lo hi : ℤ) (h : ∀ j, lo ≤ j → j ≤ hi → (r, j) ∈ D) :
    ∀ n : ℕ, ∀ a : ℤ, lo ≤ a → a + n ≤ hi →
      Relation.ReflTransGen (adjIn D) (r, a) (r, a + n) := by
  intro n
  induction n with
  | zero => intro a _ _; simpa using Relation.ReflTransGen.refl
  | succ n ih =>
    intro a h1 h2
    have := ih a h1 (by push_cast at h2; omega)
    refine this.tail ⟨h _ (by omega) (by push_cast at h2; omega), ?_, ?_⟩
    · have := h (a + (n + 1 : ℕ)) (by omega) (by push_cast at h2 ⊢; omega)
      have e : a + ((n + 1 : ℕ) : ℤ) = a + n + 1 := by push_cast; ring
      rw [e] at this
      rw [e]
      exact this
    · unfold CellAdj
      simp
      
theorem hub_ribCells : ∀ (c : List ℕ) (e r : ℤ), (∀ x ∈ c, 1 ≤ x) → c ≠ [] →
    ∀ x ∈ ribCells c e r,
      Relation.ReflTransGen (adjIn (ribCells c e r)) x (r, e) := by
  intro c
  induction c with
  | nil => intro e r _ h; exact absurd rfl h
  | cons a t ih =>
    intro e r hc _ x hx
    obtain ⟨i, j⟩ := x
    have ha : 1 ≤ a := hc a (by simp)
    have hrow : ∀ j, e - a + 1 ≤ j → j ≤ e → (r, j) ∈ ribCells (a :: t) e r :=
      fun j h1 h2 => mem_ribCells_row.mpr (Or.inl ⟨rfl, h1, h2⟩)
    have hto : ∀ j, e - a + 1 ≤ j → j ≤ e →
        Relation.ReflTransGen (adjIn (ribCells (a :: t) e r)) (r, j) (r, e) := by
      intro j h1 h2
      have := rtg_row _ r (e - a + 1) e hrow (e - j).toNat j h1 (by omega)
      have e' : j + ((e - j).toNat : ℤ) = e := by omega
      rwa [e'] at this
    rw [mem_ribCells_row] at hx
    rcases hx with ⟨rfl, h1, h2⟩ | hx
    · exact hto j h1 h2
    · cases t with
      | nil => simp [ribCells] at hx
      | cons a' t' =>
        have hc' : ∀ x ∈ a' :: t', 1 ≤ x := fun x hx => hc x (by simp [hx])
        have h1 := ih (e - a + 1) (r + 1) hc' (by simp) (i, j) hx
        have hsub : ribCells (a' :: t') (e - a + 1) (r + 1) ⊆ ribCells (a :: a' :: t') e r := by
          intro y hy
          exact mem_ribCells_row.mpr (Or.inr hy)
        have h2 : Relation.ReflTransGen (adjIn (ribCells (a :: a' :: t') e r)) (i, j)
            (r + 1, e - a + 1) :=
          by
            have key : ∀ p q : ℤ × ℤ, Relation.ReflTransGen
                (adjIn (ribCells (a' :: t') (e - a + 1) (r + 1))) p q →
                Relation.ReflTransGen (adjIn (ribCells (a :: a' :: t') e r)) p q := by
              intro p q h
              induction h with
              | refl => exact Relation.ReflTransGen.refl
              | tail _ hb ih => exact ih.tail ⟨hsub hb.1, hsub hb.2.1, hb.2.2⟩
            exact key _ _ h1
        refine h2.trans ?_
        have hmem := mem_ribCells_top (a' :: t') (e - a + 1) (r + 1) hc' (by simp)
        refine Relation.ReflTransGen.head ⟨hsub hmem, hrow _ le_rfl (by omega), ?_⟩ (hto _ le_rfl (by omega))
        unfold CellAdj
        simp

/-- The ribbon of a composition with positive parts is edge-connected. -/
theorem isEdgeConnected_ribCells (c : List ℕ) (e r : ℤ) (hc : ∀ x ∈ c, 1 ≤ x) (hne : c ≠ []) :
    IsEdgeConnected (ribCells c e r) := by
  refine ⟨⟨(r, e), mem_ribCells_top c e r hc hne⟩, ?_⟩
  intro x hx y hy
  have h1 := hub_ribCells c e r hc hne x hx
  have h2 := hub_ribCells c e r hc hne y hy
  have : Std.Symm (adjIn (ribCells c e r)) := ⟨fun a b h => adjIn_symm _ h⟩
  have h2' := Std.Symm.symm _ _ h2
  exact h1.trans h2'

theorem ribCells_cons_sub (a : ℕ) (t : List ℕ) (e r : ℤ) :
    ribCells t (e - a + 1) (r + 1) ⊆ ribCells (a :: t) e r :=
  fun _ hy => mem_ribCells_row.mpr (Or.inr hy)

/-- The ribbon of a composition with positive parts is a skew diagram. -/
theorem isSkew_ribCells : ∀ (c : List ℕ) (e r : ℤ), (∀ x ∈ c, 1 ≤ x) → IsSkew (ribCells c e r) := by
  intro c
  induction c with
  | nil => intro e r _ x hx; simp [ribCells] at hx
  | cons a t ih =>
    intro e r hc x hx y hy hxy1 hxy2 i hi j hj
    have ha : 1 ≤ a := hc a (by simp)
    have hct : ∀ x ∈ t, 1 ≤ x := fun x hx => hc x (by simp [hx])
    obtain ⟨xi, xj⟩ := x
    obtain ⟨yi, yj⟩ := y
    simp only [Finset.mem_Icc] at hi hj
    simp only at hxy1 hxy2
    rw [mem_ribCells_row] at hx hy
    have hsk := ih (e - a + 1) (r + 1) hct
    have hcol := col_le_ribCells t (e - a + 1) (r + 1) hct
    have hrow := row_of_mem_ribCells t (e - a + 1) (r + 1)
    rcases hx with ⟨rfl, hx1, hx2⟩ | hx
    · rcases hy with ⟨hyi, hy1, hy2⟩ | hy
      · exact mem_ribCells_row.mpr (Or.inl ⟨by omega, by omega, by omega⟩)
      · have h1 := hcol _ hy
        simp only at h1
        have hj' : j = e - a + 1 := by omega
        subst hj'
        by_cases hir : i = xi
        · exact mem_ribCells_row.mpr (Or.inl ⟨hir, le_rfl, by omega⟩)
        · apply mem_ribCells_row.mpr (Or.inr _)
          cases t with
          | nil => simp [ribCells] at hy
          | cons a' t' =>
            have htop := mem_ribCells_top (a' :: t') (e - a + 1) (xi + 1) hct (by simp)
            refine hsk _ htop _ hy (by omega) (by omega) i ?_ _ ?_
            · simp only [Finset.mem_Icc]; omega
            · simp only [Finset.mem_Icc]; omega
    · rcases hy with ⟨hyi, hy1, hy2⟩ | hy
      · have := hrow _ hx
        simp only at this
        omega
      · exact mem_ribCells_row.mpr (Or.inr (hsk _ hx _ hy hxy1 hxy2 i
          (by simp only [Finset.mem_Icc]; omega) j (by simp only [Finset.mem_Icc]; omega)))

/-- The ribbon of a composition contains no `2 × 2` block. -/
theorem no_two_by_two_ribCells : ∀ (c : List ℕ) (e r : ℤ), (∀ x ∈ c, 1 ≤ x) →
    ∀ x ∈ ribCells c e r,
      ¬ (x + (0, 1) ∈ ribCells c e r ∧ x + (1, 0) ∈ ribCells c e r ∧
        x + (1, 1) ∈ ribCells c e r) := by
  intro c
  induction c with
  | nil => intro e r _ x hx; simp [ribCells] at hx
  | cons a t ih =>
    intro e r hc x hx ⟨h01, h10, h11⟩
    have ha : 1 ≤ a := hc a (by simp)
    have hct : ∀ x ∈ t, 1 ≤ x := fun x hx => hc x (by simp [hx])
    obtain ⟨i, j⟩ := x
    have hcol := col_le_ribCells t (e - a + 1) (r + 1) hct
    have hrow := row_of_mem_ribCells t (e - a + 1) (r + 1)
    simp only [Prod.mk_add_mk, add_zero] at h01 h10 h11
    rw [mem_ribCells_row] at hx h01 h10 h11
    rcases hx with ⟨rfl, hx1, hx2⟩ | hx
    · rcases h10 with ⟨h, _⟩ | h10
      · omega
      · rcases h11 with ⟨h, _⟩ | h11
        · omega
        · have := hcol _ h11
          simp only at this
          omega
    · have hi := hrow _ hx
      simp only at hi
      have h01' : (i, j + 1) ∈ ribCells t (e - a + 1) (r + 1) := by
        rcases h01 with ⟨h, _⟩ | h
        · omega
        · exact h
      have h10' : (i + 1, j) ∈ ribCells t (e - a + 1) (r + 1) := by
        rcases h10 with ⟨h, _⟩ | h
        · omega
        · exact h
      have h11' : (i + 1, j + 1) ∈ ribCells t (e - a + 1) (r + 1) := by
        rcases h11 with ⟨h, _⟩ | h
        · omega
        · exact h
      exact ih (e - a + 1) (r + 1) hct (i, j) hx
        ⟨by simpa using h01', by simpa using h10', by simpa using h11'⟩

/-- **The ribbon of a composition** with positive parts is a ribbon in the sense of
`GaugeExample.IsRibbon`, of area the sum of the parts. -/
theorem isRibbon_ribbonOf (c : List ℕ) (hc : ∀ x ∈ c, 1 ≤ x) (hne : c ≠ []) :
    GaugeExample.IsRibbon (ribbonOf c) ∧ (ribbonOf c).card = c.sum :=
  ⟨⟨⟨isSkew_ribCells c 0 0 hc, isEdgeConnected_ribCells c 0 0 hc hne⟩,
    no_two_by_two_ribCells c 0 0 hc⟩, card_ribCells c 0 0 hc⟩

theorem nextEnd_append_singleton : ∀ (l : List ℕ) (x : ℕ) (e : ℤ),
    nextEnd (l ++ [x]) e = nextEnd l e - x + 1 := by
  intro l
  induction l with
  | nil => intro x e; simp [nextEnd]
  | cons a t ih => intro x e; simp only [List.cons_append, nextEnd]; rw [ih]

/-- The columns of row `r + i` of a ribbon. -/
theorem rowCols_ribCells : ∀ (c : List ℕ) (e r : ℤ) (i : ℕ), i < c.length →
    rowCols (ribCells c e r) (r + i) =
      Icc (nextEnd (c.take (i + 1)) e) (nextEnd (c.take i) e) := by
  intro c
  induction c with
  | nil => intro e r i hi; simp at hi
  | cons x t ih =>
    intro e r i hi
    ext b
    rw [mem_rowCols, mem_ribCells_row, Finset.mem_Icc]
    cases i with
    | zero =>
      have h0 : (nextEnd (List.take 1 (x :: t)) e) = e - x + 1 := by simp [nextEnd]
      have h1 : (nextEnd (List.take 0 (x :: t)) e) = e := by simp [nextEnd]
      rw [h0, h1]
      simp only [Nat.cast_zero, add_zero]
      constructor
      · rintro (h | h)
        · exact ⟨h.2.1, h.2.2⟩
        · have := row_of_mem_ribCells _ _ _ _ h
          simp at this
      · rintro ⟨h1, h2⟩; exact Or.inl ⟨trivial, h1, h2⟩
    | succ k =>
      have hk : k < t.length := by simpa using hi
      have e1 : r + ((k + 1 : ℕ) : ℤ) = (r + 1) + (k : ℤ) := by push_cast; ring
      rw [e1]
      have hih := ih (e - x + 1) (r + 1) k hk
      have hmem : ((r + 1) + (k : ℤ), b) ∈ ribCells t (e - x + 1) (r + 1) ↔
          b ∈ rowCols (ribCells t (e - x + 1) (r + 1)) ((r + 1) + (k : ℤ)) := mem_rowCols.symm
      rw [hih, Finset.mem_Icc] at hmem
      simp only [List.take_succ_cons, nextEnd]
      constructor
      · rintro (⟨h, _⟩ | h)
        · omega
        · exact hmem.mp h
      · intro h; exact Or.inr (hmem.mpr h)

theorem rowCols_ribCells_of_ge : ∀ (c : List ℕ) (e r a : ℤ), r + c.length ≤ a →
    rowCols (ribCells c e r) a = ∅ := by
  intro c e r a h
  ext b
  rw [mem_rowCols]
  simp only [Finset.notMem_empty, iff_false]
  intro hb
  have := row_of_mem_ribCells _ _ _ _ hb
  simp at this
  omega

theorem rowCols_ribCells_of_lt : ∀ (c : List ℕ) (e r a : ℤ), a < r →
    rowCols (ribCells c e r) a = ∅ := by
  intro c e r a h
  ext b
  rw [mem_rowCols]
  simp only [Finset.notMem_empty, iff_false]
  intro hb
  have := row_of_mem_ribCells _ _ _ _ hb
  simp at this
  omega

theorem rowSet_ribCells (c : List ℕ) (e r : ℤ) (hc : ∀ x ∈ c, 1 ≤ x) :
    rowSet (ribCells c e r) = Finset.Ico r (r + c.length) := by
  ext a
  rw [mem_rowSet, Finset.mem_Ico]
  constructor
  · rintro ⟨b, hb⟩
    rw [mem_rowCols] at hb
    have := row_of_mem_ribCells _ _ _ _ hb
    simp at this
    exact this
  · rintro ⟨h1, h2⟩
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, a = r + i := ⟨(a - r).toNat, by omega⟩
    have hi : i < c.length := by omega
    rw [rowCols_ribCells c e r i hi]
    have h3 : nextEnd (c.take (i + 1)) e ≤ nextEnd (c.take i) e := by
      have hct : c.take (i + 1) = c.take i ++ [c.get ⟨i, hi⟩] := by
        rw [List.take_succ]
        rw [List.getElem?_eq_getElem hi]; rfl
      rw [hct, nextEnd_append_singleton]
      have := hc (c.get ⟨i, hi⟩) (List.get_mem c ⟨i, hi⟩)
      omega
    exact ⟨nextEnd (c.take i) e, Finset.mem_Icc.mpr ⟨h3, le_rfl⟩⟩

theorem nextEnd_take_succ (c : List ℕ) (e : ℤ) (i : ℕ) (hi : i < c.length) :
    nextEnd (c.take (i + 1)) e = nextEnd (c.take i) e - c.get ⟨i, hi⟩ + 1 := by
  have hct : c.take (i + 1) = c.take i ++ [c.get ⟨i, hi⟩] := by
    rw [List.take_succ]
    rw [List.getElem?_eq_getElem hi]; rfl
  rw [hct, nextEnd_append_singleton]

theorem rowLength_ribCells (c : List ℕ) (e r : ℤ) (hc : ∀ x ∈ c, 1 ≤ x) (i : ℕ)
    (hi : i < c.length) : rowLength (ribCells c e r) (r + i) = c.get ⟨i, hi⟩ := by
  unfold rowLength
  rw [rowCols_ribCells c e r i hi, Int.card_Icc, nextEnd_take_succ c e i hi]
  have := hc (c.get ⟨i, hi⟩) (List.get_mem c ⟨i, hi⟩)
  omega

theorem rowOverlap_ribCells (c : List ℕ) (e r : ℤ) (hc : ∀ x ∈ c, 1 ≤ x) (i : ℕ)
    (hi : i + 1 < c.length) : rowOverlap (ribCells c e r) (r + i) = 1 := by
  unfold rowOverlap
  have hi0 : i < c.length := by omega
  have e1 : r + (i : ℤ) + 1 = r + ((i + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e1, rowCols_ribCells c e r i hi0, rowCols_ribCells c e r (i + 1) hi]
  have h1 := nextEnd_take_succ c e i hi0
  have h2 := nextEnd_take_succ c e (i + 1) hi
  have h3 := hc (c.get ⟨i, hi0⟩) (List.get_mem c ⟨i, hi0⟩)
  have h4 := hc (c.get ⟨i + 1, hi⟩) (List.get_mem c ⟨i + 1, hi⟩)
  have : Icc (nextEnd (c.take (i + 1)) e) (nextEnd (c.take i) e) ∩
      Icc (nextEnd (c.take (i + 1 + 1)) e) (nextEnd (c.take (i + 1)) e) =
      {nextEnd (c.take (i + 1)) e} := by
    ext b
    simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]
    omega
  rw [this, Finset.card_singleton]

theorem topRow_ribCells (c : List ℕ) (e r : ℤ) (hc : ∀ x ∈ c, 1 ≤ x) (hne : c ≠ []) :
    topRow (ribCells c e r) = r := by
  have hlen : 0 < c.length := List.length_pos_of_ne_nil hne
  unfold topRow
  have hne' : (rowSet (ribCells c e r)).Nonempty := by
    rw [rowSet_ribCells c e r hc]; exact ⟨r, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  rw [dif_pos hne']
  have hmem : ∀ y, y ∈ rowSet (ribCells c e r) ↔ r ≤ y ∧ y < r + c.length := by
    intro y; rw [rowSet_ribCells c e r hc, Finset.mem_Ico]
  apply le_antisymm
  · exact Finset.min'_le _ _ ((hmem r).mpr ⟨le_rfl, by omega⟩)
  · exact Finset.le_min' _ _ _ (fun y hy => ((hmem y).mp hy).1)

theorem numRows_ribCells (c : List ℕ) (e r : ℤ) (hc : ∀ x ∈ c, 1 ≤ x) :
    numRows (ribCells c e r) = c.length := by
  unfold numRows
  rw [rowSet_ribCells c e r hc, Int.card_Ico]
  omega

/-- **The Jacobi--Trudi function of a ribbon.**  The skew Schur function of the ribbon of a
composition `c` is the Jacobi--Trudi function of the profile with row lengths `c` and all
overlaps minus one equal to zero. -/
theorem cellSchur_ribbonOf (c : List ℕ) (hc : ∀ x ∈ c, 1 ≤ x) (hne : c ≠ []) :
    ∃ (n : ℕ) (P : Profile n), cellSchur (ribbonOf c) = P.schur ∧ n + 1 = c.length ∧
      (∀ i : Fin (n + 1), (P.r i : ℕ) = c.getD i 0) ∧ ∀ j : Fin n, P.g j = 0 := by
  have hD : IsConnectedSkew (ribbonOf c) :=
    ⟨isSkew_ribCells c 0 0 hc, isEdgeConnected_ribCells c 0 0 hc hne⟩
  have hspec := cellProfile_spec hD
  have hs := cellSchur_of_isConnectedSkew hD
  have htop := topRow_ribCells c 0 0 hc hne
  have hnum := numRows_ribCells c 0 0 hc
  unfold ribbonOf at hspec hs
  rw [htop, hnum] at hspec
  generalize cellProfile (ribCells c 0 0) = pr at hspec hs
  obtain ⟨n, P⟩ := pr
  obtain ⟨h1, h2, h3⟩ := hspec
  simp only at h1 h2 h3 hs
  refine ⟨n, P, hs, h1, fun i => ?_, fun j => ?_⟩
  · have hi : (i : ℕ) < c.length := by omega
    have := rowLength_ribCells c 0 0 hc i hi
    rw [zero_add] at this
    rw [h2 i, zero_add, this, List.getD_eq_getElem _ _ hi]
    rfl
  · have hj : (j : ℕ) + 1 < c.length := by have := j.2; omega
    have := h3 j
    have h5 := rowOverlap_ribCells c 0 0 hc j hj
    rw [zero_add] at this h5
    omega

/-- For a profile with all overlaps one (`g = 0`), the beta lists are the suffix sums of the row
lengths: `ζ_i = ∑_{k > i} r_k`, `ξ_i = ζ_i + r_i`. -/
theorem zeta_of_g_zero {n : ℕ} (P : Profile n) (hg : ∀ j, P.g j = 0) (i : Fin (n + 1)) :
    P.zeta i = ∑ k : Fin n, if i.val ≤ k.val then (P.r k.succ : ℤ) else 0 := by
  unfold Profile.zeta
  simp [hg]

end SkewRibbonPeriod
