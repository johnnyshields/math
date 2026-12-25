/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Components.Factorization

/-!
# Placements of components

A diagram is *reduced* when its occupied rows and its occupied columns are initial intervals:
one representative for each class under translation and insertion or deletion of empty rows and
columns, the convention of `sec:components`.  Every skew diagram compresses to a reduced one
with the same skew Schur function, and the reduced skew diagrams are exactly the diagonal
concatenations, from southwest to northeast, of lists of reduced connected skew diagrams, each
obtained from one list only.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing

variable {D C R : Diagram}

/-- The occupied rows. -/
def rowSet (D : Diagram) : Finset ℤ := D.image Prod.fst

/-- The occupied columns. -/
def colSet (D : Diagram) : Finset ℤ := D.image Prod.snd

/-- The number of occupied rows. -/
def nRows (D : Diagram) : ℕ := (rowSet D).card

/-- The number of occupied columns. -/
def nCols (D : Diagram) : ℕ := (colSet D).card

/-- The occupied rows and columns are initial intervals. -/
def IsReduced (D : Diagram) : Prop :=
  rowSet D = Ico 0 (nRows D : ℤ) ∧ colSet D = Ico 0 (nCols D : ℤ)

/-- A reduced connected skew diagram: a connected shape up to translation. -/
def IsShape (C : Diagram) : Prop := IsConnectedSkew C ∧ IsReduced C

theorem mem_rowSet {i : ℤ} : i ∈ rowSet D ↔ ∃ x ∈ D, x.1 = i := mem_image

theorem mem_colSet {j : ℤ} : j ∈ colSet D ↔ ∃ x ∈ D, x.2 = j := mem_image

theorem rowSet_translate (v : ℤ × ℤ) (D : Diagram) :
    rowSet (SkewGluing.translate v D) = (rowSet D).image (· + v.1) := by
  unfold rowSet SkewGluing.translate
  rw [image_image, image_image]
  rfl

theorem colSet_translate (v : ℤ × ℤ) (D : Diagram) :
    colSet (SkewGluing.translate v D) = (colSet D).image (· + v.2) := by
  unfold colSet SkewGluing.translate
  rw [image_image, image_image]
  rfl

theorem card_translate (v : ℤ × ℤ) (D : Diagram) : (SkewGluing.translate v D).card = D.card :=
  card_image_of_injective _ (add_left_injective v)

theorem rowSet_union (A B : Diagram) : rowSet (A ∪ B) = rowSet A ∪ rowSet B := image_union _ _

theorem colSet_union (A B : Diagram) : colSet (A ∪ B) = colSet A ∪ colSet B := image_union _ _

theorem isReduced_of_eq {a b : ℕ} (h1 : rowSet D = Ico 0 (a : ℤ)) (h2 : colSet D = Ico 0 (b : ℤ)) :
    IsReduced D := by
  have ha : nRows D = a := by rw [nRows, h1, Int.card_Ico, sub_zero, Int.toNat_natCast]
  have hb : nCols D = b := by rw [nCols, h2, Int.card_Ico, sub_zero, Int.toNat_natCast]
  exact ⟨by rw [ha, h1], by rw [hb, h2]⟩

/-! ### Gluing two diagrams corner to corner -/

/-- Place `C` southwest of `R`, with no empty row or column between. -/
def glue (C R : Diagram) : Diagram :=
  SkewGluing.translate ((nRows R : ℤ), 0) C ∪ SkewGluing.translate (0, (nCols C : ℤ)) R

/-- The diagonal concatenation of a list, its head being the southwest-most. -/
def glueList (L : List Diagram) : Diagram := L.foldr glue ∅

@[simp] theorem glueList_nil : glueList [] = ∅ := rfl

@[simp] theorem glueList_cons (C : Diagram) (L : List Diagram) :
    glueList (C :: L) = glue C (glueList L) := rfl

theorem mem_glue_left (hC : IsReduced C) {x : ℤ × ℤ}
    (hx : x ∈ SkewGluing.translate ((nRows R : ℤ), 0) C) :
    (nRows R : ℤ) ≤ x.1 ∧ x.1 < nRows R + nRows C ∧ 0 ≤ x.2 ∧ x.2 < nCols C := by
  rw [mem_translate] at hx
  have h1 : x.1 - (nRows R : ℤ) ∈ rowSet C := mem_rowSet.2 ⟨_, hx, rfl⟩
  have h2 : x.2 - 0 ∈ colSet C := mem_colSet.2 ⟨_, hx, rfl⟩
  rw [hC.1, mem_Ico] at h1
  rw [hC.2, mem_Ico] at h2
  omega

theorem mem_glue_right (hR : IsReduced R) {x : ℤ × ℤ}
    (hx : x ∈ SkewGluing.translate (0, (nCols C : ℤ)) R) :
    0 ≤ x.1 ∧ x.1 < nRows R ∧ (nCols C : ℤ) ≤ x.2 ∧ x.2 < nCols C + nCols R := by
  rw [mem_translate] at hx
  have h1 : x.1 - 0 ∈ rowSet R := mem_rowSet.2 ⟨_, hx, rfl⟩
  have h2 : x.2 - (nCols C : ℤ) ∈ colSet R := mem_colSet.2 ⟨_, hx, rfl⟩
  rw [hR.1, mem_Ico] at h1
  rw [hR.2, mem_Ico] at h2
  omega

theorem glue_disjoint (hC : IsReduced C) (hR : IsReduced R) :
    Disjoint (SkewGluing.translate ((nRows R : ℤ), 0) C) (SkewGluing.translate (0, (nCols C : ℤ)) R) := by
  refine disjoint_left.2 fun x hx hy => ?_
  have h1 := mem_glue_left hC hx
  have h2 := mem_glue_right hR hy
  omega

theorem glue_not_adj (hC : IsReduced C) (hR : IsReduced R) :
    ∀ a ∈ SkewGluing.translate ((nRows R : ℤ), 0) C, ∀ b ∈ SkewGluing.translate (0, (nCols C : ℤ)) R,
      ¬ CellAdj a b := by
  intro a ha b hb h
  have h1 := mem_glue_left hC ha
  have h2 := mem_glue_right hR hb
  rw [cellAdj_iff] at h
  omega

theorem image_add_Ico_zero (a : ℕ) (b : ℕ) :
    (Ico (0 : ℤ) a).image (· + (b : ℤ)) = Ico (b : ℤ) (a + b) := by
  rw [image_add_right_Ico, zero_add]

theorem rowSet_glue (hC : IsReduced C) (hR : IsReduced R) :
    rowSet (glue C R) = Ico 0 ((nRows R : ℤ) + nRows C) := by
  rw [glue, rowSet_union, rowSet_translate, rowSet_translate, hC.1, hR.1,
    image_add_Ico_zero]
  simp only [add_zero, image_id']
  rw [union_comm, add_comm (nRows C : ℤ), Ico_union_Ico_eq_Ico (by omega) (by omega)]

theorem colSet_glue (hC : IsReduced C) (hR : IsReduced R) :
    colSet (glue C R) = Ico 0 ((nCols C : ℤ) + nCols R) := by
  rw [glue, colSet_union, colSet_translate, colSet_translate, hC.2, hR.2,
    image_add_Ico_zero]
  simp only [add_zero, image_id']
  rw [add_comm (nCols R : ℤ), Ico_union_Ico_eq_Ico (by omega) (by omega)]

theorem nRows_glue (hC : IsReduced C) (hR : IsReduced R) :
    nRows (glue C R) = nRows R + nRows C := by
  rw [nRows, rowSet_glue hC hR, Int.card_Ico]
  omega

theorem nCols_glue (hC : IsReduced C) (hR : IsReduced R) :
    nCols (glue C R) = nCols C + nCols R := by
  rw [nCols, colSet_glue hC hR, Int.card_Ico]
  omega

theorem isReduced_glue (hC : IsReduced C) (hR : IsReduced R) : IsReduced (glue C R) := by
  refine ⟨?_, ?_⟩
  · rw [rowSet_glue hC hR, nRows_glue hC hR, Nat.cast_add]
  · rw [colSet_glue hC hR, nCols_glue hC hR, Nat.cast_add]

theorem isSkew_glue (hC : IsReduced C) (hR : IsReduced R) (sC : IsSkew C) (sR : IsSkew R) :
    IsSkew (glue C R) := by
  intro x hx y hy h1 h2 i hi j hj
  rw [glue, mem_union] at hx hy ⊢
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact .inl ((isSkew_translate _ sC) x hx y hy h1 h2 i hi j hj)
  · have a := mem_glue_left hC hx
    have b := mem_glue_right hR hy
    omega
  · have a := mem_glue_right hR hx
    have b := mem_glue_left hC hy
    omega
  · exact .inr ((isSkew_translate _ sR) x hx y hy h1 h2 i hi j hj)

theorem cellSchur_glue (hC : IsReduced C) (hR : IsReduced R) :
    cellSchur (glue C R) = cellSchur C * cellSchur R := by
  rw [glue, cellSchur_union (glue_disjoint hC hR) (glue_not_adj hC hR), cellSchur_translate,
    cellSchur_translate]

theorem isReduced_empty : IsReduced ∅ := by
  simp [IsReduced, rowSet, colSet, nRows, nCols]

theorem glueList_spec : ∀ {L : List Diagram}, (∀ C ∈ L, IsShape C) →
    IsReduced (glueList L) ∧ IsSkew (glueList L) ∧
      cellSchur (glueList L) = (L.map cellSchur).prod
  | [], _ => ⟨isReduced_empty, fun x hx => by simp at hx, by simp [cellSchur_empty]⟩
  | C :: L, h => by
    obtain ⟨h1, h2, h3⟩ := glueList_spec fun C' hC' => h C' (List.mem_cons_of_mem _ hC')
    have hC := h C List.mem_cons_self
    refine ⟨isReduced_glue hC.2 h1, isSkew_glue hC.2 h1 hC.1.1 h2, ?_⟩
    rw [glueList_cons, cellSchur_glue hC.2 h1, h3, List.map_cons, List.prod_cons]

/-! ### Uniqueness of the list -/

theorem IsShape.nonempty (hC : IsShape C) : C.Nonempty := hC.1.2.1

theorem IsShape.exists_col_zero (hC : IsShape C) : ∃ x ∈ C, x.2 = 0 := by
  have : (0 : ℤ) ∈ colSet C := by
    rw [hC.2.2, mem_Ico]
    have : 0 < nCols C := card_pos.2 (hC.nonempty.image _)
    omega
  exact mem_colSet.1 this

/-- A nonempty edge-connected part of a diagram with no edge to the rest is a component. -/
theorem mem_edgeComponents_union_left {A B : Diagram} (hA : IsEdgeConnected A)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, ¬ CellAdj a b) : A ∈ edgeComponents (A ∪ B) := by
  rw [edgeComponents_union hadj, edgeComponents_eq_singleton hA]
  exact mem_union_left _ (mem_singleton_self _)

theorem glue_injective {C C' R R' : Diagram} (hC : IsShape C) (hC' : IsShape C')
    (hR : IsReduced R) (hR' : IsReduced R') (h : glue C R = glue C' R') : C = C' ∧ R = R' := by
  set A := SkewGluing.translate ((nRows R : ℤ), 0) C with hA
  set A' := SkewGluing.translate ((nRows R' : ℤ), 0) C' with hA'
  have mem : ∀ {C R : Diagram}, IsShape C → IsReduced R →
      SkewGluing.translate ((nRows R : ℤ), 0) C ∈ edgeComponents (glue C R) := by
    intro C R hC hR
    exact mem_edgeComponents_union_left (isConnectedSkew_translate _ hC.1).2
      (glue_not_adj hC.2 hR)
  have h1 : A ∈ edgeComponents (glue C R) := mem hC hR
  have h2 : A' ∈ edgeComponents (glue C R) := h ▸ mem hC' hR'
  -- both contain every cell of the first column
  have col0 : ∀ {C R : Diagram}, IsShape C → IsReduced R → ∀ x ∈ glue C R, x.2 = 0 →
      x ∈ SkewGluing.translate ((nRows R : ℤ), 0) C := by
    intro C R hC hR x hx h0
    rcases mem_union.1 hx with hx | hx
    · exact hx
    · have := mem_glue_right hR hx
      have : 0 < nCols C := card_pos.2 (hC.nonempty.image _)
      omega
  have hAA : A = A' := by
    obtain ⟨x, hx, hx0⟩ := hC.exists_col_zero
    have hxA : x + ((nRows R : ℤ), 0) ∈ A := by
      rw [hA, mem_translate, add_sub_cancel_right]
      exact hx
    have hxA' : x + ((nRows R : ℤ), 0) ∈ A' := by
      refine col0 hC' hR' _ (h ▸ mem_union_left _ hxA) (by simpa using hx0)
    rw [component_eq_of_mem h1 hxA, component_eq_of_mem h2 hxA']
  have hrows : nRows R = nRows R' ∧ C = C' := by
    have e : rowSet A = rowSet A' := by rw [hAA]
    have e2 : ∀ (C : Diagram), IsShape C → ∀ n : ℕ,
        rowSet (SkewGluing.translate ((n : ℤ), 0) C) = Ico (n : ℤ) (nRows C + n) := by
      intro C hC n
      rw [rowSet_translate, hC.2.1, image_add_Ico_zero]
    rw [hA, hA', e2 C hC, e2 C' hC'] at e
    have p : 0 < nRows C := card_pos.2 (hC.nonempty.image _)
    have p' : 0 < nRows C' := card_pos.2 (hC'.nonempty.image _)
    have a := (Finset.ext_iff.1 e (nRows R : ℤ))
    have b := (Finset.ext_iff.1 e (nRows R' : ℤ))
    simp only [mem_Ico] at a b
    have hn : nRows R = nRows R' := by omega
    refine ⟨hn, ?_⟩
    have : A = SkewGluing.translate ((nRows R : ℤ), 0) C' := by rw [hAA, hA', hn]
    exact translate_injective' _ (hA ▸ this)
  obtain ⟨hn, rfl⟩ := hrows
  refine ⟨rfl, ?_⟩
  have key : ∀ R : Diagram, IsReduced R → SkewGluing.translate (0, (nCols C : ℤ)) R
      = glue C R \ SkewGluing.translate ((nRows R : ℤ), 0) C := by
    intro R hR
    rw [glue, union_sdiff_left, sdiff_eq_self_of_disjoint (glue_disjoint hC.2 hR).symm]
  have : SkewGluing.translate (0, (nCols C : ℤ)) R = SkewGluing.translate (0, (nCols C : ℤ)) R' := by
    rw [key R hR, key R' hR', h, hn]
  exact translate_injective' _ this

theorem glueList_injective : ∀ {L L' : List Diagram}, (∀ C ∈ L, IsShape C) →
    (∀ C ∈ L', IsShape C) → glueList L = glueList L' → L = L' := by
  have ne : ∀ (C : Diagram) (L : List Diagram), IsShape C → glueList (C :: L) ≠ ∅ := by
    intro C L hC h
    rw [glueList_cons, glue, union_eq_empty] at h
    exact hC.nonempty.ne_empty (image_eq_empty.1 h.1)
  intro L
  induction L with
  | nil =>
    rintro (_ | ⟨C, L'⟩) _ h' e
    · rfl
    · exact absurd e.symm (ne C L' (h' C List.mem_cons_self))
  | cons C L ih =>
    rintro (_ | ⟨C', L'⟩) h h' e
    · exact absurd e (ne C L (h C List.mem_cons_self))
    · have t : ∀ X ∈ L, IsShape X := fun X hX => h X (List.mem_cons_of_mem _ hX)
      have t' : ∀ X ∈ L', IsShape X := fun X hX => h' X (List.mem_cons_of_mem _ hX)
      obtain ⟨a, b⟩ := glue_injective (h C List.mem_cons_self) (h' C' List.mem_cons_self)
        (glueList_spec t).1 (glueList_spec t').1 e
      rw [a, ih t t' b]

/-! ### Existence of the list -/

/-- The rows and the columns of an edge-connected diagram are intervals. -/
theorem mem_image_of_between {A : Diagram} (hA : IsEdgeConnected A)
    (f : ℤ × ℤ → ℤ) (hf : ∀ a b, CellAdj a b → |f a - f b| ≤ 1) {x y : ℤ × ℤ} (hx : x ∈ A)
    (hy : y ∈ A) {k : ℤ} (h1 : f x ≤ k) (h2 : k ≤ f y) : k ∈ A.image f := by
  have walk : ∀ z, Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ CellAdj a b) x z →
      f x ≤ k → k ≤ f z → k ∈ A.image f := by
    intro z hz
    induction hz with
    | refl =>
      intro a b
      exact mem_image.2 ⟨x, hx, le_antisymm a b⟩
    | @tail b c _ hbc ih =>
      intro a hk
      by_cases hb : k ≤ f b
      · exact ih a hb
      · have := abs_le.1 (hf b c hbc.2.2)
        exact mem_image.2 ⟨c, hbc.2.1, by omega⟩
  exact walk y (hA.2 x hx y hy) h1 h2

theorem abs_fst_le_of_adj (a b : ℤ × ℤ) (h : CellAdj a b) : |a.1 - b.1| ≤ 1 := by
  rw [cellAdj_iff] at h
  rw [abs_le]
  omega

theorem abs_snd_le_of_adj (a b : ℤ × ℤ) (h : CellAdj a b) : |a.2 - b.2| ≤ 1 := by
  rw [cellAdj_iff] at h
  rw [abs_le]
  omega

/-- A finite set of integers closed under betweenness is an interval `Ico`. -/
theorem eq_Ico_of_ordConnected {s : Finset ℤ} (hs : s.Nonempty)
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ k, a ≤ k → k ≤ b → k ∈ s) :
    s = Ico (s.min' hs) (s.min' hs + s.card) := by
  have e : s = Icc (s.min' hs) (s.max' hs) := by
    ext k
    rw [mem_Icc]
    exact ⟨fun hk => ⟨min'_le _ _ hk, le_max' _ _ hk⟩,
      fun hk => h _ (min'_mem _ _) _ (max'_mem _ _) k hk.1 hk.2⟩
  have hle : s.min' hs ≤ s.max' hs := min'_le _ _ (max'_mem _ _)
  have hc : (s.card : ℤ) = s.max' hs + 1 - s.min' hs := by
    have := congrArg card e
    rw [Int.card_Icc] at this
    omega
  conv_lhs => rw [e]
  ext k
  rw [mem_Icc, mem_Ico]
  omega

theorem exists_glueList (hD : IsSkew D) (hr : IsReduced D) :
    ∃ L : List Diagram, (∀ C ∈ L, IsShape C) ∧ glueList L = D := by
  induction hn : D.card using Nat.strong_induction_on generalizing D with
  | _ n ih =>
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨[], by simp, rfl⟩
  have hnc : 0 < nCols D := card_pos.2 (hne.image _)
  obtain ⟨x0, hx0, hx00⟩ : ∃ x ∈ D, x.2 = 0 := by
    have : (0 : ℤ) ∈ colSet D := by rw [hr.2, mem_Ico]; omega
    exact mem_colSet.1 this
  classical
  set A := D.filter fun y => DiagReach D x0 y with hAdef
  have hA : A ∈ edgeComponents D := mem_edgeComponents.2 ⟨x0, hx0, rfl⟩
  have hAD : A ⊆ D := component_subset hA
  have hx0A : x0 ∈ A := mem_filter.2 ⟨hx0, Relation.ReflTransGen.refl⟩
  have hAc : IsConnectedSkew A := isConnectedSkew_component hD hA
  set B := D \ A with hBdef
  have hBsk : IsSkew B := isSkew_sdiff_component hD hA
  -- no cell of `B` lies in a row or a column of `A`
  have sep : ∀ b ∈ B, b.1 ∉ rowSet A ∧ b.2 ∉ colSet A := by
    intro b hb
    obtain ⟨hbD, hbA⟩ := mem_sdiff.1 hb
    have join : ∀ a ∈ A, ¬ DiagReach D a b := by
      intro a ha h
      exact hbA (mem_filter.2 ⟨hbD, (mem_filter.1 ha).2.trans h⟩)
    constructor
    · intro h
      obtain ⟨a, ha, e⟩ := mem_rowSet.1 h
      rcases le_total a.2 b.2 with hc | hc
      · exact join a ha (hD.reach_rect (hAD ha) hbD e.le hc (by omega) (by omega) hc le_rfl)
      · have := hD.reach_rect hbD (hAD ha) e.ge hc (i := a.1) (j := a.2) (by omega) le_rfl hc
          le_rfl
        exact join a ha this.symm
    · intro h
      obtain ⟨a, ha, e⟩ := mem_colSet.1 h
      have := hD.reach_col (a := a.1) (b := b.1) (c := a.2) (hAD ha) (by rw [e]; exact hbD)
      rw [e] at this
      exact join a ha (by rw [show a = (a.1, b.2) from Prod.ext rfl e]; exact this)
  -- every cell of `B` is strictly northeast of every cell of `A`
  have colI : ∀ k, ∀ a ∈ A, ∀ b ∈ A, a.2 ≤ k → k ≤ b.2 → k ∈ colSet A := fun k a ha b hb =>
    mem_image_of_between hAc.2 Prod.snd abs_snd_le_of_adj ha hb
  have rowI : ∀ k, ∀ a ∈ A, ∀ b ∈ A, a.1 ≤ k → k ≤ b.1 → k ∈ rowSet A := fun k a ha b hb =>
    mem_image_of_between hAc.2 Prod.fst abs_fst_le_of_adj ha hb
  have hcolD : ∀ x ∈ D, 0 ≤ x.2 ∧ x.2 < nCols D := fun x hx => by
    have : x.2 ∈ colSet D := mem_colSet.2 ⟨x, hx, rfl⟩
    rwa [hr.2, mem_Ico] at this
  have hrowD : ∀ x ∈ D, 0 ≤ x.1 ∧ x.1 < nRows D := fun x hx => by
    have : x.1 ∈ rowSet D := mem_rowSet.2 ⟨x, hx, rfl⟩
    rwa [hr.1, mem_Ico] at this
  have ne : ∀ a ∈ A, ∀ b ∈ B, a.2 < b.2 ∧ b.1 < a.1 := by
    intro a ha b hb
    have hbD := (mem_sdiff.1 hb).1
    have hcol : a.2 < b.2 := by
      by_contra hc
      exact (sep b hb).2 (colI b.2 x0 hx0A a ha (by have := hcolD b hbD; omega) (by omega))
    refine ⟨hcol, ?_⟩
    by_contra hc
    have hrow : a.1 ≤ b.1 := not_lt.1 hc
    have := hD.reach_rect (hAD ha) hbD hrow hcol.le hrow le_rfl hcol.le le_rfl
    exact (mem_sdiff.1 hb).2 (mem_filter.2 ⟨hbD, (mem_filter.1 ha).2.trans this⟩)
  have hAne : A.Nonempty := ⟨x0, hx0A⟩
  have hArow : (rowSet A).Nonempty := hAne.image _
  have hAcol : (colSet A).Nonempty := hAne.image _
  set r := nRows B with hrdef
  set c := nCols A with hcdef
  -- the columns of `A` are `0, …, c - 1`
  have ecol : colSet A = Ico 0 (c : ℤ) := by
    have h := eq_Ico_of_ordConnected hAcol fun a ha b hb k h1 h2 => by
      obtain ⟨a', ha', rfl⟩ := mem_colSet.1 ha
      obtain ⟨b', hb', rfl⟩ := mem_colSet.1 hb
      exact colI k a' ha' b' hb' h1 h2
    have hm : (colSet A).min' hAcol = 0 := by
      refine le_antisymm (min'_le _ _ (mem_colSet.2 ⟨x0, hx0A, hx00⟩)) ?_
      refine le_min' _ _ _ fun k hk => ?_
      obtain ⟨a, ha, rfl⟩ := mem_colSet.1 hk
      exact (hcolD a (hAD ha)).1
    rw [hm, zero_add] at h
    exact h
  have erowA : rowSet A = Ico ((rowSet A).min' hArow) ((rowSet A).min' hArow + nRows A) :=
    eq_Ico_of_ordConnected hArow fun a ha b hb k h1 h2 => by
      obtain ⟨a', ha', rfl⟩ := mem_rowSet.1 ha
      obtain ⟨b', hb', rfl⟩ := mem_rowSet.1 hb
      exact rowI k a' ha' b' hb' h1 h2
  set m := (rowSet A).min' hArow with hmdef
  have hsplit : A ∪ B = D := union_sdiff_of_subset hAD
  have hnA : 0 < nRows A := card_pos.2 hArow
  -- the rows of `B` are those below `m`
  have erowB : rowSet B = Ico 0 m ∧ m + nRows A = nRows D := by
    have hrows : rowSet A ∪ rowSet B = Ico 0 (nRows D : ℤ) := by
      rw [← rowSet_union, hsplit, ← hr.1]
    have hBm : ∀ k ∈ rowSet B, 0 ≤ k ∧ k < m := by
      intro k hk
      obtain ⟨b, hb, rfl⟩ := mem_rowSet.1 hk
      refine ⟨(hrowD b (mem_sdiff.1 hb).1).1, ?_⟩
      obtain ⟨a, ha, e⟩ := mem_rowSet.1 (min'_mem (rowSet A) hArow)
      rw [hmdef, ← e]
      exact (ne a ha b hb).2
    have hm0 : 0 ≤ m := by
      obtain ⟨a, ha, e⟩ := mem_rowSet.1 (min'_mem (rowSet A) hArow)
      rw [hmdef, ← e]
      exact (hrowD a (hAD ha)).1
    have htop : m + nRows A = nRows D := by
      have h1 : m + nRows A - 1 ∈ Ico 0 (nRows D : ℤ) := by
        rw [← hrows]
        refine mem_union_left _ ?_
        rw [erowA, mem_Ico]
        omega
      have h2 : (nRows D : ℤ) - 1 ∈ rowSet A := by
        have hD0 : 0 < nRows D := card_pos.2 (hne.image _)
        have : (nRows D : ℤ) - 1 ∈ rowSet A ∪ rowSet B := by
          rw [hrows, mem_Ico]; omega
        rcases mem_union.1 this with h | h
        · exact h
        · have a := hBm _ h
          rw [mem_Ico] at h1
          omega
      rw [erowA, mem_Ico] at h2
      rw [mem_Ico] at h1
      omega
    refine ⟨?_, htop⟩
    ext k
    rw [mem_Ico]
    refine ⟨hBm k, fun hk => ?_⟩
    have : k ∈ rowSet A ∪ rowSet B := by
      rw [hrows, mem_Ico]; omega
    rcases mem_union.1 this with h | h
    · rw [erowA, mem_Ico] at h
      omega
    · exact h
  have hm0 : 0 ≤ m := by
    obtain ⟨a, ha, e⟩ := mem_rowSet.1 (min'_mem (rowSet A) hArow)
    rw [hmdef, ← e]
    exact (hrowD a (hAD ha)).1
  have hmr : (r : ℤ) = m := by
    rw [hrdef, nRows, erowB.1, Int.card_Ico]
    omega
  have ecolB : colSet B = Ico (c : ℤ) (nCols D) := by
    have hcols : colSet A ∪ colSet B = Ico 0 (nCols D : ℤ) := by
      rw [← colSet_union, hsplit, ← hr.2]
    have hdis : ∀ k ∈ colSet B, k ∉ colSet A := by
      intro k hk
      obtain ⟨b, hb, rfl⟩ := mem_colSet.1 hk
      exact (sep b hb).2
    ext k
    rw [mem_Ico]
    constructor
    · intro hk
      have h1 : k ∈ Ico 0 (nCols D : ℤ) := hcols ▸ mem_union_right _ hk
      have h2 := hdis k hk
      rw [ecol, mem_Ico] at h2
      rw [mem_Ico] at h1
      omega
    · intro hk
      have : k ∈ colSet A ∪ colSet B := by
        rw [hcols, mem_Ico]; omega
      rcases mem_union.1 this with h | h
      · rw [ecol, mem_Ico] at h
        omega
      · exact h
  set C := SkewGluing.translate (-m, 0) A with hCdef
  set R := SkewGluing.translate (0, -(c : ℤ)) B with hRdef
  have eC : SkewGluing.translate (m, 0) C = A := by
    ext x
    rw [mem_translate, hCdef, mem_translate,
      show x - (m, 0) - (-m, 0) = x by ext <;> simp]
  have eR : SkewGluing.translate (0, (c : ℤ)) R = B := by
    ext x
    rw [mem_translate, hRdef, mem_translate,
      show x - (0, (c : ℤ)) - (0, -(c : ℤ)) = x by ext <;> simp]
  have hCred : IsReduced C := by
    have er : rowSet C = Ico 0 (nRows A : ℤ) := by
      rw [hCdef, rowSet_translate, erowA, image_add_right_Ico]
      congr 1 <;> ring
    have ec : colSet C = Ico 0 (c : ℤ) := by
      rw [hCdef, colSet_translate]
      simp [ecol]
    exact isReduced_of_eq er ec
  have hnCC : nCols C = c := by
    rw [nCols, hCdef, colSet_translate]
    simp [hcdef, nCols]
  have hcle : c ≤ nCols D := card_le_card (image_subset_image hAD)
  have hRred : IsReduced R := by
    have er : rowSet R = Ico 0 (r : ℤ) := by
      rw [hRdef, rowSet_translate]
      simp [erowB.1, hmr]
    have ec : colSet R = Ico 0 ((nCols D - c : ℕ) : ℤ) := by
      rw [hRdef, colSet_translate, ecolB, image_add_right_Ico]
      congr 1 <;> omega
    exact isReduced_of_eq er ec
  have hnRR : nRows R = r := by
    rw [nRows, hRdef, rowSet_translate]
    simp [hrdef, nRows]
  have hcard : R.card < n := by
    rw [hRdef, card_translate, ← hn]
    exact card_lt_card ((ssubset_iff_of_subset sdiff_subset).2
      ⟨x0, hx0, fun h => (mem_sdiff.1 h).2 hx0A⟩)
  obtain ⟨L, hL, hLR⟩ := ih R.card hcard (isSkew_translate _ hBsk) hRred rfl
  refine ⟨C :: L, List.forall_mem_cons.2 ⟨⟨isConnectedSkew_translate _ hAc, hCred⟩, hL⟩, ?_⟩
  rw [glueList_cons, hLR, glue, hnRR, hnCC, hmr, eC, eR, hsplit]

end SkewExistenceAyb.Components
