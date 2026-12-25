/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Components.SignRemarks
import SkewExistenceAyb.Components.Orders
import SkewExistenceAyb.Components.Examples

/-!
# Worked instances

The examples of `subsec:component-counts`, of the remarks following `cor:sign-criteria` and of
`sec:modules-descents`: class sizes of the small connected shapes, the counts `T = m` and
`U = m`, two corner components with and without an isolated cell, the functions of `(3,1)` and
`(3,2)/(1)`, the sign examples, the dominoes in characteristic two, and the two descriptions of
one placement.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing MvPolynomial
open scoped MonoidAlgebra

instance (D : Diagram) : Decidable (IsReduced D) := by
  unfold IsReduced
  infer_instance

instance (C : Diagram) : Decidable (IsShape C) := by
  unfold IsShape
  infer_instance

/-! ### The connected shapes of area at most three -/

/-- The shapes of area `n` lie in the `n × n` box. -/
theorem shape_mem_box {C : Diagram} (h : IsShape C) :
    C ∈ (Ico (0 : ℤ) C.card ×ˢ Ico (0 : ℤ) C.card).powerset := by
  refine mem_powerset.2 fun x hx => ?_
  have h1 : x.1 ∈ rowSet C := mem_image_of_mem _ hx
  have h2 : x.2 ∈ colSet C := mem_image_of_mem _ hx
  rw [h.2.1, mem_Ico] at h1
  rw [h.2.2, mem_Ico] at h2
  have a : nRows C ≤ C.card := card_image_le
  have b : nCols C ≤ C.card := card_image_le
  rw [mem_product, mem_Ico, mem_Ico]
  omega

def cell1 : Diagram := {(0, 0)}
def row2 : Diagram := {(0, 0), (0, 1)}
def col2 : Diagram := {(0, 0), (1, 0)}
def row3 : Diagram := {(0, 0), (0, 1), (0, 2)}
def col3 : Diagram := {(0, 0), (1, 0), (2, 0)}
/-- The corner `(2,1)`. -/
def corner : Diagram := {(0, 0), (0, 1), (1, 0)}
/-- The turned corner `(2,2)/(1)`. -/
def corner' : Diagram := {(0, 1), (1, 0), (1, 1)}

theorem shapes_one :
    (Ico (0 : ℤ) 1 ×ˢ Ico (0 : ℤ) 1).powerset.filter (fun C => IsShape C ∧ C.card = 1)
      = {cell1} := by
  decide +kernel

theorem shapes_two :
    (Ico (0 : ℤ) 2 ×ˢ Ico (0 : ℤ) 2).powerset.filter (fun C => IsShape C ∧ C.card = 2)
      = {row2, col2} := by
  decide +kernel

theorem shapes_three :
    (Ico (0 : ℤ) 3 ×ˢ Ico (0 : ℤ) 3).powerset.filter (fun C => IsShape C ∧ C.card = 3)
      = {row3, col3, corner, corner'} := by
  decide +kernel

theorem isShape_of_mem {s : Finset Diagram} {n : ℕ} {C : Diagram}
    (h : (Ico (0 : ℤ) n ×ˢ Ico (0 : ℤ) n).powerset.filter (fun C => IsShape C ∧ C.card = n) = s)
    (hC : C ∈ s) : IsShape C ∧ C.card = n := by
  rw [← h] at hC
  exact (mem_filter.1 hC).2

theorem fiberSet_subset {s : Finset Diagram} {n : ℕ} {f : Lambda} {E : Diagram} (hE : IsSkew E)
    (hf : cellSchur E = f) (hn : E.card = n)
    (h : (Ico (0 : ℤ) n ×ˢ Ico (0 : ℤ) n).powerset.filter (fun C => IsShape C ∧ C.card = n) = s) :
    fiberSet IsShape cellSchur f ⊆ (s : Set Diagram) := by
  rintro C ⟨hC, e⟩
  have card : C.card = n := (card_eq_of_cellSchur_eq hC.1.1 hE (e.trans hf.symm)).trans hn
  rw [mem_coe, ← h, mem_filter]
  exact ⟨card ▸ shape_mem_box hC, hC, card⟩

theorem cellSchur_row2 : cellSchur row2 = hPos 2 := by
  rw [← cellSchur_row 2]
  congr 1

theorem cellSchur_row3 : cellSchur row3 = hPos 3 := by
  rw [← cellSchur_row 3]
  congr 1

theorem cellSchur_cell1 : cellSchur cell1 = hPos 1 := by
  rw [← cellSchur_row 1]
  congr 1

theorem cellSchur_col2 : cellSchur col2 = X 1 ^ 2 - X 2 := by
  have : col2 = SkewGluing.transpose row2 := by decide
  rw [this, cellSchur_transpose, cellSchur_row2, schurInvolution_hPos, elem_two]

theorem cellSchur_col3 : cellSchur col3 = X 1 ^ 3 - 2 * X 1 * X 2 + X 3 := by
  have : col3 = SkewGluing.transpose row3 := by decide
  rw [this, cellSchur_transpose, cellSchur_row3, schurInvolution_hPos, elem_three]

theorem cellSchur_corner : cellSchur corner = X 1 * X 2 - X 3 := by
  have : corner = SkewGluing.translate (0, -1) hookProfile.cells := by decide
  rw [this, cellSchur_translate, cellSchur_cells, schur_hook]

theorem cellSchur_corner' : cellSchur corner' = X 1 * X 2 - X 3 := by
  have : corner' = SkewGluing.translate (0, -1) hookRotatedProfile.cells := by decide
  rw [this, cellSchur_translate, cellSchur_cells, schur_hookRotated]

theorem classSize_cell : classSize (cellSchur cell1) = 1 := by
  have s := isShape_of_mem shapes_one (mem_singleton_self _)
  have : fiberSet IsShape cellSchur (cellSchur cell1) = {cell1} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ⟨s.1, rfl⟩)
    have h := fiberSet_subset s.1.1.1 rfl s.2 shapes_one
    rwa [coe_singleton] at h
  rw [classSize, this, Set.ncard_singleton]

theorem X_two_ne : (X 2 : Lambda) ≠ X 1 ^ 2 - X 2 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ : ℕ+ => (1 : ℚ)) h
  norm_num at this

theorem classSize_domino : classSize (cellSchur row2) = 1 := by
  have s := isShape_of_mem shapes_two (mem_insert_self _ _)
  have : fiberSet IsShape cellSchur (cellSchur row2) = {row2} := by
    refine Set.Subset.antisymm (fun C hC => ?_) (Set.singleton_subset_iff.2 ⟨s.1, rfl⟩)
    have h := fiberSet_subset s.1.1.1 rfl s.2 shapes_two hC
    rw [coe_insert, coe_singleton] at h
    rcases h with h | h
    · exact h
    · exfalso
      have e := hC.2
      rw [Set.mem_singleton_iff.1 h, cellSchur_col2, cellSchur_row2,
        show (2 : ℕ) = ((2 : ℕ+) : ℕ) from rfl, hPos_pnat] at e
      exact X_two_ne e.symm
  rw [classSize, this, Set.ncard_singleton]

theorem classSize_corner : classSize (cellSchur corner) = 2 := by
  have s := isShape_of_mem shapes_three (show corner ∈ ({row3, col3, corner, corner'} : Finset _)
    by simp)
  have s' := isShape_of_mem shapes_three (show corner' ∈ ({row3, col3, corner, corner'} : Finset _)
    by simp)
  have h3 : hPos 3 = (X 3 : Lambda) := hPos_three
  have row : cellSchur row3 ≠ cellSchur corner := by
    rw [cellSchur_row3, cellSchur_corner, h3]
    intro h
    have := congrArg (MvPolynomial.eval fun k : ℕ+ => if k = 3 then (1 : ℚ) else 0) h
    simp [show (1 : ℕ+) ≠ 3 by decide, show (2 : ℕ+) ≠ 3 by decide] at this
    norm_num at this
  have col : cellSchur col3 ≠ cellSchur corner := by
    rw [cellSchur_col3, cellSchur_corner]
    intro h
    have := congrArg (MvPolynomial.eval fun k : ℕ+ => if k = 1 then (1 : ℚ) else 0) h
    simp [show (2 : ℕ+) ≠ 1 by decide, show (3 : ℕ+) ≠ 1 by decide] at this
  have : fiberSet IsShape cellSchur (cellSchur corner) = {corner, corner'} := by
    refine Set.Subset.antisymm (fun C hC => ?_) ?_
    · have h := fiberSet_subset s.1.1.1 rfl s.2 shapes_three hC
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl | h | h
      · exact absurd hC.2 row
      · exact absurd hC.2 col
      · exact .inl h
      · exact .inr h
    · rintro C (rfl | rfl)
      · exact ⟨s.1, rfl⟩
      · exact ⟨s'.1, by rw [cellSchur_corner', cellSchur_corner]⟩
  rw [classSize, this, Set.ncard_pair (by decide)]

/-! ### The examples of the counts -/

theorem componentFunctions_of_shapes {L : List Diagram} (h : ∀ C ∈ L, IsShape C) :
    componentFunctions (glueList L) = (L.map cellSchur : Multiset Lambda) ∧ IsSkew (glueList L) :=
  ⟨componentFunctions_glueList h, (glueList_spec h).2.1⟩

theorem isShape_cell1 : IsShape cell1 := (isShape_of_mem shapes_one (mem_singleton_self _)).1
theorem isShape_row2 : IsShape row2 := (isShape_of_mem shapes_two (mem_insert_self _ _)).1
theorem isShape_corner : IsShape corner :=
  (isShape_of_mem shapes_three (show corner ∈ ({row3, col3, corner, corner'} : Finset _)
    by simp)).1

theorem cellSchur_ne_of_card {A B : Diagram} (hA : IsShape A) (hB : IsShape B)
    (h : A.card ≠ B.card) : cellSchur A ≠ cellSchur B :=
  fun e => h (card_eq_of_cellSchur_eq hA.1.1 hB.1.1 e)

/-- The counts `T` and `U` for a multiset made of `a` copies of one function and `b` of
another. -/
theorem counts_two {D : Diagram} (hD : IsSkew D) {f g : Lambda} (hfg : f ≠ g) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (h : componentFunctions D = Multiset.replicate a f + Multiset.replicate b g) :
    (mates D).ncard = (a + b).choose a * classSize f ^ a * classSize g ^ b
      ∧ multisetCount D = (classSize f).multichoose a * (classSize g).multichoose b := by
  have fin : (componentFunctions D).toFinset = {f, g} := by
    rw [h]
    ext x
    simp [Multiset.mem_replicate, ha.ne', hb.ne']
  have cf : (componentFunctions D).count f = a := by
    rw [h, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_replicate, ite_eq_right hfg.symm, add_zero]
  have cg : (componentFunctions D).count g = b := by
    rw [h, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_replicate, ite_eq_right hfg, zero_add]
  have mult : Nat.multinomial (componentFunctions D).toFinset
      (fun x => (componentFunctions D).count x) = (a + b).choose a := by
    rw [fin, Nat.binomial_eq_choose hfg, cf, cg]
  constructor
  · rw [(ncard_mates hD).2, mult, fin, prod_pair hfg, cf, cg, mul_assoc]
  · rw [multisetCount, ncard_shape_multisets hD, fin, prod_pair hfg, cf, cg]

theorem counts_one {D : Diagram} (hD : IsSkew D) {f : Lambda} {a : ℕ}
    (h : componentFunctions D = Multiset.replicate a f) (ha : 0 < a) :
    (mates D).ncard = classSize f ^ a ∧ multisetCount D = (classSize f).multichoose a := by
  have fin : (componentFunctions D).toFinset = {f} := by
    rw [h]
    ext x
    simp [Multiset.mem_replicate, ha.ne']
  have cf : (componentFunctions D).count f = a := by rw [h, Multiset.count_replicate_self]
  constructor
  · rw [(ncard_mates hD).2, fin, Nat.multinomial_singleton, one_mul, prod_singleton, cf]
  · rw [multisetCount, ncard_shape_multisets hD, fin, prod_singleton, cf]

/-- `m - 1` isolated cells and a domino give `T = m`. -/
theorem cells_and_domino (m : ℕ) (hm : 2 ≤ m) :
    ∃ D : Diagram, IsSkew D ∧ (mates D).ncard = m := by
  set L := List.replicate (m - 1) cell1 ++ [row2] with hL
  have shapes : ∀ C ∈ L, IsShape C := by
    intro C hC
    rcases List.mem_append.1 hC with h | h
    · rw [List.eq_of_mem_replicate h]
      exact isShape_cell1
    · rw [List.mem_singleton.1 h]
      exact isShape_row2
  obtain ⟨fns, sk⟩ := componentFunctions_of_shapes shapes
  refine ⟨_, sk, ?_⟩
  have e : componentFunctions (glueList L)
      = Multiset.replicate (m - 1) (cellSchur cell1) + Multiset.replicate 1 (cellSchur row2) := by
    rw [fns, hL, List.map_append, List.map_replicate]
    rfl
  have ne : cellSchur cell1 ≠ cellSchur row2 :=
    cellSchur_ne_of_card isShape_cell1 isShape_row2 (by decide)
  rw [(counts_two sk ne (by omega) one_pos e).1, classSize_cell, classSize_domino, one_pow,
    one_pow, mul_one, mul_one, show m - 1 + 1 = m by omega,
    Nat.choose_symm (show 1 ≤ m by omega), Nat.choose_one_right]

/-- `m - 1` copies of the two-member corner class give `U = m`. -/
theorem corners_multiset (m : ℕ) (hm : 2 ≤ m) :
    ∃ D : Diagram, IsSkew D ∧ multisetCount D = m := by
  set L := List.replicate (m - 1) corner with hL
  have shapes : ∀ C ∈ L, IsShape C := fun C hC => by
    rw [List.eq_of_mem_replicate hC]
    exact isShape_corner
  obtain ⟨fns, sk⟩ := componentFunctions_of_shapes shapes
  refine ⟨_, sk, ?_⟩
  have e : componentFunctions (glueList L)
      = Multiset.replicate (m - 1) (cellSchur corner) := by
    rw [fns, hL, List.map_replicate]
    rfl
  rw [(counts_one sk e (by omega)).2, classSize_corner, Nat.multichoose_two]
  omega

/-- Two corner components have `T = 4` and `U = 3`; an isolated cell changes these to `12` and
`3`. -/
theorem two_corners_counts :
    (mates (glueList [corner, corner])).ncard = 4
      ∧ multisetCount (glueList [corner, corner]) = 3
      ∧ (mates (glueList [corner, corner, cell1])).ncard = 12
      ∧ multisetCount (glueList [corner, corner, cell1]) = 3 := by
  have s2 : ∀ C ∈ [corner, corner], IsShape C := by
    simp [isShape_corner]
  have s3 : ∀ C ∈ [corner, corner, cell1], IsShape C := by
    simp [isShape_corner, isShape_cell1]
  obtain ⟨f2, k2⟩ := componentFunctions_of_shapes s2
  obtain ⟨f3, k3⟩ := componentFunctions_of_shapes s3
  have a := counts_one k2 (f := cellSchur corner) (a := 2) (by rw [f2]; rfl) two_pos
  have ne : cellSchur corner ≠ cellSchur cell1 :=
    cellSchur_ne_of_card isShape_corner isShape_cell1 (by decide)
  have b := counts_two k3 ne (a := 2) (b := 1) two_pos one_pos (by rw [f3]; rfl)
  rw [classSize_corner] at a
  rw [classSize_corner, classSize_cell] at b
  refine ⟨a.1.trans (by norm_num), a.2.trans (by rw [Nat.multichoose_two]),
    b.1.trans (by decide), b.2.trans (by rw [Nat.multichoose_two, Nat.multichoose_one])⟩

/-! ### Multiplicities cannot be discarded in the matching test -/

/-- The profile of `(3,1)`. -/
def profile31 : Profile 1 where
  r := ![3, 1]
  g := ![0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The profile of `(3,2)/(1)`. -/
def profile321 : Profile 1 where
  r := ![2, 2]
  g := ![0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem schur_profile31 : profile31.schur = X 1 * X 3 - X 4 := by
  have h1 : profile31.xi 0 = 4 := by decide
  have h2 : profile31.xi 1 = 1 := by decide
  have h3 : profile31.zeta 0 = 1 := by decide
  have h4 : profile31.zeta 1 = 0 := by decide
  have e1 : hh 1 = X 1 := by simpa using hh_pnat 1
  have e3 : hh 3 = X 3 := by simpa using hh_pnat 3
  have e4 : hh 4 = X 4 := by simpa using hh_pnat 4
  rw [Profile.schur, Matrix.det_fin_two]
  simp [h1, h2, h3, h4, e1, e3, e4]
  ring

theorem schur_profile321 : profile321.schur = X 2 ^ 2 - X 4 := by
  have h1 : profile321.xi 0 = 4 := by decide
  have h2 : profile321.xi 1 = 2 := by decide
  have h3 : profile321.zeta 0 = 2 := by decide
  have h4 : profile321.zeta 1 = 0 := by decide
  have e2 : hh 2 = X 2 := by simpa using hh_pnat 2
  have e4 : hh 4 = X 4 := by simpa using hh_pnat 4
  have e0 : hh 0 = 1 := hh_zero
  rw [Profile.schur, Matrix.det_fin_two]
  simp [h1, h2, h3, h4, e2, e4, e0]
  ring

/-- Two copies of `(3,1)` and one of `(3,2)/(1)` have a different product from one copy of the
first and two of the second. -/
theorem products_differ :
    profile31.cells.card = profile321.cells.card
      ∧ profile31.schur ^ 2 * profile321.schur ≠ profile31.schur * profile321.schur ^ 2 := by
  refine ⟨by decide, fun h => ?_⟩
  have n1 : profile31.schur ≠ 0 := (irreducible_schur _ _).ne_zero
  have n2 : profile321.schur ≠ 0 := (irreducible_schur _ _).ne_zero
  have e : profile31.schur = profile321.schur := by
    refine mul_right_cancel₀ (mul_ne_zero n1 n2) ?_
    calc profile31.schur * (profile31.schur * profile321.schur)
        = profile31.schur ^ 2 * profile321.schur := by ring
      _ = profile31.schur * profile321.schur ^ 2 := h
      _ = profile321.schur * (profile31.schur * profile321.schur) := by ring
  rw [schur_profile31, schur_profile321] at e
  have := congrArg (MvPolynomial.eval fun k : ℕ+ => if k = 2 then (1 : ℚ) else 0) e
  simp [show (1 : ℕ+) ≠ 2 by decide, show (3 : ℕ+) ≠ 2 by decide,
    show (4 : ℕ+) ≠ 2 by decide] at this

/-! ### One placement, two descriptions -/

/-- `(3,1,1)/(2,1)` and `(3,2,1)/(2,2)` describe the same set of cells. -/
theorem same_placement : shape [3, 1, 1] [2, 1] = shape [3, 2, 1] [2, 2] := by decide

/-! ### Sign invariance -/

theorem sign_invariance_examples :
    Nat.card (SYT (shape [1] [])) = 1 ∧ Nat.card (SYT (∅ : Diagram)) = 1 ∧
      Nat.card (SYT (shape [4, 1] [])) = 4 ∧ Nat.card (SYT (shape [2, 2] [])) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (card_syt_eq_distribution (R := cellList [1] []) (by decide) rfl).trans
      (by decide +kernel)
  · exact (card_syt_eq_distribution (R := []) (by decide) rfl).trans (by decide +kernel)
  · exact (card_syt_eq_distribution (R := cellList [4, 1] []) (by decide) rfl).trans
      (by decide +kernel)
  · exact (card_syt_eq_distribution (R := cellList [2, 2] []) (by decide) rfl).trans
      (by decide +kernel)

/-- `(4,1)` is not sign-invariant and `(2,2)` is. -/
theorem sign_invariance_shapes :
    cellSchur (shape [4, 1] []) ≠ cellSchur (SkewGluing.transpose (shape [4, 1] []))
      ∧ cellSchur (shape [2, 2] []) = cellSchur (SkewGluing.transpose (shape [2, 2] [])) := by
  constructor
  · intro h
    have hs : IsSkew (shape [4, 1] []) := by decide
    have := colCount_eq_of_cellSchur_eq hs (isSkew_transpose hs) h 1
    revert this
    decide
  · have : SkewGluing.transpose (shape [2, 2] []) = shape [2, 2] [] := by decide
    rw [this]

/-- A row domino and a column domino together are sign-invariant; two row dominoes and one column
domino are not. -/
theorem domino_examples :
    cellSchur row2 * cellSchur col2
        = schurInvolution (cellSchur row2 * cellSchur col2)
      ∧ cellSchur row2 ^ 2 * cellSchur col2
        ≠ schurInvolution (cellSchur row2 ^ 2 * cellSchur col2) := by
  have t : col2 = SkewGluing.transpose row2 := by decide
  have a : schurInvolution (cellSchur row2) = cellSchur col2 := by
    rw [t, cellSchur_transpose]
  have b : schurInvolution (cellSchur col2) = cellSchur row2 := by
    rw [← a, schurInvolution_involutive]
  refine ⟨by rw [map_mul, a, b, mul_comm], fun h => ?_⟩
  rw [map_mul, map_pow, a, b, cellSchur_row2, cellSchur_col2,
    show (2 : ℕ) = ((2 : ℕ+) : ℕ) from rfl, hPos_pnat] at h
  have := congrArg (MvPolynomial.eval fun k : ℕ+ => if k = 1 then (2 : ℚ) else 1) h
  simp [show (2 : ℕ+) ≠ 1 by decide] at this
  norm_num at this

/-! ### The dominoes in characteristic two -/

/-- In characteristic two the two dominoes afford the same module, although their skew Schur
functions differ. -/
theorem dominoes_char_two (K : Type*) [Field K] (h2 : (2 : K) = 0) :
    Nonempty (SpechtMod K row2 2 ≃ₗ[K[Equiv.Perm (Fin 2)]] SpechtMod K col2 2)
      ∧ cellSchur row2 ≠ cellSchur col2 := by
  refine ⟨?_, ?_⟩
  swap
  · rw [cellSchur_row2, cellSchur_col2, show (2 : ℕ) = ((2 : ℕ+) : ℕ) from rfl, hPos_pnat]
    exact X_two_ne
  have dim : ∀ D : Diagram, IsSkew D → D.card = 2 → Nat.card (SYT D) = 1 →
      Module.finrank K (SpechtMod K D 2) = 1 := fun D hD hn h => by
    rw [(spechtEquiv K D 2).finrank_eq, finrank_spechtModule_of_field hD hn, h]
  have r1 : Nat.card (SYT row2) = 1 :=
    (card_syt_eq_distribution (R := [(0, 0), (0, 1)]) (by decide) (by decide)).trans
      (by decide +kernel)
  have c1 : Nat.card (SYT col2) = 1 :=
    (card_syt_eq_distribution (R := [(0, 0), (1, 0)]) (by decide) (by decide)).trans
      (by decide +kernel)
  have drow := dim row2 (by decide) (by decide) r1
  have dcol := dim col2 (by decide) (by decide) c1
  -- on a line every element of a group of order two acts trivially in characteristic two
  have trivial : ∀ (D : Diagram), Module.finrank K (SpechtMod K D 2) = 1 →
      ∀ (g : Equiv.Perm (Fin 2)) (x : SpechtMod K D 2),
        MonoidAlgebra.of K (Equiv.Perm (Fin 2)) g • x = x := by
    intro D h g x
    obtain ⟨v, hv, gen⟩ := finrank_eq_one_iff'.1 h
    obtain ⟨c, hc⟩ := gen (MonoidAlgebra.of K (Equiv.Perm (Fin 2)) g • v)
    have all : ∀ h : Equiv.Perm (Fin 2), h * h = 1 := by decide
    have gg := all g
    have c2 : (c * c) • v = v := by
      have h1 : MonoidAlgebra.of K (Equiv.Perm (Fin 2)) g •
          (MonoidAlgebra.of K (Equiv.Perm (Fin 2)) g • v) = v := by
        rw [← mul_smul, ← map_mul, gg, map_one, one_smul]
      rw [← hc, smul_comm, ← hc, smul_smul] at h1
      exact h1
    have c1 : c = 1 := by
      have : (c * c - 1) • v = 0 := by rw [sub_smul, one_smul, c2, sub_self]
      have h0 := (smul_eq_zero.1 this).resolve_right hv
      have : (c - 1) * (c - 1) = 0 := by
        have e : (c - 1) * (c - 1) = (c * c - 1) - 2 * (c - 1) := by ring
        rw [e, h0, h2, zero_mul, sub_zero]
      exact sub_eq_zero.1 (mul_self_eq_zero.1 this)
    obtain ⟨d, hd⟩ := gen x
    rw [← hd, smul_comm, ← hc, c1, one_smul]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (drow.trans dcol.symm)
  have equiv : ∀ (g : Equiv.Perm (Fin 2)) x,
      e (MonoidAlgebra.of K (Equiv.Perm (Fin 2)) g • x)
        = MonoidAlgebra.of K (Equiv.Perm (Fin 2)) g • e x := fun g x => by
    rw [trivial row2 drow, trivial col2 dcol]
  exact ⟨LinearEquiv.ofBijective (MonoidAlgebra.equivariantOfLinearOfComm e.toLinearMap equiv)
    e.bijective⟩

end SkewExistenceAyb.Components
