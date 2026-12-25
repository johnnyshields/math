/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.GroupTheory.Perm.DomMulAct
import SkewExistenceAyb.Components.GapCount

/-!
# Fixed orders, specified gaps and matching bijections

The first two sentences of `subsec:component-counts`.  A fixed order of the class symbols is a
list `fs` of skew Schur functions; it is realized by the lists of connected reduced shapes (each
nonempty) with those functions, in that order.  There are `∏ c_f` of them, hence `2 ^ R` when
`c_f = 2 ^ r_f`, and the same holds after inserting any specified vectors of empty rows and
columns.  Two diagrams with the same function admit exactly `∏ m_f!` bijections between their
components which preserve the component functions.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing
open scoped Nat

variable {D E : Diagram} {L : List Diagram} {fs : List Lambda} {p q : ℕ}

/-! ### A fixed order of the class symbols -/

/-- The lists of shapes whose skew Schur functions are `fs`, in this order. -/
def orderedShapes (fs : List Lambda) : Set (List Diagram) :=
  {L | (∀ C ∈ L, IsShape C) ∧ L.map cellSchur = fs}

/-- Every class of shapes is finite, whether or not it is inhabited. -/
theorem finite_shapes_function (f : Lambda) : (fiberSet IsShape cellSchur f).Finite := by
  rcases (fiberSet IsShape cellSchur f).eq_empty_or_nonempty with h | ⟨C, hC, rfl⟩
  · rw [h]
    exact Set.finite_empty
  · exact finite_shapes hC.1.1

theorem orderedShapes_nil : orderedShapes [] = {[]} := by
  ext L
  simp only [orderedShapes, Set.mem_ofPred_eq, List.map_eq_nil_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h.2, fun h => by simp [h]⟩

theorem orderedShapes_cons (f : Lambda) (fs : List Lambda) :
    orderedShapes (f :: fs) =
      Set.image2 List.cons (fiberSet IsShape cellSchur f) (orderedShapes fs) := by
  ext L
  constructor
  · rintro ⟨h, e⟩
    obtain ⟨C, K, rfl, hC, hK⟩ := List.map_eq_cons_iff.1 e
    rw [List.forall_mem_cons] at h
    exact ⟨C, ⟨h.1, hC⟩, K, ⟨h.2, hK⟩, rfl⟩
  · rintro ⟨C, hC, K, hK, rfl⟩
    exact ⟨List.forall_mem_cons.2 ⟨hC.1, hK.1⟩, by rw [List.map_cons, hC.2, hK.2]⟩

/-- **The count at a fixed order** is the product of the class sizes. -/
theorem ncard_orderedShapes (fs : List Lambda) :
    (orderedShapes fs).Finite ∧ (orderedShapes fs).ncard = (fs.map classSize).prod := by
  induction fs with
  | nil => simp [orderedShapes_nil]
  | cons f fs ih =>
    rw [orderedShapes_cons]
    refine ⟨(finite_shapes_function f).image2 _ ih.1, ?_⟩
    rw [← Set.image_uncurry_prod, Set.ncard_image_of_injective, Set.ncard_prod, ih.2,
      List.map_cons, List.prod_cons, classSize]
    rintro ⟨C, K⟩ ⟨C', K'⟩ h
    simpa [Function.uncurry] using h

/-- A list of shapes has one edge component for each entry. -/
theorem card_edgeComponents_glueList (h : L ∈ orderedShapes fs) :
    (edgeComponents (glueList L)).card = fs.length := by
  have := congrArg Multiset.card (componentFunctions_glueList h.1)
  rwa [componentFunctions, Multiset.card_map, h.2, Multiset.coe_card] at this

/-! ### Specified gaps -/

/-- The diagrams with component functions `fs` in this order, `a` empty rows and `b` empty
columns being inserted at the successive joins.  The head of `fs` is the southwest component;
`a` is indexed by increasing row (northeast join first), `b` by increasing column (southwest join
first). -/
def gapFiber (fs : List Lambda) (a : Fin p → ℕ) (b : Fin q → ℕ) : Set Diagram :=
  (fun L => inflate (glueList L) a b) '' orderedShapes fs

theorem mem_gapFiber_iff {a : Fin p → ℕ} {b : Fin q → ℕ} :
    E ∈ gapFiber fs a b ↔ IsSkew E ∧ Anchored E ∧ compress E ∈ glueList '' orderedShapes fs ∧
      inflate (compress E) a b = E := by
  constructor
  · rintro ⟨L, hL, rfl⟩
    have hs := glueList_spec hL.1
    have hc := compress_inflate hs.1 a b
    exact ⟨isSkew_inflate hs.2.1 hs.1 a b, anchored_inflate hs.1 a b, ⟨L, hL, hc.symm⟩,
      congrArg (inflate · a b) hc⟩
  · rintro ⟨-, -, ⟨L, hL, e⟩, h⟩
    exact ⟨L, hL, (congrArg (inflate · a b) e).trans h⟩

/-- The members of a gap fiber have the product of the class symbols as skew Schur function. -/
theorem cellSchur_of_mem_gapFiber {a : Fin p → ℕ} {b : Fin q → ℕ} (h : E ∈ gapFiber fs a b) :
    cellSchur E = fs.prod := by
  obtain ⟨L, hL, rfl⟩ := h
  have hs := glueList_spec hL.1
  change cellSchur (inflate (glueList L) a b) = fs.prod
  rw [cellSchur_inflate hs.2.1 hs.1, hs.2.2, hL.2]

/-- **The count at a fixed order and specified gap vectors** is the product of the class
sizes. -/
theorem ncard_gapFiber (fs : List Lambda) (a : Fin p → ℕ) (b : Fin q → ℕ) :
    (gapFiber fs a b).Finite ∧ (gapFiber fs a b).ncard = (fs.map classSize).prod := by
  refine ⟨(ncard_orderedShapes fs).1.image _, ?_⟩
  rw [gapFiber, Set.InjOn.ncard_image, (ncard_orderedShapes fs).2]
  intro L hL K hK h
  have := congrArg compress h
  rw [compress_inflate (glueList_spec hL.1).1, compress_inflate (glueList_spec hK.1).1] at this
  exact glueList_injective hL.1 hK.1 this

/-- **The count `2 ^ R`** at a fixed order and specified gaps, when the class of the `i`-th symbol
has `2 ^ r f` members. -/
theorem ncard_gapFiber_two_pow (r : Lambda → ℕ) (hr : ∀ f ∈ fs, classSize f = 2 ^ r f)
    (a : Fin p → ℕ) (b : Fin q → ℕ) : (gapFiber fs a b).ncard = 2 ^ (fs.map r).sum := by
  have key : ∀ gs : List Lambda, (∀ f ∈ gs, classSize f = 2 ^ r f) →
      (gs.map classSize).prod = 2 ^ (gs.map r).sum := by
    intro gs
    induction gs with
    | nil => simp
    | cons f gs ih =>
      intro h
      rw [List.forall_mem_cons] at h
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, pow_add, h.1, ih h.2]
  rw [(ncard_gapFiber fs a b).2, key fs hr]

/-- The gap vectors are exhaustive and unique: every anchored skew diagram whose compression
realizes the order `fs` lies in the fiber of exactly one pair of vectors with one entry for each
join. -/
theorem existsUnique_gapFiber (hE : IsSkew E) (ha : Anchored E)
    (h : compress E ∈ glueList '' orderedShapes fs) :
    ∃! g : (Fin (fs.length - 1) → ℕ) × (Fin (fs.length - 1) → ℕ), E ∈ gapFiber fs g.1 g.2 := by
  obtain ⟨L, hL, e⟩ := h
  have hs := glueList_spec hL.1
  have hk := card_edgeComponents_glueList hL
  rcases E.eq_empty_or_nonempty with rfl | hne
  · have h0 : glueList L = ∅ := by rw [e, compress, image_empty]
    rw [h0, edgeComponents_empty, card_empty] at hk
    have : IsEmpty (Fin (fs.length - 1)) := by
      rw [← hk]
      exact Fin.isEmpty'
    refine ⟨(isEmptyElim, isEmptyElim), ⟨L, hL, ?_⟩,
      fun g _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    change inflate (glueList L) _ _ = ∅
    rw [h0, inflate, image_empty]
  · have Fne : (glueList L).Nonempty := by
      rw [e]
      exact hne.image _
    have hp : (rowCuts (glueList L)).card = fs.length - 1 := by
      have := card_rowCuts hs.2.1 hs.1 Fne
      omega
    have hq : (colCuts (glueList L)).card = fs.length - 1 := by
      have := card_colCuts hs.2.1 hs.1 Fne
      omega
    obtain ⟨a, b, hab⟩ := exists_inflate hE ha hne (e ▸ hp) (e ▸ hq)
    rw [← e] at hab
    refine ⟨(a, b), ⟨L, hL, hab⟩, ?_⟩
    rintro ⟨a', b'⟩ hg
    have h' := (mem_gapFiber_iff.1 hg).2.2.2
    rw [← e] at h'
    obtain ⟨x, y⟩ := inflate_injective hs.1 hp hq (h'.trans hab.symm)
    exact Prod.ext x y

/-! ### Bijections preserving the class symbols -/

/-- The size of a fiber is the multiplicity of its value. -/
theorem card_fiber_eq_count {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (b : β) :
    Fintype.card {x // f x = b} = (univ.val.map f).count b := by
  rw [Fintype.card_subtype, Multiset.count_map, card_def, filter_val]
  exact congrArg _ (Multiset.filter_congr fun _ _ => eq_comm)

/-- Two functions on finite types with the same multiset of values are matched by exactly
`∏ m_b!` bijections. -/
theorem card_equiv_comp_eq {α α' β : Type*} [Fintype α] [Fintype α'] [DecidableEq β]
    (f : α → β) (g : α' → β) (h : univ.val.map f = univ.val.map g) :
    Nat.card {e : α ≃ α' // g ∘ e = f} =
      ∏ b ∈ (univ.val.map f).toFinset, ((univ.val.map f).count b)! := by
  classical
  have count : ∀ b, Fintype.card {x // f x = b} = Fintype.card {y // g y = b} := fun b => by
    rw [card_fiber_eq_count, card_fiber_eq_count, h]
  let e0 : α ≃ α' := Equiv.ofFiberEquiv fun b => Fintype.equivOfCardEq (count b)
  have he0 : ∀ x, g (e0 x) = f x := Equiv.ofFiberEquiv_map _
  let E : {σ : Equiv.Perm α // f ∘ σ = f} ≃ {e : α ≃ α' // g ∘ e = f} :=
    Equiv.subtypeEquiv (Equiv.equivCongr (Equiv.refl α) e0) fun σ => by
      have : g ∘ (Equiv.equivCongr (Equiv.refl α) e0 σ) = f ∘ σ := funext fun x => he0 (σ x)
      rw [this]
  rw [← Nat.card_congr E, Nat.card_eq_fintype_card, DomMulAct.stabilizer_card']
  have hi : univ.image f = (univ.val.map f).toFinset := rfl
  rw [hi]
  exact prod_congr rfl fun b _ => congrArg Nat.factorial (card_fiber_eq_count f b)

/-- **The `∏ m_C!` matchings**: the bijections between the components of two diagrams with the
same skew Schur function which preserve the component functions. -/
theorem card_componentMatchings (hD : IsSkew D) (hE : IsSkew E) (h : cellSchur D = cellSchur E) :
    Nat.card {e : edgeComponents D ≃ edgeComponents E //
        ∀ C, cellSchur (e C).1 = cellSchur C.1} =
      ∏ f ∈ (componentFunctions D).toFinset, ((componentFunctions D).count f)! := by
  have val : ∀ F : Diagram, univ.val.map (fun C : edgeComponents F => cellSchur C.1)
      = componentFunctions F := fun F => by
    rw [univ_eq_attach, attach_val]
    exact Multiset.attach_map_val' _ _
  have key := card_equiv_comp_eq (fun C : edgeComponents D => cellSchur C.1)
    (fun C : edgeComponents E => cellSchur C.1)
    (by rw [val, val]; exact (cellSchur_eq_iff_components hD hE).1 h)
  rw [val] at key
  rw [← key]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun e => by
    simp only [funext_iff, Function.comp_apply])

end SkewExistenceAyb.Components
