/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Components.Orders

/-!
# Binomial identities among skew Schur functions

The paragraph of `sec:components` following `thm:component-classes`: for a nonzero integer `a`,
`a ∏ s_{D_i} = b ∏ s_{E_j}` if and only if `a = b` and the edge components of all the factors
`D_i` can be matched, with multiplicity, with those of all the factors `E_j`, matched components
having equal skew Schur functions.  The factors are arbitrary skew diagrams, the empty diagram
included, and the lists may be empty.

The matching by equal functions is unconditional.  The matching by the presentations of
`thm:connected`(i) takes that theorem as a hypothesis.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing

variable {L M : List Diagram}

/-! ### A product is one skew Schur function -/

/-- **A product of skew Schur functions is the skew Schur function of a disjoint sum.** -/
theorem glueList_compress_spec : ∀ {L : List Diagram}, (∀ D ∈ L, IsSkew D) →
    IsReduced (glueList (L.map compress)) ∧ IsSkew (glueList (L.map compress)) ∧
      cellSchur (glueList (L.map compress)) = (L.map cellSchur).prod
  | [], _ => ⟨isReduced_empty, fun x hx => by simp at hx, by simp [cellSchur_empty]⟩
  | D :: L, h => by
    obtain ⟨h1, h2, h3⟩ := glueList_compress_spec fun E hE => h E (List.mem_cons_of_mem _ hE)
    have hD := h D List.mem_cons_self
    have hr := isReduced_compress D
    rw [List.map_cons, glueList_cons]
    refine ⟨isReduced_glue hr h1, isSkew_glue hr h1 (isSkew_compress hD) h2, ?_⟩
    rw [cellSchur_glue hr h1, h3, cellSchur_compress hD, List.map_cons, List.prod_cons]

theorem prod_cellSchur_ne_zero (hL : ∀ D ∈ L, IsSkew D) : (L.map cellSchur).prod ≠ 0 := by
  obtain ⟨-, hs, e⟩ := glueList_compress_spec hL
  exact e ▸ cellSchur_ne_zero hs

/-- **The multipliers agree**: the leading monomial coefficient of a product of skew Schur
functions is one. -/
theorem eq_of_smul_prod_cellSchur_eq (hL : ∀ D ∈ L, IsSkew D) (hM : ∀ E ∈ M, IsSkew E)
    {a b : ℤ} (ha : a ≠ 0) (h : a • (L.map cellSchur).prod = b • (M.map cellSchur).prod) :
    a = b ∧ (L.map cellSchur).prod = (M.map cellSchur).prod := by
  obtain ⟨-, sL, eL⟩ := glueList_compress_spec hL
  obtain ⟨-, sM, eM⟩ := glueList_compress_spec hM
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have key : cellSchur (glueList (L.map compress))
      = ((a : ℚ)⁻¹ * b) • cellSchur (glueList (M.map compress)) := by
    rw [eL, eM, mul_smul, Int.cast_smul_eq_zsmul, ← h, ← Int.cast_smul_eq_zsmul ℚ a,
      inv_smul_smul₀ haQ]
  have hc := (eq_and_colCount_eq_of_smul sL sM key).1
  rw [inv_mul_eq_one₀ haQ, Int.cast_inj] at hc
  subst hc
  exact ⟨rfl, smul_right_injective Lambda ha h⟩

/-! ### The flattened components -/

/-- The multiset of the skew Schur functions of the edge components of all the factors. -/
noncomputable def flatComponentFunctions (L : List Diagram) : Multiset Lambda :=
  (L : Multiset Diagram).bind componentFunctions

theorem prod_flatComponentFunctions (L : List Diagram) :
    (flatComponentFunctions L).prod = (L.map cellSchur).prod := by
  rw [flatComponentFunctions, Multiset.prod_bind, Multiset.map_coe, Multiset.prod_coe]
  exact congrArg List.prod (List.map_congr_left fun D _ => (cellSchur_eq_prod_map D).symm)

theorem irreducible_of_mem_flatComponentFunctions (hL : ∀ D ∈ L, IsSkew D) :
    ∀ p ∈ flatComponentFunctions L, Irreducible p := by
  intro p hp
  obtain ⟨D, hD, hp⟩ := Multiset.mem_bind.1 hp
  obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.1 hp
  exact irreducible_cellSchur (isConnectedSkew_component (hL D (Multiset.mem_coe.1 hD)) hC)

/-- Two products of skew Schur functions agree exactly when the functions of the components of
their factors agree with multiplicity. -/
theorem prod_cellSchur_eq_iff_flatComponentFunctions (hL : ∀ D ∈ L, IsSkew D)
    (hM : ∀ E ∈ M, IsSkew E) :
    (L.map cellSchur).prod = (M.map cellSchur).prod ↔
      flatComponentFunctions L = flatComponentFunctions M := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hrel : Multiset.Rel Associated (flatComponentFunctions L) (flatComponentFunctions M) :=
      UniqueFactorizationMonoid.factors_unique (irreducible_of_mem_flatComponentFunctions hL)
        (irreducible_of_mem_flatComponentFunctions hM)
        (Associated.of_eq (by rw [prod_flatComponentFunctions, prod_flatComponentFunctions, h]))
    rw [← Multiset.rel_eq]
    refine hrel.mono fun p hp q hq hpq => ?_
    have skew : ∀ {N : List Diagram}, (∀ D ∈ N, IsSkew D) → ∀ r ∈ flatComponentFunctions N,
        ∃ C : Diagram, IsSkew C ∧ cellSchur C = r := by
      intro N hN r hr
      obtain ⟨D, hD, hr⟩ := Multiset.mem_bind.1 hr
      obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.1 hr
      exact ⟨C, (isConnectedSkew_component (hN D (Multiset.mem_coe.1 hD)) hC).1, rfl⟩
    obtain ⟨C, sC, rfl⟩ := skew hL p hp
    obtain ⟨C', sC', rfl⟩ := skew hM q hq
    exact cellSchur_eq_of_associated sC sC' hpq
  · rw [← prod_flatComponentFunctions, ← prod_flatComponentFunctions, h]

/-! ### The criterion -/

/-- **The product criterion**, by multisets of component functions. -/
theorem smul_prod_cellSchur_eq_iff (hL : ∀ D ∈ L, IsSkew D) (hM : ∀ E ∈ M, IsSkew E)
    {a b : ℤ} (ha : a ≠ 0) :
    a • (L.map cellSchur).prod = b • (M.map cellSchur).prod ↔
      a = b ∧ flatComponentFunctions L = flatComponentFunctions M := by
  rw [← prod_cellSchur_eq_iff_flatComponentFunctions hL hM]
  exact ⟨eq_of_smul_prod_cellSchur_eq hL hM ha, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

/-- The occurrences of edge components among the factors of a list. -/
abbrev FlatComponent (L : List Diagram) : Type :=
  Σ i : Fin L.length, edgeComponents (L.get i)

theorem map_univ_flatComponent (L : List Diagram) :
    (univ : Finset (FlatComponent L)).val.map (fun C => cellSchur C.2.1)
      = flatComponentFunctions L := by
  have e : (univ.val.map L.get : Multiset Diagram) = L := by
    rw [Fin.univ_val_map, List.ofFn_get]
  have inner : ∀ D : Diagram,
      (univ : Finset (edgeComponents D)).val.map (fun C => cellSchur C.1)
        = componentFunctions D := fun D => by
    rw [univ_eq_attach, attach_val]
    exact Multiset.attach_map_val' _ cellSchur
  rw [flatComponentFunctions, ← e, Multiset.bind_map]
  change Multiset.map _ (Multiset.sigma univ.val fun i => univ.val) = _
  rw [Multiset.sigma, Multiset.map_bind]
  refine Multiset.bind_congr fun i _ => ?_
  rw [Multiset.map_map]
  exact inner (L.get i)

private theorem card_fiber_eq_count {δ γ : Type*} [Fintype δ] [DecidableEq γ] (k : δ → γ) (c : γ) :
    Fintype.card {x // k x = c} = (univ.val.map k).count c := by
  classical
  rw [Multiset.count_map, Fintype.card_subtype, card_def, filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => eq_comm)

private theorem map_univ_eq_iff_exists_equiv {α β γ : Type*} [Fintype α] [Fintype β]
    (f : α → γ) (g : β → γ) :
    univ.val.map f = univ.val.map g ↔ ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  classical
  constructor
  · intro h
    have e : ∀ c, {a // f a = c} ≃ {b // g b = c} := fun c =>
      Fintype.equivOfCardEq (by
        convert (card_fiber_eq_count f c).trans
          ((congrArg (Multiset.count c) h).trans (card_fiber_eq_count g c).symm))
    exact ⟨Equiv.ofFiberEquiv e, fun a => Equiv.ofFiberEquiv_map e a⟩
  · rintro ⟨e, he⟩
    rw [show f = g ∘ e from funext fun a => (he a).symm, ← Multiset.map_map]
    exact congrArg (Multiset.map g) (Multiset.map_univ_val_equiv e)

/-- **The product criterion**: the multipliers agree and the components of all the factors are
matched bijectively with equal skew Schur functions. -/
theorem smul_prod_cellSchur_eq_iff_exists_matching (hL : ∀ D ∈ L, IsSkew D)
    (hM : ∀ E ∈ M, IsSkew E) {a b : ℤ} (ha : a ≠ 0) :
    a • (L.map cellSchur).prod = b • (M.map cellSchur).prod ↔
      a = b ∧ ∃ e : FlatComponent L ≃ FlatComponent M,
        ∀ C, cellSchur (e C).2.1 = cellSchur C.2.1 := by
  rw [smul_prod_cellSchur_eq_iff hL hM ha, ← map_univ_flatComponent, ← map_univ_flatComponent,
    map_univ_eq_iff_exists_equiv]

/-- **The product criterion, by presentations**, conditional on `thm:connected`(i). -/
theorem smul_prod_cellSchur_eq_iff_matching_presentations (h : Classification.ConnectedPresentationStatement)
    (hL : ∀ D ∈ L, IsSkew D) (hM : ∀ E ∈ M, IsSkew E) {a b : ℤ} (ha : a ≠ 0) :
    a • (L.map cellSchur).prod = b • (M.map cellSchur).prod ↔
      a = b ∧ ∃ e : FlatComponent L ≃ FlatComponent M, ∀ C,
        ∃ P Q : Classification.Presentation,
          P.IsLegal ∧ P.Related Q ∧ P.Presents C.2.1 ∧ Q.Presents (e C).2.1 := by
  rw [smul_prod_cellSchur_eq_iff_exists_matching hL hM ha]
  refine and_congr_right' (exists_congr fun e => forall_congr' fun C => ?_)
  rw [eq_comm]
  exact h C.2.1 (e C).2.1
    (isConnectedSkew_component (hL _ (List.get_mem _ _)) C.2.2)
    (isConnectedSkew_component (hM _ (List.get_mem _ _)) (e C).2.2)

/-- Against the empty product: the multipliers agree and every factor is empty. -/
theorem smul_prod_cellSchur_eq_intCast_iff (hL : ∀ D ∈ L, IsSkew D) {a b : ℤ} (ha : a ≠ 0) :
    a • (L.map cellSchur).prod = (b : Lambda) ↔ a = b ∧ ∀ D ∈ L, D = ∅ := by
  have h := smul_prod_cellSchur_eq_iff (M := []) (b := b) hL (by simp) ha
  rw [List.map_nil, List.prod_nil, zsmul_one] at h
  rw [h]
  refine and_congr_right' ?_
  change (L : Multiset Diagram).bind componentFunctions = 0 ↔ _
  rw [← Multiset.card_eq_zero, Multiset.card_bind, Multiset.map_coe, Multiset.sum_coe,
    List.sum_eq_zero_iff, List.forall_mem_map]
  refine forall₂_congr fun D _ => ?_
  rw [Function.comp_apply, componentFunctions, Multiset.card_map, card_val, card_eq_zero]
  refine ⟨fun h => ?_, fun h => h ▸ edgeComponents_empty⟩
  rw [← biUnion_edgeComponents (D := D), h, biUnion_empty]

end SkewExistenceAyb.Components
