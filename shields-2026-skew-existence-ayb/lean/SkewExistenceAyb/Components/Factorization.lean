/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.Irreducibility
import SkewExistenceAyb.Components.Leading

/-!
# The component factorization of a skew Schur function

`thm:component-classes`, first part: two skew diagrams, connected or not, have the same skew
Schur function if and only if the multisets of the skew Schur functions of their edge
components agree, equivalently the components can be matched bijectively.  The proof is the
irreducibility of the skew Schur function of a connected diagram, unique factorization in `Λ`,
and the equality of proportional skew Schur functions.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing MvPolynomial

variable {D E : Diagram}

theorem cellSchur_eq_prod_map (D : Diagram) :
    cellSchur D = ((edgeComponents D).val.map cellSchur).prod := by
  change ∏ C ∈ edgeComponents D, connectedSchur C = ∏ C ∈ edgeComponents D, cellSchur C
  refine prod_congr rfl fun C hC => ?_
  obtain ⟨x, hx, -⟩ := mem_edgeComponents.1 hC
  have hcomp : edgeComponents C = {C} :=
    edgeComponents_eq_singleton (isEdgeConnected_component hC)
  rw [cellSchur, hcomp, prod_singleton]

theorem irreducible_cellSchur {C : Diagram} (hC : IsConnectedSkew C) :
    Irreducible (cellSchur C) := by
  rw [cellSchur_of_isConnectedSkew hC]
  exact irreducible_schur _ _

/-- Associated skew Schur functions of skew diagrams are equal. -/
theorem cellSchur_eq_of_associated (hD : IsSkew D) (hE : IsSkew E)
    (h : Associated (cellSchur D) (cellSchur E)) : cellSchur D = cellSchur E := by
  obtain ⟨u, hu⟩ := h.symm
  obtain ⟨c, -, hc⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 u.isUnit)
  have hsmul : cellSchur D = c • cellSchur E := by
    rw [← hu, hc, smul_eq_C_mul, mul_comm]
  rw [hsmul, (eq_and_colCount_eq_of_smul hD hE hsmul).1, one_smul]

/-- **`thm:component-classes`, factorization**: two skew diagrams have the same skew Schur
function if and only if the multisets of the functions of their components agree. -/
theorem cellSchur_eq_iff_components (hD : IsSkew D) (hE : IsSkew E) :
    cellSchur D = cellSchur E ↔
      (edgeComponents D).val.map cellSchur = (edgeComponents E).val.map cellSchur := by
  constructor
  · intro h
    have irr : ∀ {F : Diagram}, IsSkew F → ∀ p ∈ (edgeComponents F).val.map cellSchur,
        Irreducible p := by
      intro F hF p hp
      obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.1 hp
      exact irreducible_cellSchur (isConnectedSkew_component hF hC)
    have hrel : Multiset.Rel Associated ((edgeComponents D).val.map cellSchur)
        ((edgeComponents E).val.map cellSchur) :=
      UniqueFactorizationMonoid.factors_unique (irr hD) (irr hE)
        (Associated.of_eq (by rw [← cellSchur_eq_prod_map, ← cellSchur_eq_prod_map]; exact h))
    rw [← Multiset.rel_eq]
    refine hrel.mono fun a ha b hb hab => ?_
    obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨C', hC', rfl⟩ := Multiset.mem_map.1 hb
    exact cellSchur_eq_of_associated (isConnectedSkew_component hD hC).1
      (isConnectedSkew_component hE hC').1 hab
  · intro h
    rw [cellSchur_eq_prod_map D, cellSchur_eq_prod_map E, h]

/-- **`thm:component-classes`, matching**: the skew Schur functions agree exactly when the
components can be matched bijectively with equal functions. -/
theorem cellSchur_eq_iff_exists_matching (hD : IsSkew D) (hE : IsSkew E) :
    cellSchur D = cellSchur E ↔
      ∃ e : edgeComponents D ≃ edgeComponents E, ∀ C, cellSchur (e C).1 = cellSchur C.1 := by
  classical
  have fiber : ∀ (S : Finset Diagram) (f : Lambda),
      Fintype.card {C : S // cellSchur C.1 = f} = (S.val.map cellSchur).count f := by
    intro S f
    rw [Multiset.count_map, ← filter_val, ← card_def, Fintype.card_subtype, univ_eq_attach,
      filter_attach fun C => cellSchur C = f, card_map, card_attach]
    exact congrArg card (filter_congr fun _ _ => eq_comm)
  rw [cellSchur_eq_iff_components hD hE]
  constructor
  · intro h
    have e : ∀ f, {C : edgeComponents D // cellSchur C.1 = f} ≃
        {C : edgeComponents E // cellSchur C.1 = f} := fun f =>
      Fintype.equivOfCardEq (by rw [fiber, fiber, h])
    exact ⟨Equiv.ofFiberEquiv e, fun C => Equiv.ofFiberEquiv_map e C⟩
  · rintro ⟨e, he⟩
    ext f
    rw [← fiber, ← fiber]
    exact Fintype.card_congr (e.subtypeEquiv fun C => by rw [he])

/-- A connected diagram has no disconnected mate. -/
theorem isConnectedSkew_of_cellSchur_eq (hD : IsConnectedSkew D) (hE : IsSkew E)
    (h : cellSchur D = cellSchur E) : IsConnectedSkew E := by
  have hc := congrArg Multiset.card ((cellSchur_eq_iff_components hD.1 hE).1 h)
  rw [Multiset.card_map, Multiset.card_map, edgeComponents_eq_singleton hD.2] at hc
  obtain ⟨C, hC⟩ := card_eq_one.1 (show (edgeComponents E).card = 1 from hc.symm)
  have : C = E := by
    have := biUnion_edgeComponents (D := E)
    rwa [hC, singleton_biUnion] at this
  exact isConnectedSkew_component hE (by rw [hC, this]; exact mem_singleton_self _)

theorem colCount_eq_of_cellSchur_eq (hD : IsSkew D) (hE : IsSkew E)
    (h : cellSchur D = cellSchur E) (k : ℕ) : colCount D k = colCount E k :=
  (eq_and_colCount_eq_of_smul hD hE (c := 1) (by rw [one_smul, h])).2 k

theorem colCount_of_card_le {k : ℕ} (h : D.card ≤ k) : colCount D k = D.card := by
  rw [colCount, filter_true_of_mem fun x _ => (colIndex_lt_card x.2).trans_le h, card_univ,
    Fintype.card_coe]

/-- The area is a Schur invariant. -/
theorem card_eq_of_cellSchur_eq (hD : IsSkew D) (hE : IsSkew E)
    (h : cellSchur D = cellSchur E) : D.card = E.card :=
  (colCount_of_card_le (D := D) (k := D.card + E.card) (by omega)).symm.trans
    ((colCount_eq_of_cellSchur_eq hD hE h _).trans (colCount_of_card_le (by omega)))

end SkewExistenceAyb.Components
