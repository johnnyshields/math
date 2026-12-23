/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.GridAllDer
import SkewRestorationBash.Exit.MultiplePrefixZero

/-!
# A spectator of the family satisfies the hypothesis the grid unknowns read

A derivation of the residue field that kills the raw letters of index below `K` kills the whole
lower field `residueLowerField c.top K`: its constants are a subfield containing the generators.
In particular it kills the residue image of every polynomial of span below `K`, which is
`SpectatorLow`, the hypothesis of `Rational.grid_unknowns_general_der₀`.
-/

namespace SkewRestorationBash

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate MvPolynomial

section Constants

variable {N : ℕ+}

/-- The constants of a derivation of the residue field form an intermediate field. -/
noncomputable def derivationConstants (δ : Derivation ℚ (OtherField N) (OtherField N)) :
    IntermediateField ℚ (OtherField N) where
  carrier := {x | δ x = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [Derivation.leibniz, ha, hb]; simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' := by
    intro q
    simp only [Set.mem_setOf_eq]
    exact δ.map_algebraMap q
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [Derivation.leibniz_inv, ha]; simp
  one_mem' := δ.map_one_eq_zero
  zero_mem' := map_zero δ

/-- **A derivation killing the generators below `K` kills the lower field.** -/
theorem derivation_kills_lowerField (δ : Derivation ℚ (OtherField N) (OtherField N)) (K : ℕ+)
    (hgen : ∀ j : {j : ℕ+ // j ≠ N}, j.1 < K → δ (residueGenerator N j) = 0) :
    ∀ x ∈ residueLowerField N K, δ x = 0 := by
  intro x hx
  have hle : IntermediateField.adjoin ℚ (residueGenerator N ''
      {j : {j : ℕ+ // j ≠ N} | j.1 < K}) ≤ derivationConstants δ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, hj, rfl⟩
    exact hgen j hj
  unfold residueLowerField at hx
  have hinst : SkewCornerDescent.Matrix.instAlgebraRatOtherField N =
      (DivisionRing.toRatAlgebra : Algebra ℚ (OtherField N)) := Subsingleton.elim _ _
  rw [hinst] at hx
  exact hle ((IntermediateField.mem_toSubfield _ _).mp hx)

end Constants

variable {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
  (c : SelectedCoordinate Y hY)

/-- A derivation killing the raw letters of index below `p ≤ c.top` kills the lower field. -/
theorem derivation_kills_lower_of_letters (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    (p : ℕ+) (_hp : (p : ℕ) ≤ (c.top : ℕ)) (hlet : ∀ k < (p : ℕ), δ (residuePhysicalLetters c k) = 0) :
    ∀ x ∈ residueLowerField c.top p, δ x = 0 := by
  apply derivation_kills_lowerField δ p
  intro j hj
  have hne : (j : ℕ+) ≠ c.top := j.2
  have h1 : residuePhysicalLetters c (j.1 : ℕ) = residueGenerator c.top j := by
    unfold residuePhysicalLetters
    have : (CornerGluing.hh ((j.1 : ℕ) : ℤ) : CornerGluing.Lambda) = MvPolynomial.X j.1 :=
      CornerGluing.hh_pnat j.1
    rw [show (((j.1 : ℕ) : ℕ) : ℤ) = ((j.1 : ℕ+) : ℤ) from rfl, this, c.residueMap_other j.1 hne]
    rfl
  rw [← h1]
  exact hlet _ hj

/-- **A family spectator is `SpectatorLow`.**  A derivation killing every raw letter of index
below `p ≤ c.top` kills the residue image of every polynomial of span below `p`. -/
theorem spectatorLow_of_letters (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    (p : ℕ) (hp0 : 0 < p) (hp : p ≤ (c.top : ℕ)) (hlet : ∀ k < p, δ (residuePhysicalLetters c k) = 0) :
    Rational.SpectatorLow c (p : ℤ) δ := by
  refine ⟨fun k hk => hlet k (by exact_mod_cast hk), fun f hf => ?_⟩
  have hK : (⟨p, hp0⟩ : ℕ+) ≤ c.top := by exact_mod_cast hp
  have hmem : c.residueMap f ∈ residueLowerField c.top ⟨p, hp0⟩ := by
    have hsup : f ∈ supported ℚ {j : ℕ+ | j < (⟨p, hp0⟩ : ℕ+)} := by
      apply mem_supported.mpr
      intro j hj
      have h : (j : ℕ) ≤ polynomialSpan f := Finset.le_sup hj
      have h' : (j : ℤ) ≤ polynomialSpan f := by exact_mod_cast h
      have : (j : ℤ) < p := h'.trans_lt hf
      exact_mod_cast this
    apply supported_map_mem_subfield c.residueMap (residueLowerField c.top ⟨p, hp0⟩)
      {j : ℕ+ | j < (⟨p, hp0⟩ : ℕ+)}
    · intro j hj
      have hne : j ≠ c.top := by
        intro e
        have : (j : ℕ) < p := hj
        rw [e] at this
        omega
      exact c.residue_other_mem_lower ⟨p, hp0⟩ j hne hj
    · exact hsup
  exact derivation_kills_lower_of_letters c δ ⟨p, hp0⟩ hp hlet _ hmem

end SkewRestorationBash
