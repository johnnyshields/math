/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonMixedBalancedGaps
import SkewRestorationBash.MixedUnitSelectedPrime

/-!
# The first-birth order of the scalar units in the intact coherent product

`MixedUnitFirstProductOrder` (the scalar counterpart of `selected_native_first_product_order`)
holds.  The parity embedding sends the coherent unit to the physical letter `h₁` and the coherent
coframe of a profile to the physical coframe of its parity profile with every degree doubled
(`birth_parity_coframe`).  The unit start inventory of the profile is the `h₁` start inventory of
the parity profile with doubled starts (`selected_native_birth_starts_parity_eq_map`), and the
coherent unit valuation is the valuation at the one-cell prime (`birth_odd_unit_valuation`,
`selected_singleton_valuation_eq_birth`).  So `selected_native_first_product_order` for the
one-cell prime applies to the parity profiles, and its orders at degrees `2 d` are the unit orders
at degrees `d`.

Sorry-free.
-/

namespace SkewRestorationBash

open CornerGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe SkewAreaInduction SkewCofactorIndependence

attribute [local instance] Classical.propDecidable

/-- A selected coordinate of the one-cell diagram, whose prime is the unit letter `h₁`. -/
theorem exists_unit_selected_coordinate :
    ∃ (D : CornerGluing.Diagram) (hD : CornerGluing.IsConnectedSkew D)
      (c : SelectedCoordinate D hD), c.top = 1 ∧
        CornerGluing.cellSchur D hD.1 = MvPolynomial.X c.top := by
  have hD : CornerGluing.IsConnectedSkew ({(0, 0)} : CornerGluing.Diagram) :=
    GluingCore.isConnectedSkew_singleton (0, 0)
  obtain ⟨c⟩ := exists_selectedCoordinate hD
  have hspan : CornerGluing.span ({(0, 0)} : CornerGluing.Diagram) = 1 := by
    unfold CornerGluing.span
    decide
  have ht : c.top = 1 := by
    apply PNat.eq
    rw [c.span_eq, hspan]
    rfl
  refine ⟨_, hD, c, ht, ?_⟩
  rw [CornerGluing.cellSchur_eq_gluing, GluingCore.cellSchur_singleton, ht]

private theorem mixedBirthAt_map_two (xs : List ℤ) (i : ℕ) :
    mixedBirthAt (xs.map (2 * ·)) i = 2 * mixedBirthAt xs i := by
  cases i with
  | zero => simp [mixedBirthAt]
  | succ j =>
    change (xs.map (2 * ·)).getD j 0 = 2 * xs.getD j 0
    have h := List.getD_map (l := xs) (n := j) (d := (0 : ℤ)) (f := fun a : ℤ => 2 * a)
    simpa using h

private theorem birth_minimum_doubled {xs ys : List ℤ} {k T : ℕ}
    (h : MixedBirthMinimum xs ys k T) :
    MixedBirthMinimum (xs.map (2 * ·)) (ys.map (2 * ·)) k (2 * T) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i, j, hi, hj, hij, hs⟩ := h.attained
    refine ⟨i, j, by simpa using hi, by simpa using hj, hij, ?_⟩
    rw [mixedBirthAt_map_two, mixedBirthAt_map_two]
    push_cast
    omega
  · intro i j hi hj hij
    simp only [List.length_map] at hi hj
    have := h.minimal hi hj hij
    rw [mixedBirthAt_map_two, mixedBirthAt_map_two]
    push_cast
    omega

private noncomputable def firstBeta {n : ℕ} (P : CornerGluing.Profile n) :=
  profileBetaDiagram (⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩ : SkewGluing.Profile n)

/-- **First-birth order of the scalar units in the intact coherent coframe product.**  The
parity embedding sends the coherent unit to the physical letter `h₁`, the coherent coframes of
two profiles to the physical coframes of their parity profiles with every degree doubled, and the
coherent unit valuation to the valuation at the selected one-cell prime.  The positive-prime
statement `selected_native_first_product_order` applies to the parity profiles. -/
theorem mixed_unit_first_product_order : MixedUnitFirstProductOrder := by
  intro n m P Q k T hT
  obtain ⟨D, hD, c, ht, hf⟩ := exists_unit_selected_coordinate
  have hprime : CornerGluing.cellSchur D hD.1 = CornerGluing.hh 1 := by
    rw [hf, ht]
    simpa using (CornerGluing.hh_pnat 1).symm
  have hv (x : actualField) :
      selectedCoframeValuation c x = birthPhysicalUnitValuation x :=
    selected_singleton_valuation_eq_birth c ht hf x
  have hT' : MixedBirthMinimum
      (selectedNativeBirthStarts (hD := hD) (birthParityProfile P))
      (selectedNativeBirthStarts (hD := hD) (birthParityProfile Q)) k (2 * T) := by
    rw [selected_native_birth_starts_parity_eq_map P hprime,
      selected_native_birth_starts_parity_eq_map Q hprime]
    exact birth_minimum_doubled hT
  obtain ⟨hlt, heq⟩ := selected_native_first_product_order c (birthParityProfile P)
    (birthParityProfile Q) hT'
  have hord (d : ℕ) :
      coframePoleOrder (selectedCoframeValuation c)
        ((physicalCoframe (firstBeta (birthParityProfile P)) *
          physicalCoframe (firstBeta (birthParityProfile Q))).coeff (2 * d)) =
      coframePoleOrder coherentUnitValuation
        ((coframeOf cohLetters (firstBeta P) * coframeOf cohLetters (firstBeta Q)).coeff d) := by
    unfold coframePoleOrder
    rw [hv]
    exact congrArg (fun z => (WithZero.log z).toNat) (birth_parity_product_normal_order P Q d)
  refine ⟨fun d hd => ?_, ?_⟩
  · exact (hord d).symm.trans_le (hlt (2 * d) (by omega))
  · exact (hord T).symm.trans heq

end SkewRestorationBash
