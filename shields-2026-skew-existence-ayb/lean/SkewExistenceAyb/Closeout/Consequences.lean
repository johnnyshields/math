/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cited.Unconditional
import SkewExistenceAyb.Components.Orders
import SkewExistenceAyb.Components.Specializations

/-!
# Connected consequences of the first composition theorem

`thm:component-classes` and `cor:generic-specialization` with `thm:connected` supplied by
`thm:first-mark`, which is the only remaining hypothesis.
-/

namespace SkewExistenceAyb.Closeout

open SkewGluing SkewExistenceAyb.Classification SkewExistenceAyb.Components
open scoped Nat

variable {D E F : Diagram}

/-- **`thm:component-classes`, matching by presentations**, from `thm:first-mark`. -/
theorem cellSchur_eq_iff_matching_presentations (hFM : FirstMarkStatement) (hD : IsSkew D)
    (hE : IsSkew E) :
    cellSchur D = cellSchur E ↔ ∃ e : edgeComponents D ≃ edgeComponents E, ∀ C,
      ∃ P Q : Classification.Presentation, P.IsLegal ∧ P.Related Q ∧ P.Presents C.1 ∧
        Q.Presents (e C).1 :=
  Components.cellSchur_eq_iff_matching_presentations (Cited.connectedPresentation hFM) hD hE

/-- **`eq:component-count`** with the exponents of `thm:connected`(ii), from `thm:first-mark`. -/
theorem ncard_mates (hFM : FirstMarkStatement) (hD : IsSkew D) :
    ∃ P : Lambda → Classification.Presentation,
      (∀ f ∈ componentFunctions D, ∃ C ∈ edgeComponents D, cellSchur C = f ∧
        IsIrreducibleFactorization (P f).first (P f).marks ∧ (P f).Presents C) ∧
      (mates D).ncard =
        Nat.multinomial (componentFunctions D).toFinset
            (fun f => (componentFunctions D).count f) *
          2 ^ ∑ f ∈ (componentFunctions D).toFinset,
            (componentFunctions D).count f * (P f).asymmetryCount :=
  ncard_mates_of_connectedCount (Cited.connectedCount hFM) hD

/-- Proportionality of the skew functions of `lam / mu` and `lam' / mu'` in one of the six
conventions of `cor:generic-specialization`: Macdonald, Hall--Littlewood or Jack, `P` or `Q`. -/
def GenericProportional (lam mu lam' mu' : YoungDiagram) : Prop :=
  Proportional (psiStrip macdonaldWeight) lam mu lam' mu' ∨
  Proportional (phiStrip macdonaldWeight) lam mu lam' mu' ∨
  Proportional (psiStrip hallLittlewoodWeight) lam mu lam' mu' ∨
  Proportional (phiStrip hallLittlewoodWeight) lam mu lam' mu' ∨
  Proportional (psiStrip jackWeight) lam mu lam' mu' ∨
  Proportional (phiStrip jackWeight) lam mu lam' mu'

/-- **`cor:generic-specialization`**, the first assertion in all six conventions. -/
theorem cellSchur_eq_of_genericProportional {lam mu lam' mu' : YoungDiagram} (hmu : mu ≤ lam)
    (hmu' : mu' ≤ lam') (h : GenericProportional lam mu lam' mu') :
    cellSchur (skewDiagram lam mu) = cellSchur (skewDiagram lam' mu') := by
  rcases h with h | h | h | h | h | h
  exacts [cellSchur_eq_of_macdonaldP hmu hmu' h, cellSchur_eq_of_macdonaldQ hmu hmu' h,
    cellSchur_eq_of_hallLittlewoodP hmu hmu' h, cellSchur_eq_of_hallLittlewoodQ hmu hmu' h,
    cellSchur_eq_of_jackP hmu hmu' h, cellSchur_eq_of_jackQ hmu hmu' h]

/-- The connected diagrams, one for each translation class, whose skew function is generically
proportional to that of `lam / mu`. -/
def genericMates (lam mu : YoungDiagram) : Set Diagram :=
  {G | ∃ lam' mu' : YoungDiagram, mu' ≤ lam' ∧ IsConnectedSkew (skewDiagram lam' mu') ∧
    G = SkewGluing.normalize (skewDiagram lam' mu') ∧ GenericProportional lam mu lam' mu'}

theorem genericMates_subset {lam mu : YoungDiagram} (hmu : mu ≤ lam) :
    genericMates lam mu ⊆ normalizedSchurClass (skewDiagram lam mu) := by
  rintro G ⟨lam', mu', hmu', hc, rfl, h⟩
  refine ⟨isConnectedSkew_normalize hc, ?_, sw_normalize hc.2.1⟩
  rw [SkewGluing.normalize, cellSchur_translate]
  exact (cellSchur_eq_of_genericProportional hmu hmu' h).symm

/-- **`cor:generic-specialization`, the count**: for a connected `F = lam / mu` with an
irreducible factorization of exponent `r`, at most `2 ^ r` connected diagrams up to translation
have a generically proportional function.  Conditional on `thm:first-mark`. -/
theorem ncard_genericMates_le (hFM : FirstMarkStatement) {lam mu : YoungDiagram}
    (hmu : mu ≤ lam) {P : Classification.Presentation}
    (hP : IsIrreducibleFactorization P.first P.marks)
    (hPF : P.Presents (skewDiagram lam mu)) :
    (genericMates lam mu).Finite ∧ (genericMates lam mu).ncard ≤ 2 ^ P.asymmetryCount := by
  have hcard := ncard_normalizedSchurClass_eq (Cited.connectedCount hFM) hP hPF
  have hfin : (normalizedSchurClass (skewDiagram lam mu)).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hcard]; positivity)
  exact ⟨hfin.subset (genericMates_subset hmu),
    hcard ▸ Set.ncard_le_ncard (genericMates_subset hmu) hfin⟩

/-- The exponent of the previous theorem exists for every connected `F`. -/
theorem exists_ncard_genericMates_le (hFM : FirstMarkStatement) {lam mu : YoungDiagram}
    (hmu : mu ≤ lam) (hF : IsConnectedSkew (skewDiagram lam mu)) :
    ∃ P : Classification.Presentation, IsIrreducibleFactorization P.first P.marks ∧
      P.Presents (skewDiagram lam mu) ∧
      (genericMates lam mu).Finite ∧ (genericMates lam mu).ncard ≤ 2 ^ P.asymmetryCount := by
  obtain ⟨P, hP, hPF⟩ := exists_irreducibleFactorization hF
  exact ⟨P, hP, hPF, ncard_genericMates_le hFM hmu hP hPF⟩

/-- **`cor:generic-specialization`, the last sentence**: if a connected `F` admits no proper
chart, a connected diagram with a generically proportional function is a translate of `F` or of
`F*`.  Conditional on `thm:first-mark`. -/
theorem isTranslate_or_rotate_of_genericProportional (hFM : FirstMarkStatement)
    {lam mu lam' mu' : YoungDiagram} (hmu : mu ≤ lam) (hmu' : mu' ≤ lam')
    (hF : IsConnectedSkew (skewDiagram lam mu)) (hG : IsConnectedSkew (skewDiagram lam' mu'))
    (hc : ¬ HasProperChart (skewDiagram lam mu)) (h : GenericProportional lam mu lam' mu') :
    IsTranslate (skewDiagram lam mu) (skewDiagram lam' mu') ∨
      IsTranslate (rotate (skewDiagram lam mu)) (skewDiagram lam' mu') :=
  isTranslate_or_rotate_of_not_hasProperChart hFM hF hG
    (cellSchur_eq_of_genericProportional hmu hmu' h).symm hc

end SkewExistenceAyb.Closeout
