-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/FullImageTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/FullImageTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/FullImageTop.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.FullImageCoprime
import SkewRibbonPeriod.Aligned.TriangularTop
import SkewRibbonPeriod.Aligned.Statements

/-!
# The reduced numerator is linear in its top generator and irreducible

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`).

With `Φ_η(P) = s_E c` and `c` pivot-free, the triangular top-degree lemma shows that the top
generator of `P` is `h_R`, where `h_{Rq+u}` is the top generator of `s_E`, with degree one.
Any factorization of `P` has a factor free of `h_R`; its image divides `s_E c` without `s_E`, hence
divides the pivot-free `c`, and so involves no pivot, which forces that factor to be constant.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

section Abstract

variable {p : ℕ+} {w : ℕ} {y : ℕ+ → Lambda}

/-- A nonconstant polynomial has a top generator. -/
theorem exists_top_index {P : Lambda} (hP : P.vars.Nonempty) :
    ∃ R' : ℕ+, 1 ≤ degreeOf R' P ∧ ∀ j, R' < j → degreeOf j P = 0 := by
  obtain ⟨R', hR', hsup⟩ := Finset.exists_mem_eq_sup P.vars hP id
  refine ⟨R', ?_, fun j hj => ?_⟩
  · have := mem_vars_iff_degreeOf_ne_zero.1 hR'
    omega
  · by_contra hne
    have hv : j ∈ P.vars := mem_vars_iff_degreeOf_ne_zero.2 hne
    have : j ≤ P.vars.sup id := Finset.le_sup (f := id) hv
    rw [hsup] at this
    exact absurd hj (not_lt.2 this)

/-- A nonconstant polynomial's pivot image has a pivot in its variables. -/
theorem top_structure_of_image (hdiag : ∀ j, degreeOf (pv p w j) (y j) = 1)
    (hoff : ∀ j k, pv p w j < k → degreeOf k (y j) = 0) {e c P : Lambda} {R : ℕ+}
    (he : Prime e) (heR : degreeOf (pv p w R) e = 1)
    (hefree : ∀ j, R < j → degreeOf (pv p w j) e = 0) (hc0 : c ≠ 0)
    (hcfree : ∀ j, degreeOf (pv p w j) c = 0) (hP : aeval y P = e * c) :
    P ≠ 0 ∧ degreeOf R P = 1 ∧ (∀ j, R < j → degreeOf j P = 0) ∧ Irreducible P := by
  have hinj : Function.Injective (aeval y : Lambda → Lambda) := by
    rw [← pivotSub_comp_pivotEmb (p := p) (w := w) (y := y)]
    exact (pivotSub_injective hdiag hoff).comp pivotEmb_injective
  have he0 : e ≠ 0 := he.ne_zero
  have hP0 : P ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact mul_ne_zero he0 hc0 hP.symm
  have hdegR : degreeOf (pv p w R) (aeval y P) = 1 := by
    rw [hP, degreeOf_mul_add he0 hc0, heR, hcfree]
  have habove : ∀ j, R < j → degreeOf (pv p w j) (aeval y P) = 0 := by
    intro j hj
    rw [hP, degreeOf_mul_add he0 hc0, hefree j hj, hcfree]
  -- the top index of `P` is `R`
  have hvars : P.vars.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, vars_eq_empty_iff_eq_C] at hne
    rw [hne] at hdegR
    simp at hdegR
  obtain ⟨R', hd1, hab⟩ := exists_top_index hvars
  obtain ⟨htop, habove'⟩ := degreeOf_aeval_top hdiag hoff hP0 hd1 hab
  have hRR : R' = R := by
    rcases lt_trichotomy R' R with h | h | h
    · have := habove' R h; omega
    · exact h
    · have := habove R' h; omega
  subst hRR
  have hdeg1 : degreeOf R' P = 1 := by rw [← htop, hdegR]
  refine ⟨hP0, hdeg1, hab, ?_⟩
  -- irreducibility
  have hfac : ∀ A B : Lambda, P = A * B → degreeOf R' A = 0 → IsUnit A := by
    intro A B hAB hA0
    have hA : A ≠ 0 := left_ne_zero_of_mul (hAB ▸ hP0)
    have hB : B ≠ 0 := right_ne_zero_of_mul (hAB ▸ hP0)
    by_cases hvA : A.vars.Nonempty
    · exfalso
      have hAab : ∀ j, R' ≤ j → degreeOf j A = 0 := by
        intro j hj
        rcases hj.lt_or_eq with h | h
        · have := hab j h
          rw [hAB, degreeOf_mul_add hA hB] at this; omega
        · subst h; exact hA0
      obtain ⟨RA, hdA, habA⟩ := exists_top_index hvA
      have hRA : RA < R' := by
        by_contra hge
        push Not at hge
        have := hAab RA hge; omega
      obtain ⟨hAtop, -⟩ := degreeOf_aeval_top hdiag hoff hA hdA habA
      have hΦ : aeval y A * aeval y B = e * c := by rw [← map_mul, ← hAB, hP]
      have hΦA0 : aeval y A ≠ 0 := fun h => by
        rw [h, degreeOf_zero] at hAtop; omega
      have hdA' : 1 ≤ degreeOf (pv p w RA) (aeval y A) := by rw [hAtop]; exact hdA
      have hdv : e ∣ aeval y A * aeval y B := by rw [hΦ]; exact dvd_mul_right _ _
      rcases he.dvd_or_dvd hdv with h | h
      · -- `e ∣ Φ A`, but `Φ A` is free of the top pivot
        obtain ⟨m, hm⟩ := h
        have hm0 : m ≠ 0 := fun h0 => hΦA0 (by rw [hm, h0, mul_zero])
        have h1 := degreeOf_aeval_top hdiag hoff hA hdA habA
        have := h1.2 R' hRA
        rw [hm, degreeOf_mul_add he0 hm0, heR] at this
        omega
      · obtain ⟨m, hm⟩ := h
        have hm0 : m ≠ 0 := fun h0 =>
          mul_ne_zero he0 hc0 (by rw [← hΦ, hm, h0]; ring)
        have hcm : aeval y A * m = c := by
          apply mul_left_cancel₀ he0
          rw [hm] at hΦ
          linear_combination hΦ
        have := hcfree RA
        rw [← hcm, degreeOf_mul_add hΦA0 hm0] at this
        omega
    · rw [Finset.not_nonempty_iff_eq_empty, vars_eq_empty_iff_eq_C] at hvA
      have ha0 : A.coeff 0 ≠ 0 := fun h0 => hA (by rw [hvA, h0, C_0])
      rw [hvA]
      exact (isUnit_iff_ne_zero.2 ha0).map C
  refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · obtain ⟨c0, hc0'⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hu
    rw [hc0'.2, degreeOf_C] at hdeg1
    exact zero_ne_one hdeg1
  · have hA : A ≠ 0 := left_ne_zero_of_mul (hAB ▸ hP0)
    have hB : B ≠ 0 := right_ne_zero_of_mul (hAB ▸ hP0)
    have hs := degreeOf_mul_add hA hB R'
    rw [← hAB, hdeg1] at hs
    rcases (by omega : degreeOf R' A = 0 ∨ degreeOf R' B = 0) with h | h
    · exact Or.inl (hfac A B hAB h)
    · exact Or.inr (hfac B A (by rw [hAB, mul_comm]) h)

end Abstract

/-- **The reduced numerator, ordinary source and ordinary fine mark.**  There are relatively prime
`P`, `G` with `Φ_η(G) ≠ 0`, `Φ_η(P) = s_E c` with `c ≠ 0` pivot-free, and `P` nonzero, irreducible,
of degree one in `h_R` and free of every larger generator. -/
theorem numerator_structure {χ : Chart} (hχ : χ.IsProperOrdinary) (hωl : χ.ω.IsLegal)
    {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary) {C : Diagram}
    (hC : IsConnectedSkew C) {k : ℕ} (hk : 1 ≤ k)
    (hper : χ.period.toNat = k * η.period.toNat)
    (hs : cellSchur χ.parent = cellSchur (η.compose C)) (R : ℕ+)
    (hR : span χ.ω.E = pv (periodPNat η hη) η.width R) :
    ∃ P G c : Lambda, IsRelPrime P G ∧ compositionMap η G ≠ 0 ∧
      compositionMap η P = cellSchur χ.ω.E * c ∧ c ≠ 0 ∧
      (∀ j : ℕ+, c.degreeOf (pv (periodPNat η hη) η.width j) = 0) ∧
      P ≠ 0 ∧ degreeOf R P = 1 ∧ (∀ j, R < j → degreeOf j P = 0) ∧ Irreducible P := by
  obtain ⟨P, G, c, hPG, hG0, hΦ, hc0, hcfree⟩ :=
    phi_cofactor_pivot_free hχ hωl hη ho hC hk hper hs R hR
  obtain ⟨hdiag, hoff⟩ := freshPivotCoefficient hη
  have hform : compositionMap η = aeval (fun j => compositionMap η (X j)) :=
    MvPolynomial.aeval_unique (compositionMap η)
  have hE : IsConnectedSkew χ.ω.E := hωl.1.1
  have hprime : Prime (cellSchur χ.ω.E) := (irreducible_cellSchur_connected hE).prime
  have hLn : ((pv (periodPNat η hη) η.width R : ℕ+) : ℕ) = span χ.ω.E := by rw [hR]
  have heR : degreeOf (pv (periodPNat η hη) η.width R) (cellSchur χ.ω.E) = 1 :=
    degreeOf_cellSchur_span hE _ hLn
  have hefree : ∀ j, R < j → degreeOf (pv (periodPNat η hη) η.width j) (cellSchur χ.ω.E) = 0 := by
    intro j hj
    apply degreeOf_eq_zero_of_notMem_supported (cellSchur_mem_smallGens hE.1)
    intro hmem
    have hmem' : ((pv (periodPNat η hη) η.width j : ℕ+) : ℕ) ≤ span χ.ω.E := hmem
    have hlt : pv (periodPNat η hη) η.width R < pv (periodPNat η hη) η.width j := by
      have hp := (periodPNat η hη).pos
      have hRj : (R : ℕ) < j := hj
      show ((pv (periodPNat η hη) η.width R : ℕ+) : ℕ) < ((pv (periodPNat η hη) η.width j : ℕ+) : ℕ)
      simp only [pv_coe]
      have := Nat.mul_lt_mul_of_pos_right hRj (by exact_mod_cast hp : 0 < (periodPNat η hη : ℕ))
      omega
    have := (PNat.coe_lt_coe _ _).2 hlt
    omega
  obtain ⟨hP0, hd1, hab, hirr⟩ := top_structure_of_image
    (y := fun j => compositionMap η (X j)) hdiag hoff hprime heR hefree hc0 hcfree
    (by rw [← hform]; exact hΦ)
  exact ⟨P, G, c, hPG, hG0, hΦ, hc0, hcfree, hP0, hd1, hab, hirr⟩

end SkewRibbonPeriod
