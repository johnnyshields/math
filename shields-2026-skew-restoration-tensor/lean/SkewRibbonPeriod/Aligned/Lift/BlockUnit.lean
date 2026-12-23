-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/BlockUnit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/BlockUnit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/BlockUnit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.BlockFlat
import SkewRibbonPeriod.Empty.ExitCases

/-!
# An occurrence is exactly the prime, not an associate of it

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): each actual
occurrence of the high prime in the proper matrix of the whole parent "is" `s_{Z ∘_η U}`.

A block whose function is associated to the connected Schur function `s_{Z ∘_η U}` equals it
(`block_schur_eq`): both have a unique lightest monomial of coefficient one, so the rational unit
relating them is one.

Sorry-free.

**Differs from the paper's route.**  The paper normalizes the occurrence by a unit of the
coefficient field; the lightest monomial fixes that unit to one.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response

/-- Two associated polynomials, each with a lightest monomial of coefficient one, are equal. -/
theorem eq_of_associated_of_leadC {f g : Lambda} {m m' : ℕ+ →₀ ℕ} (hf : LeadC f m 1)
    (hg : LeadC g m' 1) (h : Associated f g) : f = g := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  have hr0 : r ≠ 0 := hr.1.ne_zero
  have hcg : ∀ k, g.coeff k = r * f.coeff k := fun k => by
    rw [← hu, hr.2, mul_comm, coeff_C_mul]
  have hmm : m = m' := by
    by_contra hne
    have h1 : g.coeff m ≠ 0 := by
      rw [hcg, hf.1]; simpa using hr0
    have h2 : f.coeff m' ≠ 0 := by
      intro h0; have := hcg m'; rw [h0, mul_zero, hg.1] at this; exact one_ne_zero this
    have a := hg.2 m h1 hne
    have b := hf.2 m' h2 (Ne.symm hne)
    omega
  subst hmm
  have := hcg m
  rw [hf.1, hg.1, mul_one] at this
  rw [← hu, hr.2, ← this, C_1, mul_one]

/-- A profile function has a lightest monomial of coefficient one. -/
theorem leadC_profile_schur {m : ℕ} (P : Profile m) : ∃ μ, LeadC P.schur μ 1 := by
  rw [Profile.schur_eq_betaDet]
  exact ⟨_, leadC_betaDet P.xi_strictAnti P.zeta_strictAnti
    (fun i => by have := P.xi_sub_zeta i; have := P.r_pos i; omega)⟩

/-- **An occurrence is exactly the prime.**  A block of the proper matrix whose determinant the
connected Schur function `Q = s_X` divides is a profile function equal to `Q` itself. -/
theorem block_schur_eq {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e) {X : Diagram}
    (hX : IsConnectedSkew X)
    (hdiv : cellSchur X ∣ Chain.win (jtFun P) (s + 1) s (e - s + 1)) :
    ∃ Pr : Profile (e - s), Pr.schur = cellSchur X ∧
      Pr.schur = Chain.win (jtFun P) (s + 1) s (e - s + 1) ∧
      betaDet (fun i : Fin (e - s) => Pr.xi i.succ) (fun i : Fin (e - s) => Pr.zeta i.castSucc) =
        Chain.win (jtFun P) (s + 2) s (e - s) := by
  have hQ : Prime (cellSchur X) := (irreducible_cellSchur_connected hX).prime
  obtain ⟨Pr, hass, h1, h2⟩ := block_assoc P hb hQ hdiv
  obtain ⟨μ, hμ⟩ := leadC_profile_schur Pr
  obtain ⟨ν, hν⟩ := leadC_cellSchur hX
  exact ⟨Pr, eq_of_associated_of_leadC hμ hν hass.symm, h1, h2⟩

end SkewRibbonPeriod
