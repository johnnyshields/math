-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/BlockFlat.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/BlockFlat.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/BlockFlat.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.BlockCorner
import SkewRibbonPeriod.Aligned.Lift.ProfileGlue
import SkewRibbonPeriod.Empty.SeamWords

/-!
# The proper corner of an occurrence is spectator-flat

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "Its proper
corner is a nonzero coefficient-field unit: differentiate its actual fine image at `h_{vq+u}`,
obtaining a nonzero multiple of `Φ(∂_{h_v} s_Z)`."

An occurrence of the prime `s_{Z ∘_η U}` in the proper matrix of a profile is a block whose
function is associated to it (`block_assoc`).  The two associated Schur functions have the same
top label (`topVar_eq_of_associated`), so the block's proper corner is a nonzero constant times
`∂_{x_{span Z}} s_{Z ∘_η U}`, which is spectator-flat (`Dlt_block_corner`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response

/-- **Associated connected Schur functions have the same top label.** -/
theorem topVar_eq_of_associated {m m' : ℕ} (P : Profile m) (P' : Profile m')
    (h : Associated P.schur P'.schur) : P.topVar = P'.topVar := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  have hr0 : r ≠ 0 := hr.1.ne_zero
  have hP : P.schur * C r = P'.schur := by rw [← hr.2]; exact hu
  have hP' : P'.schur * C r⁻¹ = P.schur := by
    rw [← hP, mul_assoc, ← C_mul, mul_inv_cancel₀ hr0, C_1, mul_one]
  have key : ∀ {a b : ℕ} (A : Profile a) (B : Profile b) (c : ℚ), c ≠ 0 →
      B.schur = A.schur * C c → A.topVar ≤ B.topVar := by
    intro a b A B c hc hAB
    by_contra hlt
    push Not at hlt
    have h0 := B.pderiv_schur_of_gt (k := A.topVar) (by
      have := B.topVar_coe
      have h2 : B.topVar < A.topVar := hlt
      have h3 : ((B.topVar : ℕ) : ℤ) < ((A.topVar : ℕ) : ℤ) := by exact_mod_cast h2
      omega)
    rw [hAB, mul_comm, derivation_C_mul' (pderiv A.topVar), A.pderiv_schur_top] at h0
    have hne := A.minor_ne_zero
    have h4 : (C c : Lambda) * ((-1) ^ a * betaDet (fun i : Fin a => A.xi i.succ)
        (fun i : Fin a => A.zeta i.castSucc)) ≠ 0 :=
      mul_ne_zero (by simpa using hc) (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hne)
    exact h4 h0
  exact le_antisymm (key P P' _ hr0 hP.symm) (key P' P _ (inv_ne_zero hr0) hP'.symm)

/-- The top label of a fine composite is the pivot of the outer's span. -/
theorem topVar_compose_eq {η : MarkedInner} (hη : η.IsLegal) {Z : Diagram}
    (hZ : IsConnectedSkew Z) :
    (cellProfile (η.compose Z)).2.topVar = (pivotSystemOfMark hη).x (span Z) := by
  have hZc := hη.isConnectedSkew_compose hZ
  apply PNat.coe_injective
  apply Nat.cast_injective (R := ℤ)
  rw [Profile.topVar_coe, ← span_eq_xi_zero hZc]
  have hZne : 1 ≤ span Z := by have := SkewGluing.span_pos hZ; omega
  rw [pivotSystemOfMark_x hη hZne]
  have := MarkedInner.span_compose hZ hη
  have hq := hη.period_pos
  have : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg hq.le
  push_cast
  nlinarith

/-- **The proper corner of an occurrence is spectator-flat.** -/
theorem Dlt_block_corner {η : MarkedInner} (hη : η.IsLegal) {Z : Diagram} (hZ : IsConnectedSkew Z)
    {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hdiv : cellSchur (η.compose Z) ∣ Chain.win (jtFun P) (s + 1) s (e - s + 1)) {s' : ℕ+}
    (hsq : η.period.toNat ≤ (s' : ℕ)) (hs : ∀ i, 1 ≤ i → s' ≠ (pivotSystemOfMark hη).x i)
    {J : ℕ} (hJ : span Z + 1 ≤ J) :
    (pivotSystemOfMark hη).Dlt s' J (Chain.win (jtFun P) (s + 2) s (e - s)) = 0 := by
  have hZc := hη.isConnectedSkew_compose hZ
  set Q := cellSchur (η.compose Z) with hQdef
  have hQ : Prime Q := (irreducible_cellSchur_connected hZc).prime
  obtain ⟨Pr, hass, -, h2⟩ := block_assoc P hb hQ hdiv
  have hQp : Q = (cellProfile (η.compose Z)).2.schur := cellSchur_of_isConnectedSkew hZc
  have hT : Pr.topVar = (pivotSystemOfMark hη).x (span Z) := by
    have hass' : Associated (cellProfile (η.compose Z)).2.schur Pr.schur := hQp ▸ hass
    rw [← topVar_compose_eq hη hZ]
    exact (topVar_eq_of_associated _ _ hass').symm
  obtain ⟨u, hu⟩ := hass
  obtain ⟨r, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  have hS : Pr.schur = C r * Q := by rw [← hu, ← hr.2, mul_comm]
  have hcorner : betaDet (fun i : Fin (e - s) => Pr.xi i.succ)
      (fun i : Fin (e - s) => Pr.zeta i.castSucc) =
      (-1 : Lambda) ^ (e - s : ℕ) * pderiv Pr.topVar Pr.schur := by
    rw [Pr.pderiv_schur_top, ← mul_assoc, ← mul_pow]; simp
  rw [← h2, hcorner, hS, hT, derivation_C_mul']
  have hd := Dlt_pderiv_compose hη hZ hsq hs hJ
  have h1 := PivotSystem.Dlt_intCast_mul (P := pivotSystemOfMark hη) s' J ((-1 : ℤ) ^ (e - s : ℕ))
    (f := C r * pderiv ((pivotSystemOfMark hη).x (span Z)) Q) (by
      rw [PivotSystem.Dlt_mul, PivotSystem.Dlt_C, hd]; simp)
  simpa using h1

end SkewRibbonPeriod
