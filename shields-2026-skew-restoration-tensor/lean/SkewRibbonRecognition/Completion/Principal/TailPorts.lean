-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/Principal/TailPorts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/Principal/TailPorts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/Principal/TailPorts.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.Principal.ResidueCore
import SkewRibbonRecognition.Completion.SelfEmptySum

/-!
# Tail Ports

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:principal-star`.
The reversed port lists, the endpoint cofactors, and coefficientwise reduction in the returned alphabet.

Sorry-free.
-/

namespace SkewRibbonRecognition
open SkewGluing Comparison LineTail Matrix MvPolynomial

/-- Replace the positive moment indices by their actual positive natural labels.
`X 0` in the returned alphabet is *not* used for the zeroth moment. -/
noncomputable def principalLetters : Lambda →+* MvPolynomial ℕ (FractionRing Lambda) :=
  (MvPolynomial.rename (R := FractionRing Lambda) (fun i : ℕ+ => (i : ℕ))).toRingHom.comp
    (MvPolynomial.map (algebraMap ℚ (FractionRing Lambda)))

theorem principalLetters_hh (x y : ℕ) : principalLetters (hh ((x : ℤ) - y)) =
    if y < x then MvPolynomial.X (x-y) else if y = x then 1 else 0 := by
  rcases lt_trichotomy y x with h | rfl | h
  · let j : ℕ+ := ⟨x-y, by omega⟩
    have hj : (x : ℤ) - y = (j : ℤ) := by dsimp [j]; omega
    rw [hj, hh_pnat, ite_eq_left h]
    change MvPolynomial.rename _ (MvPolynomial.map _ (MvPolynomial.X j)) = _
    rw [MvPolynomial.map_X, MvPolynomial.rename_X]
    rfl
  · simp
  · simp [hh_of_neg (show (x : ℤ) - y < 0 by omega), h.not_gt, h.ne']

theorem principalFreeJT_eq (V : Diagram) (hV : IsConnectedSkew V) :
    principalFreeJT V = ((principalLetters.mapMatrix (jt (cellProfile V).2)).submatrix
      (portEquiv V) (portEquiv V)) := by
  apply Matrix.ext
  intro x y
  change _ = principalLetters (hh ((cellProfile V).2.xi (portPerm V x) -
    (cellProfile V).2.zeta (portPerm V y)))
  rw [← portXs_eq_xi hV, ← portYs_eq_zeta hV, principalLetters_hh]
  rfl

theorem principalFreeAdj_eq {V : Diagram} (hV : IsConnectedSkew V)
    (y x : Fin (betaX V).card) : (principalFreeJT V).adjugate y x =
    principalLetters ((jt (cellProfile V).2).adjugate (portEquiv V y) (portEquiv V x)) := by
  rw [principalFreeJT_eq V hV, Matrix.adjugate_submatrix_equiv_self, Matrix.submatrix_apply,
    ← RingHom.map_adjugate]
  rfl

noncomputable def principalGroup {n : ℕ} (P : Profile n) (l : ℤ) : Lambda :=
  ∑ i, ∑ j, if P.xi i - P.zeta j = l then
    (jt P).adjugate (Fin.last n) i * (jt P).adjugate j 0 else 0

theorem principalGroup_eq_tail {n : ℕ} (P : Profile (n+1)) (l : ℤ)
    (hl : l ≤ leastLabel P) : principalGroup P l = principalTailAt P l := by
  classical
  by_cases h : leastLabel P = l
  · subst l
    rw [principalTailAt, ite_eq_left rfl, principalGroup, Finset.sum_eq_single (Fin.last _)]
    · rw [Finset.sum_eq_single (0 : Fin ((n+1)+1))]
      · rw [ite_eq_left (show P.xi (Fin.last (n+1)) - P.zeta 0 = leastLabel P from rfl),
          tailSchur_eq_det, tailSchur_rotate,
          adjugate_fin_succ_eq_det_submatrix, adjugate_fin_succ_eq_det_submatrix]
        simp only [Fin.val_last, Fin.val_zero, Fin.succAbove_last, Fin.succAbove_zero,
          pow_zero, one_mul, ← two_mul, pow_mul, neg_one_sq, one_pow]
        ring
      · intro j _ hj; exact ite_eq_right (fun e => hj (label_eq_least P e).2)
      · simp
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun e => hi (label_eq_least P e).1)
    · simp
  · rw [principalTailAt, ite_eq_right h, principalGroup]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ite_eq_right (by
      have := le_label P i j; omega)

/-- The two endpoints are transported by the *same* reversal. Consequently there is no
permutation sign, and the supported minimum picks the two diagonal cofactors. -/
theorem principal_group_ports {V : Diagram} (hV : IsConnectedSkew V) (l : ℤ)
    (y0 x0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0) (hx0 : portXs V x0 = span V) :
    (∑ x, ∑ y, if (portXs V x : ℤ) - portYs V y = l then
      (principalFreeJT V).adjugate y0 x * (principalFreeJT V).adjugate y x0 else 0) =
    principalLetters (principalGroup (cellProfile V).2 l) := by
  classical
  let e := portEquiv V
  have hy : e y0 = Fin.last _ := by
    apply (cellProfile V).2.zeta_strictAnti.injective
    rw [(cellProfile V).2.zeta_last]
    change (cellProfile V).2.zeta (portPerm V y0) = 0
    rw [← portYs_eq_zeta hV, hy0]; rfl
  have hx : e x0 = 0 := by
    apply (cellProfile V).2.xi_strictAnti.injective
    change (cellProfile V).2.xi (portPerm V x0) = _
    rw [← portXs_eq_xi hV, hx0, EndpointRec.span_eq hV]
  let f (i j : Fin ((cellProfile V).1 + 1)) : Lambda :=
    if (cellProfile V).2.xi i - (cellProfile V).2.zeta j = l then
      (jt (cellProfile V).2).adjugate (Fin.last _) i * (jt (cellProfile V).2).adjugate j 0 else 0
  have hsum : (∑ x, ∑ y, f (e x) (e y)) = principalGroup (cellProfile V).2 l := by
    simp_rw [Equiv.sum_comp e (f _)]
    exact Equiv.sum_comp e (fun i => ∑ j, f i j)
  rw [← hsum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : (portXs V x : ℤ) = (cellProfile V).2.xi (e x) := portXs_eq_xi hV x
  have h2 : (portYs V y : ℤ) = (cellProfile V).2.zeta (e y) := portYs_eq_zeta hV y
  simp only [f, h1, h2]
  split_ifs
  · change (principalFreeJT V).adjugate y0 x * (principalFreeJT V).adjugate y x0 = _
    rw [principalFreeAdj_eq hV, principalFreeAdj_eq hV, map_mul]
    change principalLetters ((jt _).adjugate (e y0) (e x)) *
      principalLetters ((jt _).adjugate (e y) (e x0)) = _
    rw [hy, hx]
  · simp

theorem principal_tail_ports {V : Diagram} (hV : IsConnectedSkew V) {n : ℕ}
    (P : Profile (n+1)) (hP : cellProfile V = ⟨n+1,P⟩) (l : ℤ) (hl : l ≤ leastLabel P)
    (y0 x0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0) (hx0 : portXs V x0 = span V) :
    (∑ x, ∑ y, if (portXs V x : ℤ) - portYs V y = l then
      (principalFreeJT V).adjugate y0 x * (principalFreeJT V).adjugate y x0 else 0) =
    principalLetters (principalTailAt P l) := by
  rw [principal_group_ports hV l y0 x0 hy0 hx0, hP, principalGroup_eq_tail P l hl]

end SkewRibbonRecognition

namespace SkewRibbonRecognition

open Finset Comparison MvPolynomial SkewGluing

section Ring
variable {F : Type*} [Field F] {O : Subring F} {A : F}

/-- Coefficientwise divisibility by the uniformizing element in the local ring. -/
def PrincipalResidue (O : Subring F) (A : F) (P : MvPolynomial ℕ F) : Prop :=
  ∀ ν, ∃ z ∈ O, P.coeff ν = A * z

theorem PrincipalResidue.sum {ι : Type*} (I : Finset ι) (P : ι → MvPolynomial ℕ F)
    (h : ∀ i ∈ I, PrincipalResidue O A (P i)) : PrincipalResidue O A (∑ i ∈ I, P i) := by
  classical
  intro ν
  have e (i : I) := h i i.2 ν
  choose z hz he using e
  refine ⟨∑ i : I, z i, O.sum_mem (fun i _ => hz i), ?_⟩
  rw [coeff_sum, Finset.mul_sum, ← Finset.sum_attach I]
  exact Finset.sum_congr rfl fun i _ => he i

theorem PrincipalResidue.mul_regular {c k : MvPolynomial ℕ F}
    (hc : ∀ ν, c.coeff ν ∈ O) (hk : PrincipalResidue O A k) : PrincipalResidue O A (c * k) :=
  fun ν => by
    simpa only [one_mul] using principal_residue_mul hc
      (b := 1) (fun h => by simpa only [one_mul] using hk h) ν

theorem PrincipalResidue.sub {P Q : MvPolynomial ℕ F}
    (hP : PrincipalResidue O A P) (hQ : PrincipalResidue O A Q) : PrincipalResidue O A (P - Q) := by
  intro ν
  obtain ⟨p,hp,ep⟩ := hP ν
  obtain ⟨q,hq,eq⟩ := hQ ν
  exact ⟨p-q,O.sub_mem hp hq,by rw [coeff_sub, ep, eq, mul_sub]⟩

end Ring

/-- The rational-coefficient polynomial is regular in the returned alphabet. -/
theorem principalLetters_regular {A : Lambda} (hA : Prime A) (P : Lambda) (ν : ℕ →₀ ℕ) :
    (principalLetters P).coeff ν ∈ localAtPrime A hA := by
  change (MvPolynomial.rename _ (MvPolynomial.map _ P)).coeff ν ∈ _
  rw [← MvPolynomial.map_rename, MvPolynomial.coeff_map]
  rw [IsScalarTower.algebraMap_apply ℚ Lambda (FractionRing Lambda), MvPolynomial.algebraMap_eq]
  exact alg_mem_localAtPrime hA _

/-- Pull a paired observation in the returned alphabet back to the rational
coefficients of the actual tail polynomial. -/
theorem principal_paired_error {A : Lambda} (hA : Prime A)
    {F F' : MvPolynomial ℕ (FractionRing Lambda)} (he : F = F')
    (u : FractionRing Lambda) (P P' : Lambda)
    (h : PrincipalResidue (localAtPrime A hA) (algebraMap Lambda _ A)
      (F - MvPolynomial.C u * principalLetters P))
    (h' : PrincipalResidue (localAtPrime A hA) (algebraMap Lambda _ A)
      (F' - MvPolynomial.C u * principalLetters P')) :
    ∀ ν : ℕ+ →₀ ℕ, ∃ z ∈ localAtPrime A hA,
      u * algebraMap Lambda (FractionRing Lambda) (MvPolynomial.C ((P-P').coeff ν)) =
      algebraMap Lambda (FractionRing Lambda) A * z := by
  have hdiff := h'.sub h
  rw [← he] at hdiff
  have hpoly : (F - MvPolynomial.C u * principalLetters P') -
      (F - MvPolynomial.C u * principalLetters P) = MvPolynomial.C u * principalLetters (P-P') := by
    rw [map_sub, mul_sub]
    ring
  rw [hpoly] at hdiff
  intro ν
  let j : ℕ+ → ℕ := fun p => p
  obtain ⟨z,hz,ee⟩ := hdiff (ν.mapDomain j)
  refine ⟨z,hz,?_⟩
  rw [MvPolynomial.coeff_C_mul] at ee
  change u * (MvPolynomial.rename j (MvPolynomial.map _ (P-P'))).coeff (ν.mapDomain j) = _ at ee
  rw [MvPolynomial.coeff_rename_mapDomain j PNat.coe_injective, MvPolynomial.coeff_map,
    IsScalarTower.algebraMap_apply ℚ Lambda (FractionRing Lambda), MvPolynomial.algebraMap_eq] at ee
  exact ee

end SkewRibbonRecognition
