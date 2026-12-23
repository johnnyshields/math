/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.FirstColumn.LiftJet
import SkewRibbonTensor.FirstColumn.LiftCombinatorics

/-!
# Three marked perturbations and the lift transition identity

Three iterated square-zero extensions separate the two coarse steps and the marked
fine step in `subsec:lift`, including when the two coarse steps have the same length.
The coefficient comparison and punctured Cayley connectivity then give constant transitions.
-/

open scoped Matrix

namespace SkewRibbonTensor.FirstColumn

open SkewRibbonTensor Finset MvPolynomial

/-! ### Cubic coefficient of the lifted prefix identity (`subsec:lift`) -/

section PerturbationEval

open LiftJet

lemma boolToInt_of_binary (x : ℤ) (hx : x = 0 ∨ x = 1) :
    boolToInt (x == 1) = x := by
  rcases hx with rfl | rfl <;> rfl

private lemma boolToInt_beq_one (x : ℤ) (hx : x = 0 ∨ x = 1) :
    ((boolToInt (x == 1) : ℤ) : ℚ) = (x : ℚ) :=
  congrArg (Int.cast : ℤ → ℚ) (boolToInt_of_binary x hx)

private lemma prefixDiff_of_eq_prefixes {m : ℕ} {R : Type*} [CommRing R]
    (y : Trunc m R) (P Q Pb Qb A B : Fin m → R)
    (hP : prefixU y Pb = prefixU y P) (hQ : prefixU y Qb = prefixU y Q) :
    prefixDiff y P Q Pb Qb A B =
      let M := opD y B * opX y - opX y * opD y A
      tMul (M *ᵥ prefixU y Q) (tInv (prefixU y Q) 1) -
        tMul (M *ᵥ prefixU y P) (tInv (prefixU y P) 1) := by
  simp only [prefixDiff, hP, hQ, opPhi, opPsi, Matrix.mul_add, Matrix.add_mul,
    Matrix.sub_mulVec, Matrix.add_mulVec, sub_tMul, add_tMul]
  abel

-- Label the two copies of the coarse step separately; the mixed coefficient counts both orders.
private lemma prefixDiff_mixed_repeated {m a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (h2ac : 2 * a + c < m) {P Q Pb Qb A B : Fin m → ℤ}
    (hP0 : P ⟨0, by omega⟩ = 1) (hQ0 : Q ⟨0, by omega⟩ = 1) (hPb0 : Pb ⟨0, by omega⟩ = 1)
    (hQb0 : Qb ⟨0, by omega⟩ = 1) (hA0 : A ⟨0, by omega⟩ = 1) (hB0 : B ⟨0, by omega⟩ = 0)
    (hAa : A ⟨a, by omega⟩ = 1) (hBa : B ⟨a, by omega⟩ = 0) (hA2a : A ⟨2 * a, by omega⟩ = 1)
    (hB2a : B ⟨2 * a, by omega⟩ = 0) (hPba : Pb ⟨a, by omega⟩ = P ⟨a, by omega⟩)
    (hQba : Qb ⟨a, by omega⟩ = Q ⟨a, by omega⟩) (hPb2a : Pb ⟨2 * a, by omega⟩ = P ⟨2 * a, by omega⟩)
    (hQb2a : Qb ⟨2 * a, by omega⟩ = Q ⟨2 * a, by omega⟩) (hQc : Q ⟨c, by omega⟩ = P ⟨c, by omega⟩)
    (hPbc : Pb ⟨c, by omega⟩ = P ⟨c, by omega⟩) (hQbc : Qb ⟨c, by omega⟩ = P ⟨c, by omega⟩)
    (hQac : Q ⟨a + c, by omega⟩ = P ⟨a + c, by omega⟩)
    (hPbac : Pb ⟨a + c, by omega⟩ = P ⟨a + c, by omega⟩)
    (hQbac : Qb ⟨a + c, by omega⟩ = P ⟨a + c, by omega⟩)
    (hQ2ac : Q ⟨2 * a + c, by omega⟩ = P ⟨2 * a + c, by omega⟩)
    (hPb2ac : Pb ⟨2 * a + c, by omega⟩ = P ⟨2 * a + c, by omega⟩)
    (hQb2ac : Qb ⟨2 * a + c, by omega⟩ = P ⟨2 * a + c, by omega⟩)
    (hP_bin : IsBinaryMask P) (hA_bin : IsBinaryMask A) (hB_bin : IsBinaryMask B)
    (hρ01 : (1 + P ⟨c, by omega⟩) * (1 + B ⟨c, by omega⟩ - A ⟨c, by omega⟩) =
      (1 + P ⟨a + c, by omega⟩) * (1 + B ⟨a + c, by omega⟩ - A ⟨a + c, by omega⟩))
    (hρ12 : (1 + P ⟨a + c, by omega⟩) * (1 + B ⟨a + c, by omega⟩ - A ⟨a + c, by omega⟩) =
      (1 + P ⟨2 * a + c, by omega⟩) * (1 + B ⟨2 * a + c, by omega⟩ - A ⟨2 * a + c, by omega⟩)) :
    (prefixDiff (input m a a c) (fun r => (P r : LiftJet)) (fun r => (Q r : LiftJet))
      (fun r => (Pb r : LiftJet)) (fun r => (Qb r : LiftJet))
      (fun r => (A r : LiftJet)) (fun r => (B r : LiftJet)) ⟨2 * a + c, h2ac⟩).mixed =
      2 * ((Q ⟨a, by omega⟩ - P ⟨a, by omega⟩ : ℤ) : ℚ) *
        ((transLambda (A ⟨a + c, by omega⟩ == 1, B ⟨a + c, by omega⟩ == 1,
            P ⟨a + c, by omega⟩ == 1)
          (A ⟨2 * a + c, by omega⟩ == 1, B ⟨2 * a + c, by omega⟩ == 1,
            P ⟨2 * a + c, by omega⟩ == 1) -
          transLambda (A ⟨c, by omega⟩ == 1, B ⟨c, by omega⟩ == 1, P ⟨c, by omega⟩ == 1)
            (A ⟨a + c, by omega⟩ == 1, B ⟨a + c, by omega⟩ == 1,
              P ⟨a + c, by omega⟩ == 1) : ℤ) : ℚ) := by
  let c0 : ℚ := P ⟨c, by omega⟩; let c1 : ℚ := P ⟨a + c, by omega⟩
  let c2 : ℚ := P ⟨2 * a + c, by omega⟩; let a0 : ℚ := A ⟨c, by omega⟩
  let a1 : ℚ := A ⟨a + c, by omega⟩; let a2 : ℚ := A ⟨2 * a + c, by omega⟩
  let b0 : ℚ := B ⟨c, by omega⟩; let b1 : ℚ := B ⟨a + c, by omega⟩
  let b2 : ℚ := B ⟨2 * a + c, by omega⟩
  have h2a_eq : a + a = 2 * a := by ring
  have h2ac_eq : a + a + c = 2 * a + c := by ring
  have h8 : a + a + c < m := by omega
  have hUP := prefixU_input_basis8 ha ha hc h8 P hP0
  have hUQ := prefixU_input_basis8 ha ha hc h8 Q hQ0
  have hPb_eq : prefixU (input m a a c) (fun i => (Pb i : LiftJet)) =
      prefixU (input m a a c) (fun i => (P i : LiftJet)) := by
    rw [prefixU_input_basis8 ha ha hc h8 Pb hPb0, hUP]
    simp only [h2a_eq, hPba, hPb2a, hPbc, hPbac, hPb2ac]
  have hQb_eq : prefixU (input m a a c) (fun i => (Qb i : LiftJet)) =
      prefixU (input m a a c) (fun i => (Q i : LiftJet)) := by
    rw [prefixU_input_basis8 ha ha hc h8 Qb hQb0, hUQ]
    simp only [h2a_eq, hQba, hQb2a, hQbc, hQbac, hQb2ac, hQc, hQac, hQ2ac]
  rw [prefixDiff_of_eq_prefixes _ _ _ _ _ _ _ hPb_eq hQb_eq]
  simp only [Pi.sub_apply, mixed_sub, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hUP, hUQ,
    opX_input_basis8 ha ha hc, opD_input_basis8 ha ha hc h8, hQc, hQac, hQ2ac,
    hA0, hAa, hA2a, hB0, hBa, hB2a, h2a_eq, Int.cast_zero, Int.cast_one,
    zero_mul, add_zero, one_mul, mul_one]
  simp only [tInv_basis8 ha ha hc (by omega : 0 < m), basis8_sub, tMul_basis8,
    basis8_apply, mixed_pack, h2ac_eq, mul_one, zero_sub]
  simp only [transLambda]
  push_cast
  simp only [boolToInt_beq_one _ (hA_bin _), boolToInt_beq_one _ (hB_bin _),
    boolToInt_beq_one _ (hP_bin _)]
  let ρ : ℚ := (1 + c0) * (1 + b0 - a0)
  have hq1 : (1 + c1) * (1 + b1 - a1) = ρ := by
    dsimp only [ρ, c0, c1, a0, a1, b0, b1]
    exact_mod_cast hρ01.symm
  have hq2 : (1 + c2) * (1 + b2 - a2) = ρ := by
    dsimp only [ρ, c0, c2, a0, a2, b0, b2]
    exact_mod_cast (hρ01.trans hρ12).symm
  let pa : ℚ := P ⟨a, by omega⟩
  let qa : ℚ := Q ⟨a, by omega⟩
  let d : ℚ := 2 * ((Q ⟨2 * a, by omega⟩ : ℚ) * qa - (P ⟨2 * a, by omega⟩ : ℚ) * pa)
  -- The residual comes from the two coefficients of the pure coarse prefix and
  -- the differences of the diagonal entries of the lifted operator.
  linear_combination d * hq2 - (2 * (qa ^ 2 - pa ^ 2)) * hq1

private lemma prefixDiff_mixed_distinct {m a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c < m) {P Q Pb Qb A B : Fin m → ℤ}
    (hP0 : P ⟨0, by omega⟩ = 1) (hQ0 : Q ⟨0, by omega⟩ = 1)
    (hPb0 : Pb ⟨0, by omega⟩ = 1) (hQb0 : Qb ⟨0, by omega⟩ = 1)
    (hA0 : A ⟨0, by omega⟩ = 1) (hB0 : B ⟨0, by omega⟩ = 0)
    (hAa : A ⟨a, by omega⟩ = 1) (hBa : B ⟨a, by omega⟩ = 0)
    (hAb : A ⟨b, by omega⟩ = 1) (hBb : B ⟨b, by omega⟩ = 0)
    (hAab : A ⟨a + b, by omega⟩ = 1) (hBab : B ⟨a + b, by omega⟩ = 0)
    (hQa_eq : Q ⟨a, by omega⟩ = P ⟨a, by omega⟩)
    (hPba : Pb ⟨a, by omega⟩ = P ⟨a, by omega⟩) (hQba : Qb ⟨a, by omega⟩ = P ⟨a, by omega⟩)
    (hPbb : Pb ⟨b, by omega⟩ = P ⟨b, by omega⟩) (hQbb : Qb ⟨b, by omega⟩ = Q ⟨b, by omega⟩)
    (hPbab : Pb ⟨a + b, by omega⟩ = P ⟨a + b, by omega⟩)
    (hQbab : Qb ⟨a + b, by omega⟩ = Q ⟨a + b, by omega⟩)
    (hQc : Q ⟨c, by omega⟩ = P ⟨c, by omega⟩) (hPbc : Pb ⟨c, by omega⟩ = P ⟨c, by omega⟩)
    (hQbc : Qb ⟨c, by omega⟩ = P ⟨c, by omega⟩)
    (hQac : Q ⟨a + c, by omega⟩ = P ⟨a + c, by omega⟩)
    (hPbac : Pb ⟨a + c, by omega⟩ = P ⟨a + c, by omega⟩)
    (hQbac : Qb ⟨a + c, by omega⟩ = P ⟨a + c, by omega⟩)
    (hQbc' : Q ⟨b + c, by omega⟩ = P ⟨b + c, by omega⟩)
    (hPbbc : Pb ⟨b + c, by omega⟩ = P ⟨b + c, by omega⟩)
    (hQbbc : Qb ⟨b + c, by omega⟩ = P ⟨b + c, by omega⟩)
    (hQabc : Q ⟨a + b + c, by omega⟩ = P ⟨a + b + c, by omega⟩)
    (hPbabc : Pb ⟨a + b + c, by omega⟩ = P ⟨a + b + c, by omega⟩)
    (hQbabc : Qb ⟨a + b + c, by omega⟩ = P ⟨a + b + c, by omega⟩)
    (hP_bin : IsBinaryMask P) (hA_bin : IsBinaryMask A) (hB_bin : IsBinaryMask B)
    (hρ01 : (1 + P ⟨c, by omega⟩) * (1 + B ⟨c, by omega⟩ - A ⟨c, by omega⟩) =
      (1 + P ⟨a + c, by omega⟩) * (1 + B ⟨a + c, by omega⟩ - A ⟨a + c, by omega⟩))
    (hρ12 : (1 + P ⟨a + c, by omega⟩) * (1 + B ⟨a + c, by omega⟩ - A ⟨a + c, by omega⟩) =
      (1 + P ⟨b + c, by omega⟩) * (1 + B ⟨b + c, by omega⟩ - A ⟨b + c, by omega⟩))
    (hρ23 : (1 + P ⟨b + c, by omega⟩) * (1 + B ⟨b + c, by omega⟩ - A ⟨b + c, by omega⟩) =
      (1 + P ⟨a + b + c, by omega⟩) * (1 + B ⟨a + b + c, by omega⟩ - A ⟨a + b + c, by omega⟩)) :
    (prefixDiff (input m a b c) (fun r => (P r : LiftJet)) (fun r => (Q r : LiftJet))
      (fun r => (Pb r : LiftJet)) (fun r => (Qb r : LiftJet))
      (fun r => (A r : LiftJet)) (fun r => (B r : LiftJet)) ⟨a + b + c, habc⟩).mixed =
      ((Q ⟨b, by omega⟩ - P ⟨b, by omega⟩ : ℤ) : ℚ) *
        ((transLambda (A ⟨b + c, by omega⟩ == 1, B ⟨b + c, by omega⟩ == 1,
            P ⟨b + c, by omega⟩ == 1)
          (A ⟨a + b + c, by omega⟩ == 1, B ⟨a + b + c, by omega⟩ == 1,
            P ⟨a + b + c, by omega⟩ == 1) -
          transLambda (A ⟨c, by omega⟩ == 1, B ⟨c, by omega⟩ == 1, P ⟨c, by omega⟩ == 1)
            (A ⟨a + c, by omega⟩ == 1, B ⟨a + c, by omega⟩ == 1,
              P ⟨a + c, by omega⟩ == 1) : ℤ) : ℚ) := by
  let c0 : ℚ := P ⟨c, by omega⟩; let c1 : ℚ := P ⟨a + c, by omega⟩
  let c2 : ℚ := P ⟨b + c, by omega⟩; let c3 : ℚ := P ⟨a + b + c, by omega⟩
  let a0 : ℚ := A ⟨c, by omega⟩; let a1 : ℚ := A ⟨a + c, by omega⟩
  let a2 : ℚ := A ⟨b + c, by omega⟩; let a3 : ℚ := A ⟨a + b + c, by omega⟩
  let b0 : ℚ := B ⟨c, by omega⟩; let b1 : ℚ := B ⟨a + c, by omega⟩
  let b2 : ℚ := B ⟨b + c, by omega⟩; let b3 : ℚ := B ⟨a + b + c, by omega⟩
  have hUP := prefixU_input_basis8 ha hb hc habc P hP0
  have hUQ := prefixU_input_basis8 ha hb hc habc Q hQ0
  have hPb_eq : prefixU (input m a b c) (fun i => (Pb i : LiftJet)) =
      prefixU (input m a b c) (fun i => (P i : LiftJet)) := by
    rw [prefixU_input_basis8 ha hb hc habc Pb hPb0, hUP]
    simp only [hPba, hPbb, hPbab, hPbc, hPbac, hPbbc, hPbabc]
  have hQb_eq : prefixU (input m a b c) (fun i => (Qb i : LiftJet)) =
      prefixU (input m a b c) (fun i => (Q i : LiftJet)) := by
    rw [prefixU_input_basis8 ha hb hc habc Qb hQb0, hUQ]
    simp only [hQba, hQa_eq, hQbb, hQbab, hQbc, hQbac, hQbbc, hQbabc, hQc, hQac, hQbc', hQabc]
  rw [prefixDiff_of_eq_prefixes _ _ _ _ _ _ _ hPb_eq hQb_eq]
  simp only [Pi.sub_apply, mixed_sub, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hUP, hUQ,
    opX_input_basis8 ha hb hc, opD_input_basis8 ha hb hc habc, hQa_eq, hQc, hQac, hQbc', hQabc,
    hA0, hAa, hAb, hAab, hB0, hBa, hBb, hBab, Int.cast_zero, Int.cast_one,
    zero_mul, add_zero, one_mul, mul_one]
  simp only [tInv_basis8 ha hb hc (by omega : 0 < m), basis8_sub, tMul_basis8,
    basis8_apply, mixed_pack, mul_one, zero_sub]
  simp only [transLambda]
  push_cast
  simp only [boolToInt_beq_one _ (hA_bin _), boolToInt_beq_one _ (hB_bin _),
    boolToInt_beq_one _ (hP_bin _)]
  let ρ : ℚ := (1 + c0) * (1 + b0 - a0)
  have hq1 : (1 + c1) * (1 + b1 - a1) = ρ := by
    dsimp only [ρ, c0, c1, a0, a1, b0, b1]
    exact_mod_cast hρ01.symm
  have hq2 : (1 + c2) * (1 + b2 - a2) = ρ := by
    dsimp only [ρ, c0, c2, a0, a2, b0, b2]
    exact_mod_cast (hρ01.trans hρ12).symm
  have hq3 : (1 + c3) * (1 + b3 - a3) = ρ := by
    dsimp only [ρ, c0, c3, a0, a3, b0, b3]
    exact_mod_cast ((hρ01.trans hρ12).trans hρ23).symm
  let pa : ℚ := P ⟨a, by omega⟩
  let pb : ℚ := P ⟨b, by omega⟩
  let qb : ℚ := Q ⟨b, by omega⟩
  let d : ℚ := (Q ⟨a + b, by omega⟩ : ℚ) * (pa + qb) - (P ⟨a + b, by omega⟩ : ℚ) * (pa + pb)
  -- The pure quadratic coefficient multiplies the diagonal difference from
  -- start to finish; the product of the linear coefficients multiplies the
  -- sum of the two diagonal differences from the intermediate starts.
  linear_combination d * hq3 - (pa * (qb - pb)) * hq1 - (pa * (qb - pb)) * hq2

end PerturbationEval

/-! ### Constant transitions on nonzero residue classes (`subsec:lift`) -/

lemma class_index_lt {m g n i j : ℕ} (hgn : g * n = m) (hj : j < g) (hi : i < n) :
    j + g * i < m := by
  calc j + g * i < g + g * i := Nat.add_lt_add_right hj _
    _ = g * (i + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ g * n := Nat.mul_le_mul_left g (Nat.succ_le_of_lt hi)
    _ = m := hgn

lemma class_index_lt_of_lt {m g n i j : ℕ} (hgn : g * n = m) (hi : j + g * i < m) :
    i < n := by
  by_contra hn
  have he := Nat.mul_le_mul_left g (Nat.le_of_not_gt hn)
  rw [hgn] at he
  omega

section LiftTransitions

open LiftJet

private lemma tau_g_eq_zero {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) : tau P Pb (switchGcd m P Q) = 0 := by
  set g := switchGcd m P Q; by_contra hne
  have hg0 : 0 < g := g_pos H
  have hgm : g < m := by have := g_le_minSwitch H; have := two_mul_minSwitch_lt_m H; omega
  have hmem : g ∈ discSet P Pb := mem_discSet_iff.mpr ⟨hg0, hgm, hne⟩
  rcases H.mode with ⟨_, _, _, hbstar, _⟩ | ⟨_, _, _, hPbe, _, _, _, _, _, _⟩
  · have hb := hbstar ⟨g, hmem⟩ (minSwitch H) (minSwitch_mem H) (fun _ hj => minSwitch_le H hj)
    have hdiv : Nat.gcd m ((discSet P Pb).gcd id) ∣ g :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd hmem)
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd hg0 hdiv)) hb.2.1
  · rw [tau_of_lt hgm, hPbe, sub_self] at hne; exact hne rfl

private lemma tau_g_mul_succ_eq_zero {m k : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B)
    (hnot1 : sigma P Q (switchGcd m P Q) = 0)
    (hk_mem : switchGcd m P Q * k ∈ switchSet P Q)
    (hgk1_lt : switchGcd m P Q * (k + 1) < m) :
    tau P Pb (switchGcd m P Q * (k + 1)) = 0 := by
  set g := switchGcd m P Q
  rcases H.mode with ⟨_, _, hsigned, _, _⟩ | ⟨_, _, _, hPbe, _, _, _, _, _, _⟩
  · have : NeZero m := ⟨H.hm.ne'⟩
    have hgk_pos : 0 < g * k := (mem_switchSet_iff.mp hk_mem).1
    have hgk_lt : g * k < m := (mem_switchSet_iff.mp hk_mem).2.1
    have hg_pos : 0 < g := g_pos H
    have hg_lt : g < m := by
      have hle := Nat.mul_le_mul_left g (show 1 ≤ k + 1 by omega)
      rw [mul_one] at hle
      exact hle.trans_lt hgk1_lt
    by_contra htau
    have hneg_val : (-((g * k : ℕ) : ZMod m)).val = m - g * k := zmod_neg_val_of_lt hgk_pos hgk_lt
    have hsum : -((g * k : ℕ) : ZMod m) + ((g * (k + 1) : ℕ) : ZMod m) = (g : ZMod m) := by
      push_cast; ring
    have hg_val : (g : ZMod m).val = g := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hg_lt]
    have hgk1_val : ((g * (k + 1) : ℕ) : ZMod m).val = g * (k + 1) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hgk1_lt]
    have hprod : sigma P Q (-((g * k : ℕ) : ZMod m)).val *
        tau P Pb (((g * (k + 1) : ℕ) : ZMod m)).val ≠ 0 := by
      rw [hneg_val, hgk1_val, sigma_rev H hgk_pos hgk_lt]
      exact mul_ne_zero (neg_ne_zero.mpr (mem_switchSet_iff.mp hk_mem).2.2) htau
    have h1 := hsigned (-((g * k : ℕ) : ZMod m)) ((g * (k + 1) : ℕ) : ZMod m) hprod
    change _ = sigma P Q _ * tau P Pb _ + sigma P Q _ * tau P Pb _ at h1
    rw [hsum, hg_val, tau_g_eq_zero H, hnot1, mul_zero, zero_mul, add_zero] at h1
    exact hprod h1
  · rw [tau_of_lt hgk1_lt, hPbe, sub_self]

/-- On a nonzero residue class `j + g * i` (`0 < j < g`) with `A = 1, B = 0` on the `g`-grid
and constant nonzero `ρ` on the class, all transitions `λ(q_i, q_{i+1})` are equal
(`subsec:lift`). -/
theorem lift_const_transitions {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B)
    (hgrid : ∀ i : Fin m, switchGcd m P Q ∣ i.val → A i = 1 ∧ B i = 0)
    {j : ℕ} (hj0 : 0 < j) (hjg : j < switchGcd m P Q)
    (hρ_const : ∀ i₁ i₂ : ℕ, ∀ (hi₁ : j + switchGcd m P Q * i₁ < m)
      (hi₂ : j + switchGcd m P Q * i₂ < m),
      (1 + P ⟨j + switchGcd m P Q * i₁, hi₁⟩) *
        (1 + B ⟨j + switchGcd m P Q * i₁, hi₁⟩ - A ⟨j + switchGcd m P Q * i₁, hi₁⟩) =
      (1 + P ⟨j + switchGcd m P Q * i₂, hi₂⟩) *
        (1 + B ⟨j + switchGcd m P Q * i₂, hi₂⟩ - A ⟨j + switchGcd m P Q * i₂, hi₂⟩))
    (hρ_ne : ∀ i : ℕ, ∀ (hi : j + switchGcd m P Q * i < m),
      (1 + P ⟨j + switchGcd m P Q * i, hi⟩) *
        (1 + B ⟨j + switchGcd m P Q * i, hi⟩ - A ⟨j + switchGcd m P Q * i, hi⟩) ≠ 0) :
    let g := switchGcd m P Q
    let n := m / g
    let q : Fin n → Bool × Bool × Bool := fun i =>
      let idx : Fin m := ⟨j + g * i.val, by
        have hgm : g ∣ m := g_dvd_m P Q
        have hn : g * n = m := Nat.mul_div_cancel' hgm
        exact class_index_lt hn hjg i.isLt⟩
      (A idx == 1, B idx == 1, P idx == 1)
    ∀ i₁ i₂ : ℕ, ∀ (hi₁ : i₁ + 1 < n) (hi₂ : i₂ + 1 < n),
      transLambda (q ⟨i₁, by omega⟩) (q ⟨i₁ + 1, hi₁⟩) =
        transLambda (q ⟨i₂, by omega⟩) (q ⟨i₂ + 1, hi₂⟩) := by
  intro g n q
  have hg_pos : 0 < g := g_pos H
  have hgm : g ∣ m := g_dvd_m P Q
  have hgn : g * n = m := Nat.mul_div_cancel' hgm
  have hn3 : 3 ≤ n := by
    have h1 := g_le_minSwitch H
    have h2 := two_mul_minSwitch_lt_m H
    have hlt : g * 2 < g * n := by rw [hgn, Nat.mul_comm g 2]; omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hnd_class (r : ℕ) : ¬ g ∣ j + g * r := fun h =>
    (Nat.not_le_of_gt hjg) (Nat.le_of_dvd hj0 ((Nat.dvd_add_left (dvd_mul_right g r)).mp h))
  have h_class_eq : ∀ r : ℕ, ∀ hr : j + g * r < m,
      Q ⟨j + g * r, hr⟩ = P ⟨j + g * r, hr⟩ ∧
      Pb ⟨j + g * r, hr⟩ = P ⟨j + g * r, hr⟩ ∧
      Qb ⟨j + g * r, hr⟩ = P ⟨j + g * r, hr⟩ := by
    intro r hr
    have hnd := hnd_class r
    have hσ0 : Q ⟨j + g * r, hr⟩ = P ⟨j + g * r, hr⟩ := by
      by_contra hne
      have hmem : j + g * r ∈ switchSet P Q := mem_switchSet_iff.mpr
        ⟨by omega, hr, by rw [sigma_of_lt hr]; omega⟩
      exact hnd (g_dvd_mem_switchSet hmem)
    have hτ0 := tau_eq_zero_of_not_g_dvd H (by omega) hr hnd
    rw [tau_of_lt hr] at hτ0
    have hPb : Pb ⟨j + g * r, hr⟩ = P ⟨j + g * r, hr⟩ := by omega
    have hp := H.hpair ⟨j + g * r, hr⟩
    exact ⟨hσ0, hPb, by omega⟩
  have hns_grid : ∀ r : ℕ, ∀ hr : r ∈ switchSet P Q,
      ∀ h : ℕ, 0 < h → h ∣ m → (∀ i : Fin m, h ∣ i.val → P i = Q i) → ¬ h ∣ r := by
    intro r hr h _ hhm hPQ hhr
    have hr_lt := (mem_switchSet_iff.mp hr).2.1
    have hσ := (mem_switchSet_iff.mp hr).2.2
    rw [sigma_of_lt hr_lt] at hσ
    exact hσ (by rw [hPQ ⟨r, hr_lt⟩ hhr, sub_self])
  have hnc_class : ∀ r : ℕ, ∀ hr : j + g * r < m,
      ∀ h : ℕ, 0 < h → h ∣ m → Pb = P → Qb = Q →
      (∀ i : Fin m, h ∣ i.val → P i = Q i) →
      (∀ i : Fin m, A ⟨(i.val + h) % m, Nat.mod_lt _ H.hm⟩ = A i) →
      (∀ i : Fin m, B ⟨(i.val + h) % m, Nat.mod_lt _ H.hm⟩ = B i) →
      ¬ h ∣ (j + g * r) := by
    intro r hr h hh0 hhd _ _ _ hA_per hB_per hhdvd
    have h_mult : ∀ (C : Fin m → ℤ),
        (∀ i : Fin m, C ⟨(i.val + h) % m, Nat.mod_lt _ H.hm⟩ = C i) →
        ∀ t : ℕ, ∀ ht : t * h < m, C ⟨t * h, ht⟩ = C ⟨0, H.hm⟩ := by
      intro C hC t
      induction t with
      | zero => intro ht; simp
      | succ t ih =>
        intro ht
        have ht' : t * h < m := by nlinarith
        have h1 := hC ⟨t * h, ht'⟩
        have heq : (⟨(t * h + h) % m, Nat.mod_lt _ H.hm⟩ : Fin m) = ⟨(t + 1) * h, ht⟩ :=
          Fin.ext (by
            change (t * h + h) % m = (t + 1) * h
            rw [show t * h + h = (t + 1) * h by ring, Nat.mod_eq_of_lt ht])
        rw [heq] at h1
        rw [h1, ih ht']
    obtain ⟨t, ht⟩ := hhdvd
    have ht' : t * h = j + g * r := by rw [Nat.mul_comm, ← ht]
    have hAt : A ⟨j + g * r, hr⟩ = A ⟨0, H.hm⟩ := by
      have := h_mult A hA_per t (by omega)
      rwa [show (⟨t * h, _⟩ : Fin m) = ⟨j + g * r, hr⟩ from Fin.ext ht'] at this
    have hBt : B ⟨j + g * r, hr⟩ = B ⟨0, H.hm⟩ := by
      have := h_mult B hB_per t (by omega)
      rwa [show (⟨t * h, _⟩ : Fin m) = ⟨j + g * r, hr⟩ from Fin.ext ht'] at this
    have h0g := hgrid ⟨0, H.hm⟩ (dvd_zero g)
    have hρ0 := hρ_ne r hr
    rw [hAt, hBt, h0g.1, h0g.2] at hρ0
    simp at hρ0
  by_cases h1 : g ∈ switchSet P Q
  · -- When 1 ∈ S', compare consecutive transitions using a repeated coarse step.
    have hs_eq : minSwitch H = g := le_antisymm (minSwitch_le H h1) (g_le_minSwitch H)
    have h2g_lt : 2 * g < m := by rw [← hs_eq]; exact two_mul_minSwitch_lt_m H
    have hτg : tau P Pb g = 0 := tau_g_eq_zero H
    have hτ2g : tau P Pb (2 * g) = 0 := by
      by_contra hne
      have hdb := disc_bounds H (by omega) h2g_lt hne
      rw [hs_eq] at hdb
      omega
    have hconsec : ∀ i : ℕ, ∀ hi : i + 2 < n,
        transLambda (q ⟨i, by omega⟩) (q ⟨i + 1, by omega⟩) =
          transLambda (q ⟨i + 1, by omega⟩) (q ⟨i + 2, hi⟩) := by
      intro i hi
      have hr0 := class_index_lt hgn hjg (by omega : i < n)
      have hr1 := class_index_lt hgn hjg (by omega : i + 1 < n)
      have hr2 := class_index_lt hgn hjg hi
      have h2ac : 2 * g + (j + g * i) < m := by
        rw [show 2 * g + (j + g * i) = j + g * (i + 2) by ring]
        exact class_index_lt hgn hjg hi
      have hc0 := h_class_eq i hr0
      have hc1 := h_class_eq (i + 1) hr1
      have hc2 := h_class_eq (i + 2) hr2
      have hmap := prefixDiff_input_mixed_zero H hg_pos hg_pos (by omega : 0 < j + g * i)
        (hns_grid g h1) (hns_grid g h1)
        (fun h hh0 hhd hp hq hPQ hA hB =>
          hnc_class i hr0 h hh0 hhd hp hq hPQ (hA H.hm) (hB H.hm))
        ⟨2 * g + (j + g * i), h2ac⟩
      have hg_lt : g < m := (mem_switchSet_iff.mp h1).2.1
      have hPbg : Pb ⟨g, hg_lt⟩ = P ⟨g, hg_lt⟩ := by
        rw [tau_of_lt hg_lt] at hτg; omega
      have hQbg : Qb ⟨g, hg_lt⟩ = Q ⟨g, hg_lt⟩ := by
        have := H.hpair ⟨g, hg_lt⟩; omega
      have hPb2g : Pb ⟨2 * g, h2g_lt⟩ = P ⟨2 * g, h2g_lt⟩ := by
        rw [tau_of_lt h2g_lt] at hτ2g; omega
      have hQb2g : Qb ⟨2 * g, h2g_lt⟩ = Q ⟨2 * g, h2g_lt⟩ := by
        have := H.hpair ⟨2 * g, h2g_lt⟩; omega
      have heq_ac : (⟨g + (j + g * i), by omega⟩ : Fin m) = ⟨j + g * (i + 1), hr1⟩ :=
        Fin.ext (by change g + (j + g * i) = j + g * (i + 1); ring)
      have heq_2ac : (⟨2 * g + (j + g * i), h2ac⟩ : Fin m) = ⟨j + g * (i + 2), hr2⟩ :=
        Fin.ext (by change 2 * g + (j + g * i) = j + g * (i + 2); ring)
      have hbox := prefixDiff_mixed_repeated hg_pos (by omega) h2ac
        H.hP0 H.hQ0 H.hPb0 H.hQb0 (hgrid ⟨0, H.hm⟩ (dvd_zero g)).1
        (hgrid ⟨0, H.hm⟩ (dvd_zero g)).2
        (hgrid ⟨g, hg_lt⟩ (dvd_refl g)).1 (hgrid ⟨g, hg_lt⟩ (dvd_refl g)).2
        (hgrid ⟨2 * g, h2g_lt⟩ ⟨2, Nat.mul_comm 2 g⟩).1
        (hgrid ⟨2 * g, h2g_lt⟩ ⟨2, Nat.mul_comm 2 g⟩).2
        hPbg hQbg hPb2g hQb2g
        hc0.1 hc0.2.1 hc0.2.2
        (by rw [heq_ac]; exact hc1.1) (by rw [heq_ac]; exact hc1.2.1)
        (by rw [heq_ac]; exact hc1.2.2)
        (by rw [heq_2ac]; exact hc2.1) (by rw [heq_2ac]; exact hc2.2.1)
        (by rw [heq_2ac]; exact hc2.2.2)
        H.hP H.hA H.hB
        (by rw [heq_ac]; exact hρ_const i (i + 1) hr0 hr1)
        (by rw [heq_ac, heq_2ac]; exact hρ_const (i + 1) (i + 2) hr1 hr2)
      rw [hmap] at hbox
      have hσ_ne : ((Q ⟨g, by omega⟩ - P ⟨g, by omega⟩ : ℤ) : ℚ) ≠ 0 := by
        have hσ := (mem_switchSet_iff.mp h1).2.2
        rw [sigma_of_lt hg_lt] at hσ
        exact_mod_cast hσ
      have h2σ_ne : (2 : ℚ) * ((Q ⟨g, by omega⟩ - P ⟨g, by omega⟩ : ℤ) : ℚ) ≠ 0 :=
        mul_ne_zero (by norm_num) hσ_ne
      have h0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp hbox.symm).resolve_left h2σ_ne)
      simpa [q, heq_ac, heq_2ac] using (sub_eq_zero.mp h0).symm
    have hchain : ∀ i : ℕ, ∀ hi : i + 1 < n,
        transLambda (q ⟨i, by omega⟩) (q ⟨i + 1, hi⟩) =
          transLambda (q ⟨0, by omega⟩) (q ⟨1, by omega⟩) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        rw [← hconsec i hi, ih (by omega)]
    intro i₁ i₂ hi₁ hi₂
    rw [hchain i₁ hi₁, hchain i₂ hi₂]
  · -- Otherwise compare transitions at distances in the scaled switch set.
    have hg_lt : g < m := by
      have := g_le_minSwitch H
      have := two_mul_minSwitch_lt_m H
      omega
    have hσg0 : sigma P Q g = 0 := by
      by_contra hne
      exact h1 (mem_switchSet_iff.mpr ⟨hg_pos, hg_lt, hne⟩)
    let S' : Finset ℕ := (Finset.Ioo 0 n).filter fun k => g * k ∈ switchSet P Q
    have hS'_sub : S' ⊆ Finset.Ioo 0 n := Finset.filter_subset _ _
    have hS'_ne : S'.Nonempty := by
      obtain ⟨r, hr⟩ := H.hS_ne
      obtain ⟨k, hk⟩ := g_dvd_mem_switchSet hr
      have hr0 := (mem_switchSet_iff.mp hr).1
      have hr_lt := (mem_switchSet_iff.mp hr).2.1
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨?_, ?_⟩, ?_⟩⟩
      · by_contra hk0
        have hzero : k = 0 := by omega
        rw [hzero, mul_zero] at hk
        omega
      · exact class_index_lt_of_lt (j := 0) hgn (by rw [Nat.zero_add]; exact hk ▸ hr_lt)
      · rwa [← hk]
    have hS'_sym : ∀ k, k ∈ S' ↔ n - k ∈ S' := by
      intro k; simp only [S', Finset.mem_filter, Finset.mem_Ioo]; constructor
      · rintro ⟨⟨hk0, hkn⟩, hmem⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [show g * (n - k) = m - g * k by rw [Nat.mul_sub_left_distrib, hgn]]
        exact m_sub_mem_switchSet H hmem
      · rintro ⟨⟨hk0, hkn⟩, hmem⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [show g * k = m - g * (n - k) by
          rw [Nat.mul_sub_left_distrib, hgn, Nat.sub_sub_self
            (by rw [← hgn]; exact Nat.mul_le_mul_left g (by omega))]]
        exact m_sub_mem_switchSet H hmem
    have hS'_gcd : Nat.gcd n (S'.gcd id) = 1 := by
      set d := Nat.gcd n (S'.gcd id)
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
      have hdg_dvd_m : g * d ∣ m := by
        rw [← hgn]
        exact Nat.mul_dvd_mul_left g (Nat.gcd_dvd_left _ _)
      have hdg_dvd_S : ∀ r ∈ switchSet P Q, g * d ∣ r := by
        intro r hr
        obtain ⟨k, hk⟩ := g_dvd_mem_switchSet hr
        have hr0 := (mem_switchSet_iff.mp hr).1
        have hr_lt := (mem_switchSet_iff.mp hr).2.1
        have hk_mem : k ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr
          ⟨by
            by_contra hk0
            have hzero : k = 0 := by omega
            rw [hzero, mul_zero] at hk
            omega,
            class_index_lt_of_lt (j := 0) hgn (by rw [Nat.zero_add]; exact hk ▸ hr_lt)⟩,
          hk ▸ hr⟩
        have hd_k : d ∣ k := dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd hk_mem)
        rw [hk]
        exact Nat.mul_dvd_mul_left g hd_k
      have hdg_dvd_g : g * d ∣ g := by
        have h1' : g * d ∣ (switchSet P Q).gcd id := Finset.dvd_gcd hdg_dvd_S
        exact Nat.dvd_gcd hdg_dvd_m h1'
      have hd1 : d ≤ 1 := Nat.le_of_mul_le_mul_left
        (by simpa only [mul_one] using Nat.le_of_dvd hg_pos hdg_dvd_g) hg_pos
      omega
    let f : Fin (n - 1) → ℤ := fun i => transLambda (q ⟨i.val, by omega⟩) (q ⟨i.val + 1, by omega⟩)
    have hf_edge : ∀ i : ℕ, ∀ k ∈ S', ∀ hik : i + k + 1 < n,
        f ⟨i, by omega⟩ = f ⟨i + k, by omega⟩ := by
      intro i k hk hik
      have hk_mem := (Finset.mem_filter.mp hk).2
      have hk_gt1 : 1 < k := by
        have hk0 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hk).1).1
        by_contra hle
        have : k = 1 := by omega
        subst this
        rw [mul_one] at hk_mem
        exact h1 hk_mem
      have hr0 := class_index_lt hgn hjg (by omega : i < n)
      have hr1 := class_index_lt hgn hjg (by omega : i + 1 < n)
      have hr2 := class_index_lt hgn hjg (by omega : i + k < n)
      have hr3 := class_index_lt hgn hjg hik
      have hgk_pos := Nat.mul_pos hg_pos (show 0 < k by omega)
      have habc : g + g * k + (j + g * i) < m := by
        rw [show g + g * k + (j + g * i) = j + g * (i + k + 1) by ring]
        exact class_index_lt hgn hjg hik
      have hgk1_lt : g * (k + 1) < m := by
        rw [← hgn]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hg_pos
      have hτg := tau_g_eq_zero H
      have hτgk1 := tau_g_mul_succ_eq_zero H hσg0 hk_mem hgk1_lt
      have hQg_eq : Q ⟨g, hg_lt⟩ = P ⟨g, hg_lt⟩ := by rw [sigma_of_lt hg_lt] at hσg0; omega
      have hPbg : Pb ⟨g, hg_lt⟩ = P ⟨g, hg_lt⟩ := by rw [tau_of_lt hg_lt] at hτg; omega
      have hQbg : Qb ⟨g, hg_lt⟩ = P ⟨g, hg_lt⟩ := by
        have := H.hpair ⟨g, hg_lt⟩; omega
      have hgk_lt : g * k < m := (mem_switchSet_iff.mp hk_mem).2.1
      have hτgk : tau P Pb (g * k) = 0 := by
        rcases sigma_disjoint_tau H (g * k) with h | h
        · exact absurd h (mem_switchSet_iff.mp hk_mem).2.2
        · exact h
      have hPbb : Pb ⟨g * k, hgk_lt⟩ = P ⟨g * k, hgk_lt⟩ := by
        rw [tau_of_lt hgk_lt] at hτgk; omega
      have hQbb : Qb ⟨g * k, hgk_lt⟩ = Q ⟨g * k, hgk_lt⟩ := by
        have := H.hpair ⟨g * k, hgk_lt⟩; omega
      have heq_ab : g + g * k = g * (k + 1) := by ring
      have hPbab : Pb ⟨g + g * k, by omega⟩ = P ⟨g + g * k, by omega⟩ := by
        have hi : (⟨g + g * k, by omega⟩ : Fin m) = ⟨g * (k + 1), hgk1_lt⟩ := Fin.ext heq_ab
        rw [hi]
        exact sub_eq_zero.mp ((tau_of_lt hgk1_lt).symm.trans hτgk1)
      have hQbab : Qb ⟨g + g * k, by omega⟩ = Q ⟨g + g * k, by omega⟩ := by
        have := H.hpair ⟨g + g * k, by omega⟩; omega
      have hc0 := h_class_eq i hr0
      have hc1 := h_class_eq (i + 1) hr1
      have hc2 := h_class_eq (i + k) hr2
      have hc3 := h_class_eq (i + k + 1) hr3
      have heq_ac : (⟨g + (j + g * i), by omega⟩ : Fin m) = ⟨j + g * (i + 1), hr1⟩ :=
        Fin.ext (by change g + (j + g * i) = j + g * (i + 1); ring)
      have heq_bc : (⟨g * k + (j + g * i), by omega⟩ : Fin m) = ⟨j + g * (i + k), hr2⟩ :=
        Fin.ext (by change g * k + (j + g * i) = j + g * (i + k); ring)
      have heq_abc : (⟨g + g * k + (j + g * i), habc⟩ : Fin m) =
          ⟨j + g * (i + k + 1), hr3⟩ :=
        Fin.ext (by change g + g * k + (j + g * i) = j + g * (i + k + 1); ring)
      have hmap := prefixDiff_input_mixed_zero H hg_pos hgk_pos
        (by omega : 0 < j + g * i)
        (fun h hh0 hhd hPQ hhdg =>
          hns_grid (g * k) hk_mem h hh0 hhd hPQ (dvd_mul_of_dvd_left hhdg k))
        (hns_grid (g * k) hk_mem)
        (fun h hh0 hhd hp hq hPQ hA hB =>
          hnc_class i hr0 h hh0 hhd hp hq hPQ (hA H.hm) (hB H.hm))
        ⟨g + g * k + (j + g * i), habc⟩
      have hbox := prefixDiff_mixed_distinct hg_pos hgk_pos (by omega) habc
        H.hP0 H.hQ0 H.hPb0 H.hQb0 (hgrid ⟨0, H.hm⟩ (dvd_zero g)).1
        (hgrid ⟨0, H.hm⟩ (dvd_zero g)).2
        (hgrid ⟨g, hg_lt⟩ (dvd_refl g)).1 (hgrid ⟨g, hg_lt⟩ (dvd_refl g)).2
        (hgrid ⟨g * k, hgk_lt⟩ ⟨k, rfl⟩).1 (hgrid ⟨g * k, hgk_lt⟩ ⟨k, rfl⟩).2
        (hgrid ⟨g + g * k, by omega⟩ ⟨1 + k, by ring⟩).1
        (hgrid ⟨g + g * k, by omega⟩ ⟨1 + k, by ring⟩).2
        hQg_eq hPbg hQbg hPbb hQbb hPbab hQbab
        hc0.1 hc0.2.1 hc0.2.2
        (by rw [heq_ac]; exact hc1.1) (by rw [heq_ac]; exact hc1.2.1)
        (by rw [heq_ac]; exact hc1.2.2)
        (by rw [heq_bc]; exact hc2.1) (by rw [heq_bc]; exact hc2.2.1)
        (by rw [heq_bc]; exact hc2.2.2)
        (by rw [heq_abc]; exact hc3.1) (by rw [heq_abc]; exact hc3.2.1)
        (by rw [heq_abc]; exact hc3.2.2)
        H.hP H.hA H.hB
        (by rw [heq_ac]; exact hρ_const i (i + 1) hr0 hr1)
        (by rw [heq_ac, heq_bc]; exact hρ_const (i + 1) (i + k) hr1 hr2)
        (by rw [heq_bc, heq_abc]; exact hρ_const (i + k) (i + k + 1) hr2 hr3)
      rw [hmap] at hbox
      have hσ_ne : ((Q ⟨g * k, by omega⟩ - P ⟨g * k, by omega⟩ : ℤ) : ℚ) ≠ 0 := by
        have hσ := (mem_switchSet_iff.mp hk_mem).2.2
        rw [sigma_of_lt hgk_lt] at hσ
        exact_mod_cast hσ
      have h0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp hbox.symm).resolve_left hσ_ne)
      simpa [f, q, heq_ac, heq_bc, heq_abc] using (sub_eq_zero.mp h0).symm
    intro i₁ i₂ hi₁ hi₂
    exact cayley_punctured_const hn3 hS'_sub hS'_ne hS'_sym hS'_gcd f hf_edge
      ⟨i₁, by omega⟩ ⟨i₂, by omega⟩

end LiftTransitions

end SkewRibbonTensor.FirstColumn
