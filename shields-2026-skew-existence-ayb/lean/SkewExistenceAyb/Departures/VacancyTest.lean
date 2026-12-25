/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Departures.ComplementaryReduction
import SkewGluing.OlsonHarris.Plan.MarkFacts.Positivity

/-!
# The vacancy test on a connected diagram

For a connected diagram `D`, whose supports may overlap, and distinct vacancies `a`, `b`,

`s_{D + a} = s_{D + b}`  if and only if  `v[a] (Mv)_a = v[b] (Mv)_b`.

This is the first step of the proof of `lem:complementary-sites`, with its converse.

**Differs from the paper's route.**  No quadratic identity at a generic point and no pencils are
used.  `s_{D + a}` is the Jacobi--Trudi determinant of `D` bordered by one row and column; under
`h_N ↦ h_N + 1` it changes by `v[a] (Mv)_a` up to a factor independent of `a`.  The test
therefore gives `s_D | s_{D + a} - s_{D + b}` by the irreducibility of `s_D`; the difference has
the weight of `s_D`, and its part of lowest degree in the letters cancels.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing
open PowerSeries (coeff)

/-! ### The part of lowest degree -/

section Lowest

variable {N : ℕ} {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- **The part of lowest degree** of a heat minor with common positions `cK` and other rows and
columns `r`, `c`: it has degree `|μ|`, and is the minor on `r`, `c`. -/
theorem scaleHom_det_common (cK : κ → Fin (N + 1)) (r c : μ → Fin (N + 1))
    (hK : Function.Injective cK) (hr : ∀ i k, r i ≠ cK k) (hc : ∀ j k, cK k ≠ c j)
    (hrc : ∀ i j, r i ≠ c j) :
    ∃ u : PowerSeries Lambda,
      scaleHom (Matrix.of fun s t => lamT N (Sum.elim cK r s) (Sum.elim cK c t)).det
          = PowerSeries.X ^ Fintype.card μ * u
        ∧ PowerSeries.constantCoeff u = (Matrix.of fun i j => strictT N (r i) (c j)).det := by
  set P : Matrix κ κ Lambda := Matrix.of fun i k => strictT N (cK i) (cK k) with hP
  set Q : Matrix κ μ Lambda := Matrix.of fun i j => strictT N (cK i) (c j) with hQ
  set R : Matrix μ κ Lambda := Matrix.of fun i k => strictT N (r i) (cK k) with hR
  set S : Matrix μ μ Lambda := Matrix.of fun i j => strictT N (r i) (c j) with hS
  set C : Lambda →+* PowerSeries Lambda := PowerSeries.C with hC
  set X : PowerSeries Lambda := PowerSeries.X with hX
  have ent : ∀ i k : Fin (N + 1), scaleHom (lamT N i k)
      = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) (PowerSeries Lambda)) i k
        + X * C (strictT N i k) := by
    intro i k
    have e : lamT N i k
        = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) Lambda) i k + strictT N i k := by
      rw [strictT, Matrix.sub_apply, add_sub_cancel]
    rw [e, map_add, scaleHom_strictT]
    congr 1
    rw [one_apply, one_apply]
    split_ifs <;> simp
  have mat : scaleHom.mapMatrix (Matrix.of fun s t => lamT N (Sum.elim cK r s) (Sum.elim cK c t))
      = fromBlocks (1 + X • P.map C) (X • Q.map C) (X • R.map C) (X • S.map C) := by
    ext s t : 1
    rcases s with i | i <;> rcases t with k | k <;>
      simp only [RingHom.mapMatrix_apply, map_apply, of_apply, Sum.elim_inl, Sum.elim_inr, ent,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hP, hQ, hR, hS]
    · congr 1
      rw [one_apply, one_apply]
      exact if_congr hK.eq_iff rfl rfl
    · rw [one_apply_ne (hc k i), zero_add]
    · rw [one_apply_ne (hr i k), zero_add]
    · rw [one_apply_ne (hrc i k), zero_add]
  have unit : IsUnit (1 + X • P.map C).det := by
    refine PowerSeries.isUnit_iff_constantCoeff.2 ?_
    have : (1 + X • P.map C).map PowerSeries.constantCoeff = 1 := by
      ext i k : 1
      simp [hX, Matrix.one_apply, apply_ite (PowerSeries.constantCoeff (R := Lambda))]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, this, det_one]
    exact isUnit_one
  have := invertibleOfIsUnitDet _ unit
  set W := (1 + X • P.map C)⁻¹ with hW
  set Z := S.map C - X • (R.map C * W * Q.map C) with hZ
  refine ⟨(1 + X • P.map C).det * Z.det, ?_, ?_⟩
  · have schur : X • S.map C - X • R.map C * ⅟(1 + X • P.map C) * X • Q.map C = X • Z := by
      rw [invOf_eq_nonsing_inv, ← hW, hZ, smul_sub, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul]
    rw [RingHom.map_det, mat, det_fromBlocks₁₁, schur, det_smul, ← mul_assoc, ← mul_assoc,
      mul_comm (det _)]
  · have : Z.map PowerSeries.constantCoeff = S := by
      ext i k : 1
      simp [hZ, hX, hC]
    have c1 : PowerSeries.constantCoeff (1 + X • P.map C).det = 1 := by
      have e : (1 + X • P.map C).map PowerSeries.constantCoeff = 1 := by
        ext i k : 1
        simp [hX, Matrix.one_apply, apply_ite (PowerSeries.constantCoeff (R := Lambda))]
      rw [RingHom.map_det, RingHom.mapMatrix_apply, e, det_one]
    rw [map_mul, c1, one_mul, RingHom.map_det, RingHom.mapMatrix_apply, this]

end Lowest

/-! ### Reordering a Jacobi--Trudi determinant -/

/-- Any listing of the two supports computes `s_C` up to sign. -/
theorem cellSchur_eq_sign_det {N : ℕ} {C : Diagram} (hC : IsConnectedSkew C)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (gr gc : ι → Fin (N + 1))
    (hr : Function.Injective gr) (hc : Function.Injective gc)
    (ir : Set.range (fun i => (gr i).val) = ↑(boundaryX C))
    (ic : Set.range (fun i => (gc i).val) = ↑(boundaryY C)) :
    ∃ ε : ℤˣ, (Matrix.of fun i k => lamT N (gr i) (gc k)).det = (ε : ℤ) * cellSchur C := by
  obtain ⟨T⟩ := nonempty_seats hC
  have range_eq : ∀ (x : Fin (T.rows + 1) → ℕ) (s : Finset ℕ), univ.image x = s →
      (s : Set ℕ) = Set.range x := by
    intro x s h
    rw [← h, coe_image, coe_univ, Set.image_univ]
  obtain ⟨ex, hex⟩ := exists_seatEquiv _ (fun a b h => hr (Fin.ext h)) T.x T.x_mono
    (ir.trans (range_eq _ _ T.image_x))
  obtain ⟨ey, hey⟩ := exists_seatEquiv _ (fun a b h => hc (Fin.ext h)) T.y T.y_mono
    (ic.trans (range_eq _ _ T.image_y))
  set M := Matrix.of fun i k => lamT N (gr i) (gc k) with hM
  have e : (Matrix.of fun i j : Fin (T.rows + 1) => hh ((T.x i : ℤ) - T.y j))
      = (M.submatrix ex ex).submatrix id (ey.trans ex.symm) := by
    ext i k : 1
    simp only [of_apply, submatrix_apply, id, Equiv.trans_apply, Equiv.apply_symm_apply, hM,
      lamT, hex i, hey k]
  have det : cellSchur C = (Equiv.Perm.sign (ey.trans ex.symm) : ℤ) * M.det := by
    rw [T.schur_eq, jtDet, e, det_permute', det_submatrix_equiv_self]
  refine ⟨Equiv.Perm.sign (ey.trans ex.symm), ?_⟩
  rw [det, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one, one_mul]

/-- The reduced supports are again sorted: `y ≤ x` term by term. -/
theorem orderEmb_le_of_le {n m : ℕ} (x y : Fin n → ℕ) (hx : StrictMono x) (hy : StrictMono y)
    (hle : ∀ i, y i ≤ x i) (X Y : Finset ℕ) (iX : univ.image x = X) (iY : univ.image y = Y)
    (hX : (X \ Y).card = m) (hY : (Y \ X).card = m) (i : Fin m) :
    (Y \ X).orderEmbOfFin hY i ≤ (X \ Y).orderEmbOfFin hX i := by
  set k := (X \ Y).orderEmbOfFin hX i with hk
  by_contra hlt
  rw [not_le] at hlt
  have full : (X.filter (· ≤ k)).card ≤ (Y.filter (· ≤ k)).card := by
    have sub : (univ.filter fun j => x j ≤ k) ⊆ univ.filter fun j => y j ≤ k := fun j hj => by
      rw [mem_filter] at hj ⊢
      exact ⟨mem_univ _, (hle j).trans hj.2⟩
    have := card_le_card sub
    rwa [← card_image_of_injective _ hx.injective, ← card_image_of_injective _ hy.injective,
      ← filter_image (p := (· ≤ k)), ← filter_image (p := (· ≤ k)), iX, iY] at this
  have split : ∀ A B : Finset ℕ, (A.filter (· ≤ k)).card
      = ((A \ B).filter (· ≤ k)).card + ((A ∩ B).filter (· ≤ k)).card := by
    intro A B
    rw [← card_union_of_disjoint (disjoint_filter_filter (disjoint_sdiff_inter A B)),
      ← filter_union, sdiff_union_inter]
  have red : ((X \ Y).filter (· ≤ k)).card ≤ ((Y \ X).filter (· ≤ k)).card := by
    rw [split X Y, split Y X, inter_comm Y X] at full
    omega
  have low : (i : ℕ) + 1 ≤ ((X \ Y).filter (· ≤ k)).card := by
    have sub : (Iic i).image ((X \ Y).orderEmbOfFin hX) ⊆ (X \ Y).filter (· ≤ k) := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
      exact mem_filter.2 ⟨orderEmbOfFin_mem _ _ _,
        ((X \ Y).orderEmbOfFin hX).monotone (mem_Iic.1 hj)⟩
    have := card_le_card sub
    rwa [card_image_of_injective _ ((X \ Y).orderEmbOfFin hX).injective, Fin.card_Iic] at this
  have high : ((Y \ X).filter (· ≤ k)).card ≤ i := by
    have sub : (Y \ X).filter (· ≤ k) ⊆ (Iio i).image ((Y \ X).orderEmbOfFin hY) := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      rw [← mem_coe, ← range_orderEmbOfFin (Y \ X) hY] at hz1
      obtain ⟨j, rfl⟩ := hz1
      refine mem_image.2 ⟨j, mem_Iio.2 (lt_of_not_ge fun c => ?_), rfl⟩
      exact absurd (hlt.trans_le (((Y \ X).orderEmbOfFin hY).monotone c)) (not_lt.2 hz2)
    exact (card_le_card sub).trans (card_image_le.trans (Fin.card_Iio i).le)
  omega

/-! ### A homogeneous multiple of the same weight -/

/-- If `p` and `p * q` are homogeneous of the same index weight and `p ≠ 0`, then `q` is a
constant. -/
theorem eq_C_of_weight {p q : Lambda} {d : ℕ} (p0 : p ≠ 0)
    (hp : MvPolynomial.IsWeightedHomogeneous lambdaWeight p d)
    (hpq : MvPolynomial.IsWeightedHomogeneous lambdaWeight (p * q) d) :
    ∃ r : ℚ, q = MvPolynomial.C r := by
  set φ : Lambda →+* Polynomial Lambda := MvPolynomial.eval₂Hom
    (Polynomial.C.comp MvPolynomial.C)
    (fun k => Polynomial.C (MvPolynomial.X k) * Polynomial.X ^ (k : ℕ)) with hφ
  have mono : ∀ (e : ℕ+ →₀ ℕ) (a : ℚ), φ (MvPolynomial.monomial e a)
      = Polynomial.C (MvPolynomial.monomial e a)
        * Polynomial.X ^ Finsupp.weight lambdaWeight e := by
    intro e a
    rw [hφ, MvPolynomial.eval₂Hom_monomial, MvPolynomial.monomial_eq (s := e), map_mul,
      RingHom.comp_apply, mul_assoc]
    congr 1
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.prod, Finsupp.sum, map_prod,
      ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    rw [mul_pow, ← pow_mul, map_pow, smul_eq_mul, mul_comm (e k)]
    rfl
  have homog : ∀ f : Lambda, MvPolynomial.IsWeightedHomogeneous lambdaWeight f d →
      φ f = Polynomial.C f * Polynomial.X ^ d := by
    intro f hf
    conv_lhs => rw [f.as_sum]
    conv_rhs => rw [f.as_sum]
    rw [map_sum, map_sum, sum_mul]
    refine sum_congr rfl fun e he => ?_
    rw [mono, hf (MvPolynomial.mem_support_iff.1 he)]
  have back : ∀ f : Lambda, Polynomial.eval 1 (φ f) = f := by
    intro f
    have : (Polynomial.evalRingHom 1).comp φ = RingHom.id Lambda := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) fun k => ?_
      · simp [hφ]
      · simp [hφ]
    exact RingHom.congr_fun this f
  have zero : ∀ f : Lambda, Polynomial.eval 0 (φ f)
      = MvPolynomial.C (MvPolynomial.constantCoeff f) := by
    intro f
    have : (Polynomial.evalRingHom 0).comp φ
        = (MvPolynomial.C : ℚ →+* Lambda).comp MvPolynomial.constantCoeff := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) fun k => ?_
      · simp [hφ]
      · simp [hφ]
    exact RingHom.congr_fun this f
  have e : Polynomial.C p * Polynomial.X ^ d * φ q
      = Polynomial.C p * Polynomial.X ^ d * Polynomial.C q := by
    rw [← homog p hp, ← map_mul, homog _ hpq, homog p hp, map_mul]
    ring
  have c := mul_left_cancel₀ (mul_ne_zero (Polynomial.C_ne_zero.2 p0)
    (pow_ne_zero _ Polynomial.X_ne_zero)) e
  refine ⟨MvPolynomial.constantCoeff q, ?_⟩
  rw [← zero, c, Polynomial.eval_C]

/-! ### The vacancy test -/

set_option maxHeartbeats 1600000 in
-- one assembly of the bordered determinants and the two signals
/-- **The vacancy test**, with its converse, on any connected diagram. -/
theorem cellSchur_installed_eq_iff {D : Diagram} (hD : IsConnectedSkew D) {N : ℕ}
    (hN : span D = N) (hN0 : 0 < N) (a b : Fin (N + 1)) (aY : a.val ∉ boundaryY D)
    (aX : a.val ∉ boundaryX D) (bY : b.val ∉ boundaryY D) (bX : b.val ∉ boundaryX D) :
    cellSchur (installed D {a.val}) = cellSchur (installed D {b.val})
      ↔ vacancyValue hD N a = vacancyValue hD N b := by
  obtain ⟨T⟩ := nonempty_seats hD
  have mX : ∀ {k}, k ∈ boundaryX D ↔ ∃ i, T.x i = k := T.mem_boundaryX
  have mY : ∀ {k}, k ∈ boundaryY D ↔ ∃ i, T.y i = k := T.mem_boundaryY
  have xN : ∀ i, T.x i ≤ N := fun i => hN ▸ T.x_le i
  have yN : ∀ i, T.y i < N := fun i => hN ▸ T.y_lt i
  set n := T.rows + 1 with hn
  set rB : Fin n → Fin (N + 1) := fun i => ⟨T.x i, Nat.lt_succ_of_le (xN i)⟩ with hrB
  set cA : Fin n → Fin (N + 1) := fun i => ⟨T.y i, (yN i).trans (Nat.lt_succ_self _)⟩ with hcA
  have rBi : Function.Injective rB := fun i k h => T.x_mono.injective (Fin.mk.inj h)
  have cAi : Function.Injective cA := fun i k h => T.y_mono.injective (Fin.mk.inj h)
  set b0 : Fin n := Fin.last T.rows with hb0
  set a0 : Fin n := 0 with ha0
  have rb0 : ∀ i, (rB i).val = N ↔ i = b0 := by
    intro i
    change T.x i = N ↔ _
    rw [← hN, ← T.x_last, hb0]
    exact T.x_mono.injective.eq_iff
  have ca0 : ∀ i, (cA i).val = 0 ↔ i = a0 := by
    intro i
    change T.y i = 0 ↔ _
    rw [← T.y_zero, ha0]
    exact T.y_mono.injective.eq_iff
  -- a vacancy is internal
  have internal : ∀ v : Fin (N + 1), v.val ∉ boundaryY D → v.val ∉ boundaryX D →
      0 < v.val ∧ v.val < N := by
    intro v vY vX
    refine ⟨Nat.pos_of_ne_zero fun h => vY (mY.2 ⟨0, by rw [T.y_zero, h]⟩),
      lt_of_le_of_ne (Nat.lt_succ_iff.1 v.isLt) fun h =>
        vX (mX.2 ⟨Fin.last _, by rw [T.x_last, hN, h]⟩)⟩
  have rBv : ∀ v : Fin (N + 1), v.val ∉ boundaryX D → ∀ i, rB i ≠ v := fun v vX i h =>
    vX (mX.2 ⟨i, congrArg Fin.val h⟩)
  have cAv : ∀ v : Fin (N + 1), v.val ∉ boundaryY D → ∀ i, cA i ≠ v := fun v vY i h =>
    vY (mY.2 ⟨i, congrArg Fin.val h⟩)
  -- the heat matrix and its borders
  set A : Matrix (Fin n) (Fin n) Lambda := Matrix.of fun i k => lamT N (rB i) (cA k) with hA
  set B : Fin (N + 1) → Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) Lambda := fun v =>
    Matrix.of fun s t => lamT N (Sum.elim rB (fun _ => v) s) (Sum.elim cA (fun _ => v) t) with hB
  have dA : A.det = cellSchur D := by
    rw [hA, T.schur_eq, jtDet]
    rfl
  -- the two installations
  have neut : ∀ v : Fin (N + 1), v.val ∉ boundaryY D → v.val ∉ boundaryX D →
      Neutral D {v.val} := by
    intro v vY vX k hk
    rw [mem_singleton.1 hk]
    exact ⟨by have := (internal v vY vX).2; omega, vY, vX⟩
  have dB : ∀ v : Fin (N + 1), v.val ∉ boundaryY D → v.val ∉ boundaryX D →
      ∃ ε : ℤˣ, (B v).det = (ε : ℤ) * cellSchur (installed D {v.val}) := by
    intro v vY vX
    have nv := neut v vY vX
    refine cellSchur_eq_sign_det (isConnectedSkew_installed hD nv) _ _
      (Function.Injective.sumElim rBi (fun _ _ _ => rfl) fun i _ => rBv v vX i)
      (Function.Injective.sumElim cAi (fun _ _ _ => rfl) fun i _ => cAv v vY i) ?_ ?_
    · ext k
      rw [mem_coe, mem_boundaryX_installed hD nv, mem_singleton, mX]
      constructor
      · rintro ⟨i | i, rfl⟩
        exacts [Or.inl ⟨i, rfl⟩, Or.inr rfl]
      · rintro (⟨i, rfl⟩ | rfl)
        exacts [⟨Sum.inl i, rfl⟩, ⟨Sum.inr (), rfl⟩]
    · ext k
      rw [mem_coe, mem_boundaryY_installed hD nv, mem_singleton, mY]
      constructor
      · rintro ⟨i | i, rfl⟩
        exacts [Or.inl ⟨i, rfl⟩, Or.inr rfl]
      · rintro (⟨i, rfl⟩ | rfl)
        exacts [⟨Sum.inl i, rfl⟩, ⟨Sum.inr (), rfl⟩]
  -- the lowest parts
  set X := boundaryX D with hXdef
  set Y := boundaryY D with hYdef
  have cardX : X.card = n := by
    rw [hXdef, ← T.image_x, card_image_of_injective _ T.x_mono.injective, card_univ,
      Fintype.card_fin]
  have cardY : Y.card = n := by
    rw [hYdef, ← T.image_y, card_image_of_injective _ T.y_mono.injective, card_univ,
      Fintype.card_fin]
  set m := (X \ Y).card with hm
  have hm' : (Y \ X).card = m := by
    have h1 := card_sdiff_add_card_inter X Y
    have h2 := card_sdiff_add_card_inter Y X
    rw [inter_comm] at h2
    omega
  set x1 := (X \ Y).orderEmbOfFin hm.symm with hx1
  set y1 := (Y \ X).orderEmbOfFin hm' with hy1
  have XleN : ∀ k ∈ X, k < N + 1 := fun k hk => by
    obtain ⟨i, rfl⟩ := mX.1 hk
    exact Nat.lt_succ_of_le (xN i)
  have YleN : ∀ k ∈ Y, k < N + 1 := fun k hk => by
    obtain ⟨i, rfl⟩ := mY.1 hk
    exact (yN i).trans (Nat.lt_succ_self _)
  set cK : ↥(X ∩ Y) → Fin (N + 1) := fun c => ⟨c.1, XleN _ (mem_inter.1 c.2).1⟩ with hcK
  set r1 : Fin m → Fin (N + 1) := fun i =>
    ⟨x1 i, XleN _ (mem_sdiff.1 (orderEmbOfFin_mem _ _ i)).1⟩ with hr1
  set c1 : Fin m → Fin (N + 1) := fun i =>
    ⟨y1 i, YleN _ (mem_sdiff.1 (orderEmbOfFin_mem _ _ i)).1⟩ with hc1
  set Sd := (Matrix.of fun i j => strictT N (r1 i) (c1 j)).det with hSd
  have S0 : Sd ≠ 0 := by
    have e : Sd = jtDet (fun i => x1 i) (fun i => y1 i) := by
      rw [hSd, jtDet]
      congr 1
      ext i j : 1
      have ne : x1 i ≠ y1 j := fun h =>
        (mem_sdiff.1 (orderEmbOfFin_mem (X \ Y) hm.symm i)).2
          (h ▸ (mem_sdiff.1 (orderEmbOfFin_mem (Y \ X) hm' j)).1)
      rw [of_apply, of_apply, strictT_apply]
      simp only [hr1, hc1]
      split_ifs with h
      · rw [← Nat.cast_sub h.le, hh_natCast]
      · rw [hh_of_neg (by omega)]
    rw [e]
    exact jtDet_ne_zero x1.strictMono y1.strictMono
      (orderEmb_le_of_le T.x T.y T.x_mono T.y_mono T.sorted_le X Y T.image_x T.image_y _ _)
  have cKi : Function.Injective cK := fun c d h => Subtype.ext (Fin.mk.inj h)
  -- the listings by common and other positions
  have listing : ∀ (s : Finset ℕ) (o : Fin m → ℕ) (z : Fin n → ℕ), StrictMono z →
      Function.Injective o → (∀ i, o i ∈ s) → (∀ i, o i ∉ X ∩ Y) → X ∩ Y ⊆ s → s.card = n →
      univ.image z = s → (X ∩ Y).card + m = n →
      ∃ e : Fin n ≃ ↥(X ∩ Y) ⊕ Fin m, ∀ i, z i = Sum.elim (fun c => c.1) o (e i) := by
    intro s o z zm oi os oc sub sc iz count
    have inj : Function.Injective (Sum.elim (fun c : ↥(X ∩ Y) => c.1) o) :=
      Function.Injective.sumElim Subtype.val_injective oi fun c i h => oc i (h ▸ c.2)
    refine exists_seatEquiv _ inj z zm ?_
    have img : univ.image (Sum.elim (fun c : ↥(X ∩ Y) => c.1) o) = s := by
      refine eq_of_subset_of_card_le (fun k hk => ?_) ?_
      · obtain ⟨t, -, rfl⟩ := mem_image.1 hk
        rcases t with c | i
        exacts [sub c.2, os i]
      · rw [card_image_of_injective _ inj, card_univ, Fintype.card_sum, Fintype.card_coe,
          Fintype.card_fin, sc, count]
    rw [← iz] at img
    have := congrArg (fun t : Finset ℕ => (t : Set ℕ)) img
    simpa only [coe_image, coe_univ, Set.image_univ] using this
  have count : (X ∩ Y).card + m = n := by
    have := card_sdiff_add_card_inter X Y
    omega
  obtain ⟨er, her⟩ := listing X x1 T.x T.x_mono x1.injective
    (fun i => (mem_sdiff.1 (orderEmbOfFin_mem _ _ i)).1)
    (fun i h => (mem_sdiff.1 (orderEmbOfFin_mem (X \ Y) hm.symm i)).2 (mem_inter.1 h).2)
    inter_subset_left cardX T.image_x count
  obtain ⟨ec, hec⟩ := listing Y y1 T.y T.y_mono y1.injective
    (fun i => (mem_sdiff.1 (orderEmbOfFin_mem _ _ i)).1)
    (fun i h => (mem_sdiff.1 (orderEmbOfFin_mem (Y \ X) hm' i)).2 (mem_inter.1 h).1)
    inter_subset_right cardY T.image_y count
  have rBer : ∀ s, rB (er.symm s) = Sum.elim cK r1 s := by
    intro s
    have := her (er.symm s)
    rw [Equiv.apply_symm_apply] at this
    rcases s with c | i <;> exact Fin.ext this
  have cAec : ∀ s, cA (ec.symm s) = Sum.elim cK c1 s := by
    intro s
    have := hec (ec.symm s)
    rw [Equiv.apply_symm_apply] at this
    rcases s with c | i <;> exact Fin.ext this
  set π : Equiv.Perm (↥(X ∩ Y) ⊕ Fin m) := ec.symm.trans er with hπ
  set sg : Lambda := ((Equiv.Perm.sign π : ℤ) : Lambda) with hsg
  have r1K : ∀ i k, r1 i ≠ cK k := fun i k h => by
    have : x1 i = k.1 := congrArg Fin.val h
    exact (mem_sdiff.1 (orderEmbOfFin_mem (X \ Y) hm.symm i)).2 (this ▸ (mem_inter.1 k.2).2)
  have Kc1 : ∀ j k, cK k ≠ c1 j := fun j k h => by
    have : k.1 = y1 j := congrArg Fin.val h
    exact (mem_sdiff.1 (orderEmbOfFin_mem (Y \ X) hm' j)).2 (this ▸ (mem_inter.1 k.2).1)
  have r1c1 : ∀ i j, r1 i ≠ c1 j := fun i j h => by
    have : x1 i = y1 j := congrArg Fin.val h
    exact (mem_sdiff.1 (orderEmbOfFin_mem (X \ Y) hm.symm i)).2
      (this ▸ (mem_sdiff.1 (orderEmbOfFin_mem (Y \ X) hm' j)).1)
  have lowA : ∃ u, scaleHom A.det = scaleHom sg * (PowerSeries.X ^ m * u)
      ∧ PowerSeries.constantCoeff u = Sd := by
    obtain ⟨u, h1, h2⟩ := scaleHom_det_common cK r1 c1 cKi r1K Kc1 r1c1
    refine ⟨u, ?_, h2⟩
    have e : (Matrix.of fun s t => lamT N (Sum.elim cK r1 s) (Sum.elim cK c1 t))
        = (A.submatrix er.symm er.symm).submatrix id π := by
      ext s t : 1
      simp only [of_apply, submatrix_apply, id, hA, hπ, Equiv.trans_apply,
        Equiv.symm_apply_apply, rBer, cAec]
    have d : (Matrix.of fun s t => lamT N (Sum.elim cK r1 s) (Sum.elim cK c1 t)).det
        = sg * A.det := by
      rw [e, det_permute', det_submatrix_equiv_self]
    have sq : sg * sg = 1 := by
      rw [hsg, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    rw [Fintype.card_fin] at h1
    rw [← h1, d, ← map_mul, ← mul_assoc, sq, one_mul]
  have lowB : ∀ v : Fin (N + 1), v.val ∉ boundaryY D → v.val ∉ boundaryX D →
      ∃ u, scaleHom (B v).det = scaleHom sg * (PowerSeries.X ^ m * u)
        ∧ PowerSeries.constantCoeff u = Sd := by
    intro v vY vX
    set cK' : ↥(X ∩ Y) ⊕ Unit → Fin (N + 1) := Sum.elim cK fun _ => v with hcK'
    have vK : ∀ k, cK k ≠ v := fun k h => vX (by
      have : k.1 = v.val := congrArg Fin.val h
      exact this ▸ (mem_inter.1 k.2).1)
    obtain ⟨u, h1, h2⟩ := scaleHom_det_common cK' r1 c1
      (Function.Injective.sumElim cKi (fun _ _ _ => rfl) fun k _ => vK k)
      (fun i k => by
        rcases k with k | k
        · exact r1K i k
        · intro h
          have : x1 i = v.val := congrArg Fin.val h
          exact vX (this ▸ (mem_sdiff.1 (orderEmbOfFin_mem (X \ Y) hm.symm i)).1))
      (fun j k => by
        rcases k with k | k
        · exact Kc1 j k
        · intro h
          have : v.val = y1 j := congrArg Fin.val h
          exact vY (this ▸ (mem_sdiff.1 (orderEmbOfFin_mem (Y \ X) hm' j)).1))
      r1c1
    refine ⟨u, ?_, h2⟩
    set f : (↥(X ∩ Y) ⊕ Unit) ⊕ Fin m ≃ (↥(X ∩ Y) ⊕ Fin m) ⊕ Unit :=
      (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
        (Equiv.sumAssoc _ _ _).symm) with hf
    set M := (B v).submatrix (Equiv.sumCongr er.symm (Equiv.refl Unit))
      (Equiv.sumCongr er.symm (Equiv.refl Unit)) with hM
    have e : (Matrix.of fun s t => lamT N (Sum.elim cK' r1 s) (Sum.elim cK' c1 t))
        = (M.submatrix id (Equiv.sumCongr π (Equiv.refl Unit))).submatrix f f := by
      ext s t : 1
      have row : ∀ s, Sum.elim cK' r1 s
          = Sum.elim rB (fun _ => v) (Equiv.sumCongr er.symm (Equiv.refl Unit) (f s)) := by
        rintro ((c | u') | i)
        · exact (rBer (Sum.inl c)).symm
        · rfl
        · exact (rBer (Sum.inr i)).symm
      have col : ∀ t, Sum.elim cK' c1 t = Sum.elim cA (fun _ => v)
          (Equiv.sumCongr er.symm (Equiv.refl Unit)
            (Equiv.sumCongr π (Equiv.refl Unit) (f t))) := by
        have pe : ∀ z, cA (er.symm (π z)) = Sum.elim cK c1 z := fun z => by
          rw [hπ, Equiv.trans_apply, Equiv.symm_apply_apply, cAec]
        rintro ((c | u') | i)
        · exact (pe (Sum.inl c)).symm
        · rfl
        · exact (pe (Sum.inr i)).symm
      rw [of_apply, row, col]
      rfl
    have d : (Matrix.of fun s t => lamT N (Sum.elim cK' r1 s) (Sum.elim cK' c1 t)).det
        = sg * (B v).det := by
      have sgn : Equiv.Perm.sign (Equiv.sumCongr π (Equiv.refl Unit)) = Equiv.Perm.sign π := by
        change Equiv.Perm.sign (Equiv.Perm.sumCongr π (1 : Equiv.Perm Unit)) = _
        rw [Equiv.Perm.sign_sumCongr, map_one, mul_one]
      rw [e, det_submatrix_equiv_self, det_permute', sgn, hM, det_submatrix_equiv_self]
    have sq : sg * sg = 1 := by
      rw [hsg, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    rw [Fintype.card_fin] at h1
    rw [← h1, d, ← map_mul, ← mul_assoc, sq, one_mul]
  -- over the field: the change of the bordered determinants under the shift
  set κf : Lambda →+* HField := algebraMap Lambda HField with hκf
  have κi : Function.Injective κf := IsFractionRing.injective Lambda HField
  set σ := shiftHom N 1 with hσ
  set AK := A.map κf with hAK
  set u : Fin n → HField := Pi.single b0 1 with hu
  set w : Fin n → HField := Pi.single a0 1 with hw
  set row : Fin (N + 1) → Fin n → HField := fun v k => κf (lamT N v (cA k)) with hrow
  set col : Fin (N + 1) → Fin n → HField := fun v i => κf (lamT N (rB i) v) with hcol
  set xx : Fin (N + 1) → HField := fun v => row v ⬝ᵥ (AK⁻¹ *ᵥ u) with hxx
  set yy : Fin (N + 1) → HField := fun v => (w ᵥ* AK⁻¹) ⬝ᵥ col v with hyy
  have AK0 : AK.det ≠ 0 := by
    rw [hAK, ← RingHom.mapMatrix_apply, ← RingHom.map_det, dA]
    exact (map_ne_zero_iff κf κi).2 T.cellSchur_ne_zero
  have unitA : IsUnit AK.det := isUnit_iff_ne_zero.2 AK0
  have shift : ∀ i k : Fin (N + 1), σ (lamT N i k)
      = lamT N i k + if i.val = N ∧ k.val = 0 then 1 else 0 := by
    intro i k
    have e : lamT N i k
        = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) Lambda) i k + strictT N i k := by
      rw [strictT, Matrix.sub_apply, add_sub_cancel]
    have o : σ ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) Lambda) i k)
        = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) Lambda) i k := by
      rw [one_apply]
      split_ifs <;> simp
    rw [e, map_add, o, hσ, shiftHom_strictT hN0, add_assoc]
  have shiftA : A.map (κf.comp σ) = AK + vecMulVec u w := by
    ext i k : 1
    rw [map_apply, RingHom.comp_apply, hA, of_apply, shift, map_add, Matrix.add_apply, hAK,
      map_apply]
    congr 1
    rw [vecMulVec_apply, hu, hw, Pi.single_apply, Pi.single_apply]
    simp only [rb0, ca0]
    by_cases q1 : i = b0 <;> by_cases q2 : k = a0 <;> simp [q1, q2]
  set δ : HField := 1 + w ⬝ᵥ (AK⁻¹ *ᵥ u) with hδ
  have detA' : (AK + vecMulVec u w).det = AK.det * δ := by
    have e : AK + vecMulVec u w
        = AK * (1 + replicateCol Unit (AK⁻¹ *ᵥ u) * replicateRow Unit w) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← replicateCol_mulVec,
        mulVec_mulVec, mul_nonsing_inv _ unitA, one_mulVec, vecMulVec_eq Unit]
    rw [e, det_mul, det_one_add_replicateCol_mul_replicateRow, ← hδ]
  have δ0 : δ ≠ 0 := by
    have : (AK + vecMulVec u w).det ≠ 0 := by
      rw [← shiftA, ← RingHom.mapMatrix_apply, ← RingHom.map_det, dA]
      exact (map_ne_zero_iff (κf.comp σ) fun x y h => shiftHom_injective N (κi h)).2
        T.cellSchur_ne_zero
    rw [detA'] at this
    exact right_ne_zero_of_mul this
  have inv : (AK + vecMulVec u w)⁻¹
      = AK⁻¹ - δ⁻¹ • vecMulVec (AK⁻¹ *ᵥ u) (w ᵥ* AK⁻¹) := by
    refine inv_eq_right_inv ?_
    have a1 : AK * vecMulVec (AK⁻¹ *ᵥ u) (w ᵥ* AK⁻¹) = vecMulVec u (w ᵥ* AK⁻¹) := by
      rw [mul_vecMulVec, mulVec_mulVec, mul_nonsing_inv _ unitA, one_mulVec]
    have a2 : vecMulVec u w * AK⁻¹ = vecMulVec u (w ᵥ* AK⁻¹) := by
      rw [vecMulVec_mul]
    have a3 : vecMulVec u w * vecMulVec (AK⁻¹ *ᵥ u) (w ᵥ* AK⁻¹)
        = (δ - 1) • vecMulVec u (w ᵥ* AK⁻¹) := by
      rw [vecMulVec_mul_vecMulVec, hδ, add_sub_cancel_left, vecMulVec_smul]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      mul_nonsing_inv _ unitA, a1, a2, a3, smul_smul]
    have : δ⁻¹ * (δ - 1) = 1 - δ⁻¹ := by
      rw [mul_sub, inv_mul_cancel₀ δ0, mul_one]
    rw [this, sub_smul, one_smul]
    abel
  -- the Schur complement of one border
  have border : ∀ (M : Matrix (Fin n) (Fin n) HField) (c r : Fin n → HField), M.det ≠ 0 →
      (fromBlocks M (replicateCol Unit c) (replicateRow Unit r) 1).det
        = M.det * (1 - r ⬝ᵥ (M⁻¹ *ᵥ c)) := by
    intro M c r h
    have := invertibleOfIsUnitDet M (isUnit_iff_ne_zero.2 h)
    rw [det_fromBlocks₁₁]
    congr 1
    rw [det_unique (n := Unit), invOf_eq_nonsing_inv, Matrix.mul_assoc, ← replicateCol_mulVec,
      Matrix.sub_apply, one_apply_eq]
    rfl
  have Bmap : ∀ (φ : Lambda →+* HField) (v : Fin (N + 1)),
      (∀ k, φ (lamT N v (cA k)) = row v k) → (∀ i, φ (lamT N (rB i) v) = col v i) →
      φ (lamT N v v) = 1 →
      φ (B v).det = (fromBlocks (A.map φ) (replicateCol Unit (col v))
        (replicateRow Unit (row v)) 1).det := by
    intro φ v h1 h2 h3
    rw [RingHom.map_det]
    congr 1
    ext s t : 1
    rcases s with i | s <;> rcases t with k | t
    · rfl
    · exact h2 i
    · exact h1 k
    · exact h3
  have diag : ∀ v : Fin (N + 1), lamT N v v = 1 := fun v => by
    rw [lamT, of_apply, sub_self, show ((0 : ℤ)) = ((0 : ℕ) : ℤ) from rfl, hh_natCast, hPos,
      dite_eq_right (lt_irrefl 0)]
  have change : ∀ v : Fin (N + 1), v.val ∉ boundaryY D → v.val ∉ boundaryX D →
      κf (σ (B v).det) = δ * κf (B v).det + AK.det * (xx v * yy v) := by
    intro v vY vX
    obtain ⟨v0, vN⟩ := internal v vY vX
    have h0 := Bmap κf v (fun _ => rfl) (fun _ => rfl) (by rw [diag, map_one])
    have h1 := Bmap (κf.comp σ) v
      (fun k => by
        rw [RingHom.comp_apply, shift, ite_eq_right (fun q => vN.ne q.1), add_zero])
      (fun i => by
        rw [RingHom.comp_apply, shift, ite_eq_right (fun q => v0.ne' q.2), add_zero])
      (by rw [diag, map_one])
    rw [RingHom.comp_apply] at h1
    rw [h1, shiftA, h0, ← hAK, border _ _ _ AK0, border _ _ _ (by
      rw [detA']; exact mul_ne_zero AK0 δ0), detA']
    have e : row v ⬝ᵥ ((AK + vecMulVec u w)⁻¹ *ᵥ col v)
        = row v ⬝ᵥ (AK⁻¹ *ᵥ col v) - δ⁻¹ * (xx v * yy v) := by
      rw [inv, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
        vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, hxx, hyy]
      ring
    rw [e]
    linear_combination AK.det * (xx v * yy v) * (mul_inv_cancel₀ δ0)
  -- the two signals
  set P : Fin n → HField := fun k => uA hD (T.y k) with hP
  set Ds := rotate D with hDs
  have hDr : IsConnectedSkew Ds := isConnectedSkew_rotate hD
  set Pr : Fin n → HField := fun i => uA hDr (N - T.x i) with hPr
  set χ : HField := coeff N (hS * uS hD) with hχ
  set χr : HField := coeff N (hS * uS hDr) with hχr
  have entry : ∀ i k : Fin (N + 1), κf (lamT N i k)
      = if k.val ≤ i.val then hK (i.val - k.val) else 0 := by
    intro i k
    rw [lamT, of_apply]
    split_ifs with h
    · rw [← Nat.cast_sub h, hh_natCast]
      rfl
    · rw [hh_of_neg (by omega), map_zero]
  have heatSum : ∀ (U : PowerSeries HField) (M : ℕ), M ≤ N → ∀ (f : Fin n → ℕ),
      Function.Injective f → (∀ k, k ≤ M → coeff k U ≠ 0 → ∃ i, f i = k) →
      coeff M (hS * U) = ∑ i, (if f i ≤ M then hK (M - f i) else 0) * coeff (f i) U := by
    intro U M _ f fi sup
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have r : ∑ i, (if f i ≤ M then hK (M - f i) else 0) * coeff (f i) U
        = ∑ k ∈ univ.image f, (if k ≤ M then hK (M - k) else 0) * coeff k U := by
      rw [sum_image fi.injOn]
    rw [r]
    have l : ∑ k ∈ range (M + 1), coeff k U * coeff (M - k) hS
        = ∑ k ∈ range (M + 1), (if k ≤ M then hK (M - k) else 0) * coeff k U := by
      refine sum_congr rfl fun k hk => ?_
      rw [ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hk)), mul_comm, hS, PowerSeries.coeff_mk]
    rw [l]
    have z : ∀ s : Finset ℕ, ∑ k ∈ s, (if k ≤ M then hK (M - k) else 0) * coeff k U
        = ∑ k ∈ s.filter fun k => k ≤ M ∧ coeff k U ≠ 0,
            (if k ≤ M then hK (M - k) else 0) * coeff k U := by
      intro s
      rw [sum_filter_of_ne]
      intro k _ hk
      refine ⟨?_, right_ne_zero_of_mul hk⟩
      by_contra c
      exact hk (by rw [ite_eq_right c, zero_mul])
    rw [z (range _), z (univ.image f)]
    congr 1
    ext k
    simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨sup k h1 h2, h1, h2⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨Nat.lt_succ_of_le h1, h1, h2⟩
  have supP : ∀ k, coeff k (uS hD) ≠ 0 → ∃ i, T.y i = k := by
    intro k h
    rw [coeff_uS] at h
    by_contra c
    exact h ((isInput_uA hD).support k fun hk => c (mY.1 hk))
  have supPr : ∀ k, k ≤ N → coeff k (uS hDr) ≠ 0 → ∃ i, N - T.x i = k := by
    intro k kN h
    rw [coeff_uS] at h
    have : k ∈ boundaryY Ds := by
      by_contra c
      exact h ((isInput_uA hDr).support k c)
    obtain ⟨-, hx⟩ := (mem_boundaryY_rotate hD).1 this
    obtain ⟨i, hi⟩ := mX.1 hx
    exact ⟨i, by omega⟩
  have xinj : Function.Injective fun i => N - T.x i := fun i k h => by
    have h1 := xN i
    have h2 := xN k
    simp only at h
    exact T.x_mono.injective (by omega)
  have heatD : ∀ v : Fin (N + 1), coeff v.val (hS * uS hD) = row v ⬝ᵥ P := by
    intro v
    rw [heatSum (uS hD) v.val (Nat.lt_succ_iff.1 v.isLt) T.y T.y_mono.injective
      (fun k _ h => supP k h)]
    refine sum_congr rfl fun k _ => ?_
    change _ = κf (lamT N v (cA k)) * _
    rw [entry, coeff_uS]
  have heatR : ∀ v : Fin (N + 1), coeff (N - v.val) (hS * uS hDr) = Pr ⬝ᵥ col v := by
    intro v
    rw [heatSum (uS hDr) (N - v.val) (Nat.sub_le _ _) _ xinj
      (fun k hk h => supPr k (hk.trans (Nat.sub_le _ _)) h)]
    refine sum_congr rfl fun i _ => ?_
    change _ = _ * κf (lamT N (rB i) v)
    rw [entry, coeff_uS, mul_comm]
    have h1 := xN i
    have h2 := Nat.lt_succ_iff.1 v.isLt
    change _ * (if N - T.x i ≤ N - v.val then hK (N - v.val - (N - T.x i)) else 0)
      = _ * (if v.val ≤ T.x i then hK (T.x i - v.val) else 0)
    congr 1
    refine if_congr (by omega) ?_ rfl
    congr 1
    omega
  have AP : AK *ᵥ P = χ • u := by
    funext i
    have z : (AK *ᵥ P) i = row (rB i) ⬝ᵥ P := rfl
    rw [z, ← heatD, Pi.smul_apply, smul_eq_mul, hu, Pi.single_apply]
    split_ifs with c
    · rw [mul_one, (rb0 i).2 c]
    · rw [mul_zero, coeff_hS_mul_uS]
      have lt : (rB i).val < N := lt_of_le_of_ne (xN i) (mt (rb0 i).1 c)
      exact (isInput_uA hD).test _ (mX.2 ⟨i, rfl⟩) (by rw [hN]; exact lt.ne)
  have PrA : Pr ᵥ* AK = χr • w := by
    funext k
    have z : (Pr ᵥ* AK) k = Pr ⬝ᵥ col (cA k) := rfl
    rw [z, ← heatR, Pi.smul_apply, smul_eq_mul, hw, Pi.single_apply]
    split_ifs with c
    · rw [mul_one, (ca0 k).2 c, Nat.sub_zero]
    · rw [mul_zero, coeff_hS_mul_uS]
      have ne : (cA k).val ≠ 0 := mt (ca0 k).1 c
      have lt : (cA k).val < N := yN k
      refine (isInput_uA hDr).test _ ?_ (by rw [hDs, span_rotate, hN]; omega)
      refine (mem_boundaryX_rotate hD).2 ⟨by omega, ?_⟩
      rw [hN, Nat.sub_sub_self lt.le]
      exact mY.2 ⟨k, rfl⟩
  have Pval : P = χ • (AK⁻¹ *ᵥ u) := by
    rw [← mulVec_smul, ← AP, mulVec_mulVec, nonsing_inv_mul _ unitA, one_mulVec]
  have Prval : Pr = χr • (w ᵥ* AK⁻¹) := by
    rw [← smul_vecMul, ← PrA, vecMul_vecMul, mul_nonsing_inv _ unitA, vecMul_one]
  have χ0 : χ ≠ 0 := by
    intro c
    have := congrFun Pval a0
    rw [c, zero_smul, Pi.zero_apply] at this
    simp only [hP, ha0, T.y_zero, uA_zero] at this
    exact one_ne_zero this
  have χr0 : χr ≠ 0 := by
    intro c
    have := congrFun Prval b0
    rw [c, zero_smul, Pi.zero_apply] at this
    simp only [hPr, hb0, T.x_last, hN, Nat.sub_self, uA_zero] at this
    exact one_ne_zero this
  have value : ∀ v : Fin (N + 1), v.val ∉ boundaryY D → v.val ∉ boundaryX D →
      vacancyValue hD N v = χ * χr * (xx v * yy v) := by
    intro v vY vX
    obtain ⟨v0, vN⟩ := internal v vY vX
    have z0 : coeff v.val (uS hD) = 0 := by
      rw [coeff_uS]
      exact (isInput_uA hD).support _ vY
    have z1 : coeff (N - v.val) (uS hDr) = 0 := by
      rw [coeff_uS]
      refine (isInput_uA hDr).support _ fun c => vX ?_
      have := ((mem_boundaryY_rotate hD).1 c).2
      rwa [hN, Nat.sub_sub_self vN.le] at this
    have s1 : coeff v.val (signal hD N) = χ * xx v := by
      rw [signal, map_sub, coeff_strictHead, ite_eq_left vN, ← coeff_hS_mul_uS hD, z0,
        sub_zero, heatD, Pval, dotProduct_smul, smul_eq_mul]
    have s2 : (antiBoard N (reflectedRatio hD) *ᵥ fun k => coeff k.val (signal hD N)) v
        = χr * yy v := by
      have conv : (antiBoard N (reflectedRatio hD) *ᵥ fun k => coeff k.val (signal hD N)) v
          = coeff (N - v.val) (reflectedRatio hD * signal hD N) :=
        antiBoard_mulVec_series N _ _ v
      have low : ∀ k < N, coeff k (signal hD N) = coeff k (hS * uS hD - uS hD) := by
        intro k hk
        rw [signal, map_sub, map_sub, coeff_hS_uS hD hk]
      have c : coeff (N - v.val) (reflectedRatio hD * signal hD N)
          = coeff (N - v.val) (hS * uS hDr - uS hDr) := by
        have e : reflectedRatio hD * (hS * uS hD - uS hD) = hS * uS hDr - uS hDr := by
          have r := reflectedRatio_mul hD
          rw [show reflectedRatio hD * (hS * uS hD - uS hD)
              = hS * (reflectedRatio hD * uS hD) - reflectedRatio hD * uS hD by ring, r]
        rw [← e, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine sum_congr rfl fun p hp => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        rw [low p.2 (by omega)]
      rw [conv, c, map_sub, z1, sub_zero, heatR, Prval, smul_dotProduct, smul_eq_mul]
    rw [vacancyValue, s1, s2]
    ring
  -- the test is the equality of `xx * yy`
  have test : vacancyValue hD N a = vacancyValue hD N b ↔ xx a * yy a = xx b * yy b := by
    rw [value a aY aX, value b bY bX]
    exact ⟨fun h => mul_left_cancel₀ (mul_ne_zero χ0 χr0) h, fun h => by rw [h]⟩
  rw [test]
  obtain ⟨εa, da⟩ := dB a aY aX
  obtain ⟨εb, db⟩ := dB b bY bX
  obtain ⟨ua, la1, la2⟩ := lowB a aY aX
  obtain ⟨ub, lb1, lb2⟩ := lowB b bY bX
  have sg0 : PowerSeries.constantCoeff (scaleHom sg) ≠ 0 := by
    rw [hsg, map_intCast, map_intCast]
    exact Int.cast_ne_zero.2 (Units.ne_zero _)
  have εsq : ∀ ε : ℤˣ, ((ε : ℤ) : Lambda) * ((ε : ℤ) : Lambda) = 1 := fun ε => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  constructor
  · intro hs
    have pm : (B a).det = (B b).det ∨ (B a).det = -(B b).det := by
      rw [da, db, hs]
      rcases Int.units_eq_one_or εa with rfl | rfl <;>
        rcases Int.units_eq_one_or εb with rfl | rfl <;> simp
    have eq : (B a).det = (B b).det := by
      refine pm.resolve_right fun c => ?_
      have h := congrArg scaleHom c
      rw [map_neg, la1, lb1] at h
      have h' : PowerSeries.X ^ m * (scaleHom sg * (ua + ub)) = 0 := by
        linear_combination h
      have h'' := (mul_eq_zero.1 h').resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
      have := congrArg PowerSeries.constantCoeff h''
      rw [map_mul, map_add, la2, lb2, map_zero, ← two_mul] at this
      exact mul_ne_zero sg0 (mul_ne_zero two_ne_zero S0) this
    have h1 := change a aY aX
    have h2 := change b bY bX
    rw [eq] at h1
    exact mul_left_cancel₀ AK0 (add_left_cancel (h1.symm.trans h2))
  · intro h
    set Δ := (B a).det - (B b).det with hΔ
    have cross : σ Δ * A.det = σ A.det * Δ := by
      refine κi ?_
      have h1 := change a aY aX
      have h2 := change b bY bX
      have d : κf (σ A.det) = AK.det * δ := by
        rw [← detA', ← shiftA, ← RingHom.comp_apply, RingHom.map_det]
        rfl
      have d0 : κf A.det = AK.det := by
        rw [hAK, RingHom.map_det]
        rfl
      rw [map_mul, map_mul, d, d0, hΔ, map_sub, map_sub, map_sub, h1, h2, h]
      ring
    have irr : Irreducible (cellSchur D) := by
      rw [cellSchur_of_isConnectedSkew hD]
      exact irreducible_schur _ _
    -- the shift is not divisible by `s_D`
    have weight : MvPolynomial.IsWeightedHomogeneous lambdaWeight (cellSchur D) D.card :=
      T.isWeightedHomogeneous_cellSchur
    have ndvd : ¬cellSchur D ∣ σ (cellSchur D) := by
      intro hd
      obtain ⟨R, hR, e⟩ := T.exists_expansion hD
      have fixed : ∀ f ∈ MvPolynomial.supported ℚ (lettersBelow (span D)), σ f = f := by
        intro f hf
        rw [MvPolynomial.supported_eq_adjoin_X] at hf
        induction hf using Algebra.adjoin_induction with
        | mem x hx =>
          obtain ⟨k, hk, rfl⟩ := hx
          have : k.val ≠ N := by
            have : k.val < span D := hk
            omega
          rw [hσ, shiftHom, MvPolynomial.eval₂Hom_X', ite_eq_right this, add_zero]
        | algebraMap r => rw [MvPolynomial.algebraMap_eq, hσ, shiftHom, MvPolynomial.eval₂Hom_C]
        | add x y _ _ hx hy => rw [map_add, hx, hy]
        | mul x y _ _ hx hy => rw [map_mul, hx, hy]
      set U := MvPolynomial.C ((-1 : ℚ) ^ T.rows) * T.properDet with hU
      have diff : σ (cellSchur D) = cellSchur D + U := by
        have last : σ (MvPolynomial.X (lastLetter hD))
            = MvPolynomial.X (lastLetter hD) + 1 := by
          rw [hσ, shiftHom, MvPolynomial.eval₂Hom_X', ite_eq_left (show (lastLetter hD).val = N
            from hN), map_one]
        have cfix : σ (MvPolynomial.C ((-1 : ℚ) ^ T.rows)) = MvPolynomial.C ((-1) ^ T.rows) := by
          rw [hσ, shiftHom, MvPolynomial.eval₂Hom_C]
        rw [e, map_add, map_mul, map_mul, fixed R hR, fixed _ T.properDet_mem, last, cfix, hU]
        ring
      have U0 : U ≠ 0 := by
        rw [hU]
        refine mul_ne_zero ?_ T.properDet_ne_zero
        rw [Ne, MvPolynomial.C_eq_zero]
        exact pow_ne_zero _ (by norm_num)
      have sumx : ∑ i, T.x i = ∑ i, T.properX i + N := by
        rw [Fin.sum_univ_castSucc, T.x_last, hN]
        rfl
      have sumy : ∑ i, T.y i = ∑ i, T.properY i := by
        rw [Fin.sum_univ_succ, T.y_zero, zero_add]
        rfl
      have card := T.card_add
      rw [sumx, sumy] at card
      have wU : MvPolynomial.IsWeightedHomogeneous lambdaWeight U (D.card - N) := by
        have p : MvPolynomial.IsWeightedHomogeneous lambdaWeight T.properDet (D.card - N) := by
          have le : ∑ i, T.properY i ≤ ∑ i, T.properX i :=
            sum_le_sum fun i _ => T.properY_le i
          have h1 : N ≤ D.card := by omega
          refine det_jtMatrix_isWeightedHomogeneous (fun i => (T.properX i : ℤ))
            (fun i => (T.properY i : ℤ)) _ ?_
          rw [← Nat.cast_sum, ← Nat.cast_sum]
          omega
        have := (MvPolynomial.isWeightedHomogeneous_C lambdaWeight ((-1 : ℚ) ^ T.rows)).mul p
        rwa [zero_add] at this
      have le : ∑ i, T.properY i ≤ ∑ i, T.properX i := sum_le_sum fun i _ => T.properY_le i
      rw [diff] at hd
      exact not_dvd_of_weightedDegree_lt wU weight (by omega) U0 ((dvd_add_right dvd_rfl).1 hd)
    have dvd : cellSchur D ∣ Δ := by
      have : cellSchur D ∣ σ (cellSchur D) * Δ := by
        rw [← dA, ← cross, dA]
        exact dvd_mul_left _ _
      exact (irr.prime.dvd_or_dvd this).resolve_left ndvd
    obtain ⟨q, hq⟩ := dvd
    have wB : ∀ v : Fin (N + 1), v.val ∉ boundaryY D → v.val ∉ boundaryX D →
        MvPolynomial.IsWeightedHomogeneous lambdaWeight (B v).det D.card := by
      intro v vY vX
      obtain ⟨ε, d⟩ := dB v vY vX
      have nv := neut v vY vX
      obtain ⟨T'⟩ := nonempty_seats (isConnectedSkew_installed hD nv)
      have card : (installed D {v.val}).card = D.card := by
        have c1 := T'.card_add
        have c2 := T.card_add
        have sx : ∑ i, T'.x i = ∑ i, T.x i + v.val := by
          rw [← sum_image (f := fun k => k) T'.x_mono.injective.injOn,
            ← sum_image (f := fun k => k) T.x_mono.injective.injOn, T'.image_x, T.image_x]
          have e : boundaryX (installed D {v.val}) = insert v.val (boundaryX D) := by
            ext k
            rw [mem_boundaryX_installed hD nv, mem_singleton, mem_insert, or_comm]
          rw [e, sum_insert vX, add_comm]
        have sy : ∑ i, T'.y i = ∑ i, T.y i + v.val := by
          rw [← sum_image (f := fun k => k) T'.y_mono.injective.injOn,
            ← sum_image (f := fun k => k) T.y_mono.injective.injOn, T'.image_y, T.image_y]
          have e : boundaryY (installed D {v.val}) = insert v.val (boundaryY D) := by
            ext k
            rw [mem_boundaryY_installed hD nv, mem_singleton, mem_insert, or_comm]
          rw [e, sum_insert vY, add_comm]
        omega
      have w := T'.isWeightedHomogeneous_cellSchur
      rw [card] at w
      rw [d]
      have := (MvPolynomial.isWeightedHomogeneous_C lambdaWeight (((ε : ℤ) : ℚ))).mul w
      rwa [zero_add, map_intCast] at this
    have wΔ : MvPolynomial.IsWeightedHomogeneous lambdaWeight Δ D.card :=
      (MvPolynomial.weightedHomogeneousSubmodule ℚ lambdaWeight D.card).sub_mem
        (wB a aY aX) (wB b bY bX)
    have Δ0 : Δ = 0 := by
      by_contra ne
      have q0 : q ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hq
        exact ne hq
      have const : ∃ r : ℚ, q = MvPolynomial.C r :=
        eq_C_of_weight T.cellSchur_ne_zero weight (hq ▸ wΔ)
      obtain ⟨r, rfl⟩ := const
      obtain ⟨u0, l1, l2⟩ := lowA
      have h := congrArg scaleHom hq
      rw [hΔ, map_sub, la1, lb1, map_mul, ← dA, l1] at h
      have cr : scaleHom (MvPolynomial.C r) = PowerSeries.C (MvPolynomial.C r) := by
        rw [scaleHom, MvPolynomial.eval₂Hom_C]
        rfl
      rw [cr] at h
      have h' : PowerSeries.X ^ m * (scaleHom sg * (ua - ub - u0 * PowerSeries.C
          (MvPolynomial.C r))) = 0 := by
        linear_combination h
      have h'' := (mul_eq_zero.1 h').resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
      have := congrArg PowerSeries.constantCoeff h''
      rw [map_mul, map_sub, map_sub, map_mul, la2, lb2, l2, PowerSeries.constantCoeff_C,
        sub_self, zero_sub, map_zero] at this
      have r0 : (MvPolynomial.C r : Lambda) ≠ 0 := fun c => q0 c
      exact mul_ne_zero sg0 (neg_ne_zero.2 (mul_ne_zero S0 r0)) this
    have eq : (B a).det = (B b).det := sub_eq_zero.1 Δ0
    rw [da, db] at eq
    have key : cellSchur (installed D {a.val}) = cellSchur (installed D {b.val})
        ∨ cellSchur (installed D {a.val}) + cellSchur (installed D {b.val}) = 0 := by
      rcases Int.units_eq_one_or εa with rfl | rfl <;>
        rcases Int.units_eq_one_or εb with rfl | rfl <;>
        simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
          neg_mul, neg_inj] at eq
      · exact Or.inl eq
      · exact Or.inr (by rw [eq, neg_add_cancel])
      · exact Or.inr (by rw [← eq, add_neg_cancel])
      · exact Or.inl eq
    exact key.resolve_right (Plan.MarkFacts.cellSchur_add_cellSchur_ne_zero
      (isConnectedSkew_installed hD (neut a aY aX)).1
      (isConnectedSkew_installed hD (neut b bY bX)).1)

/-- **`VacancyTest` holds.** -/
theorem vacancyTest : VacancyTest := fun _ hD _ hN hN0 a b aY aX bY bX _ h =>
  (cellSchur_installed_eq_iff hD hN hN0 a b aY aX bY bX).2 h

/-- With the vacancy test proved, `eq:complementary-test` is **equivalent** to the transfer of
the test from `E` to `E + Y_+`. -/
theorem complementaryTest_iff_vacancyTransfer : ComplementaryTest ↔ VacancyTransfer := by
  refine ⟨fun h E N S Y j hs y hy test hD => ?_, complementaryTest_of vacancyTest⟩
  have eq := (h E N S Y j hs y hy).1 test
  have nK : Neutral E (level S Y 1) := neutral_level hs.span_eq hs.neutral Y 1
  have rv : j.rev.val = N - j.val := by rw [Fin.val_rev]; omega
  have hj : j.val ≤ N := Nat.lt_succ_iff.1 j.isLt
  obtain ⟨jY, jX⟩ := (hs.neutral j).1 hs.mem
  have jr : j.rev.val ∉ boundaryY E ∧ j.rev.val ∉ boundaryX E := by
    refine ⟨fun q => jX ?_, fun q => jY ?_⟩
    · rw [rv] at q
      exact (hs.symm _ hj).2 q
    · rw [rv] at q
      have := (hs.symm _ (Nat.sub_le N j.val)).1 q
      rwa [Nat.sub_sub_self hj] at this
  have out : ∀ v : Fin (N + 1), Y v = 0 → v.val ∉ level S Y 1 := by
    intro v h0 c
    obtain ⟨k, -, e1, e2⟩ := mem_level.1 c
    rw [Fin.ext e2, h0] at e1
    exact zero_ne_one e1
  have jout := out j hs.outside
  have rout := out j.rev (by rw [hs.odd, hs.outside, neg_zero])
  have vac : ∀ v : Fin (N + 1), v.val ∉ boundaryY E → v.val ∉ boundaryX E →
      v.val ∉ level S Y 1 →
      v.val ∉ boundaryY (installed E (level S Y 1))
        ∧ v.val ∉ boundaryX (installed E (level S Y 1)) := by
    intro v hY hX hK
    rw [mem_boundaryY_installed hs.conn nK, mem_boundaryX_installed hs.conn nK]
    exact ⟨not_or.2 ⟨hY, hK⟩, not_or.2 ⟨hX, hK⟩⟩
  have one : ∀ v : Fin (N + 1), v.val ∉ boundaryY E → v.val ∉ boundaryX E →
      v.val ∉ level S Y 1 → cellSchur (installed (installed E (level S Y 1)) {v.val})
        = cellSchur (installed E (insert v.val (level S Y 1))) := by
    intro v hY hX hK
    have hle : v.val ≤ span E := by have := v.isLt; have := hs.span_eq; omega
    have nC' : Neutral (installed E (level S Y 1)) {v.val} := by
      intro k hk
      rw [mem_singleton.1 hk]
      exact ⟨(span_installed hs.conn nK).symm ▸ hle, vac v hY hX hK⟩
    have nU : Neutral E (level S Y 1 ∪ {v.val}) := by
      intro k hk
      rcases mem_union.1 hk with hk | hk
      · exact nK k hk
      · rw [mem_singleton.1 hk]
        exact ⟨hle, hY, hX⟩
    rw [cellSchur_installed_installed hs.conn nK nC' nU, union_comm, ← insert_eq]
  obtain ⟨v1, v2⟩ := vac j jY jX jout
  obtain ⟨v3, v4⟩ := vac j.rev jr.1 jr.2 rout
  refine (cellSchur_installed_eq_iff hD ((span_installed hs.conn nK).trans hs.span_eq) hs.pos
    j j.rev v1 v2 v3 v4).1 ?_
  rw [one j jY jX jout, one j.rev jr.1 jr.2 rout]
  exact eq

end SkewExistenceAyb
