/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.PinnedTensor
import SkewRibbonTensor.FirstColumn.PrefixOps

/-!
# First-column prefix equivalence (`lem:prefix`, `eq:prefix-test`)

Formalizes `subsec:prefix` of `shields-2026-skew-ribbon-tensor.tex`:
- the negation ring automorphism `negGrid : GridRing →+* GridRing` sending `x_i ↦ -x_i`,
- identification of `sampleU m P` transported along `negGrid` with `prefixU (gridSeries m)
  (sampleMask m P)`,
- `lem_prefix` (`lem:prefix`, `eq:prefix-test`): vanishing of the first column `j = 0` of
  `pinnedMatrix` is equivalent to `prefixDiff (gridSeries m) P Q Pb Qb A B = 0`, proved via
  `lem_mixed`,
- `lem_prefix_of_inventory`: direct inventory form from `EntryEq` for `1 ≤ k < m` and
  `EqThroughThree`.
Sorry-free.
-/

open scoped Matrix

namespace SkewRibbonTensor.FirstColumn

open SkewRibbonTensor SkewRibbonCoarsenings Finset MvPolynomial

/-! ### Negation automorphism on `GridRing` -/

/-- Ring automorphism of `GridRing` negating every grid variable `x_i ↦ -x_i`. -/
noncomputable def negGrid : GridRing →+* GridRing :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => -MvPolynomial.X i)

@[simp]
theorem negGrid_X (i : ℕ) : negGrid (MvPolynomial.X i) = -MvPolynomial.X i :=
  MvPolynomial.eval₂Hom_X' MvPolynomial.C (fun j => -MvPolynomial.X j) i

@[simp]
theorem negGrid_C (q : ℚ) : negGrid (MvPolynomial.C q) = MvPolynomial.C q :=
  MvPolynomial.eval₂_C _ _ q

theorem negGrid_involutive : Function.Involutive negGrid := by
  intro p
  have h : negGrid.comp negGrid = RingHom.id GridRing := by
    refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
    · simp
    · simp
  exact RingHom.congr_fun h p

theorem negGrid_injective : Function.Injective negGrid :=
  negGrid_involutive.injective

/-! ### Transport of `sampleH`, `sampleX`, and `sampleU` along `negGrid` -/

/-- Sample mask `C : Fin m → GridRing` with `C 0 = 1` and `C i = cutBit P i` for `0 < i < m`. -/
noncomputable def sampleMask (m : ℕ) (P : Finset ℕ) : Fin m → GridRing :=
  fun i => if i.val = 0 then 1 else (cutBit P i.val : GridRing)

theorem sampleMask_zero {m : ℕ} (P : Finset ℕ) (hm : 0 < m) :
    sampleMask m P ⟨0, hm⟩ = 1 := by
  simp [sampleMask]

theorem sampleMask_pos {m : ℕ} (P : Finset ℕ) {i : Fin m} (hi : 0 < i.val) :
    sampleMask m P i = (cutBit P i.val : GridRing) := by
  simp [sampleMask, hi.ne']

private lemma map_trunc_sub {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f g : Trunc m R) :
    (fun i => φ ((f - g) i)) = (fun i => φ (f i)) - (fun i => φ (g i)) :=
  funext fun i => map_sub φ (f i) (g i)

private lemma map_coordN {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {U V : Trunc m R} (hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV0 : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1)
    (C : Fin m → R) :
    (coordN U V C).map φ = coordN (fun i => φ (U i)) (fun i => φ (V i)) (fun i => φ (C i)) := by
  rw [coordN, Matrix.map_add φ (map_add φ), Matrix.map_mul, Matrix.map_mul,
    PrefixTransport.map_mulMat, PrefixTransport.map_mulMat,
    PrefixTransport.map_tInv φ hU0, PrefixTransport.map_tInv φ hV0,
    Matrix.diagonal_map (f := φ) (d := C) (map_zero φ),
    Matrix.diagonal_map (f := φ) (d := fun i => 1 - C i) (map_zero φ),
    show (fun i => φ (1 - C i)) = (fun i => 1 - φ (C i)) by funext i; simp, coordN]

private lemma map_projPi {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {U V : Trunc m R} (hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV0 : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1)
    (C : Fin m → R) :
    (projPi U V C).map φ = projPi (fun i => φ (U i)) (fun i => φ (V i)) (fun i => φ (C i)) := by
  rw [projPi, Matrix.map_mul, Matrix.map_mul, PrefixTransport.map_mulMat,
    PrefixTransport.map_tInv φ hU0, Matrix.diagonal_map (f := φ) (d := C) (map_zero φ),
    PrefixTransport.map_invUnitri φ (isUnitri_coordN U V C), map_coordN φ hU0 hV0 C, projPi]

private lemma map_matT {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {U V : Trunc m R} (hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV0 : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1)
    (R' : Trunc m R) (C : Fin m → R) :
    (matT U V R' C).map φ =
      matT (fun i => φ (U i)) (fun i => φ (V i)) (fun i => φ (R' i)) (fun i => φ (C i)) := by
  rw [matT, comm, Matrix.map_sub φ (map_sub φ), Matrix.map_mul, Matrix.map_mul,
    map_projPi φ hU0 hV0 C, PrefixTransport.map_mulMat, matT, comm]

theorem negGrid_sampleH (m : ℕ) :
    (fun i => negGrid (sampleH m i)) = tOne - gridSeries m := by
  ext i
  by_cases hi : i.val = 0
  · simp [sampleH, tOne, gridSeries, hi]
  · simp [sampleH, tOne, gridSeries, hi]

theorem negGrid_sampleX (m : ℕ) :
    (fun i => negGrid (sampleX m i)) = tInv (tOne - gridSeries m) 1 := by
  rw [sampleX, PrefixTransport.map_tInv negGrid sampleH_zero, negGrid_sampleH]

theorem negGrid_sampleU (m : ℕ) (P : Finset ℕ) :
    (fun i => negGrid (sampleU m P i)) = prefixU (gridSeries m) (sampleMask m P) := by
  set y := gridSeries m
  set Pmask := sampleMask m P
  have hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0 := fun hm => by simp [y, gridSeries]
  have hrec : prefixU y Pmask =
      Matrix.diagonal Pmask *ᵥ tOne + Matrix.diagonal Pmask *ᵥ (mulMat y *ᵥ prefixU y Pmask) := by
    have h1 := congrArg (· *ᵥ tOne) (opD_recurrence hy0 Pmask)
    rw [← Matrix.mulVec_mulVec] at h1
    change (1 - Matrix.diagonal Pmask * mulMat y) *ᵥ prefixU y Pmask =
      Matrix.diagonal Pmask *ᵥ tOne at h1
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, sub_eq_iff_eq_add] at h1
    simpa only [add_comm] using h1
  have hmain : ∀ k (hk : k < m),
      negGrid (sampleU m P ⟨k, hk⟩) = prefixU y Pmask ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [sampleU_zero P hk, map_one, prefixU_zero hy0 Pmask (sampleMask_zero P hk)]
      · have hU := congrFun hrec ⟨k, hk⟩
        simp only [Pi.add_apply, Matrix.mulVec_diagonal, tOne, hk0.ne',
          ite_false, mul_zero, zero_add] at hU
        rw [hU, mulMat_mulVec, tMul]
        by_cases hkP : k ∈ P
        · have hPm : Pmask ⟨k, hk⟩ = 1 := by
            change sampleMask m P ⟨k, hk⟩ = 1
            rw [sampleMask_pos P (i := ⟨k, hk⟩) hk0, cutBit, ite_eq_left hkP, Int.cast_one]
          rw [hPm, one_mul]
          dsimp only [sampleU]
          rw [uSeries_of_mem (fun l => MvPolynomial.X l) hk0 hkP, map_neg, map_sum,
            ← Finset.sum_neg_distrib]
          have hsum_lhs :
              (∑ l ∈ Finset.Ioc 0 k, -negGrid (MvPolynomial.X l *
                uSeries (fun l => MvPolynomial.X l) P (k - l))) =
              ∑ l ∈ Finset.Ioc 0 k, MvPolynomial.X l * negGrid (sampleU m P ⟨k - l, by omega⟩) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [map_mul, negGrid_X, neg_mul, neg_neg]
            rfl
          rw [hsum_lhs]
          have hsum_rhs :
              (∑ j : Fin m,
                if h : j.val ≤ k then y ⟨k - j.val, by omega⟩ * prefixU y Pmask j else 0) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k),
                MvPolynomial.X (k - j.val) * negGrid (sampleU m P j) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hjk : j.val < k
            · have hle : j.val ≤ k := hjk.le
              rw [ite_eq_left hjk, dite_eq_left hle]
              have hy : y ⟨k - j.val, by omega⟩ = MvPolynomial.X (k - j.val) := by
                simp [y, gridSeries, show k - j.val ≠ 0 by omega]
              rw [hy, ih j.val hjk j.isLt]
            · rw [ite_eq_right hjk]
              by_cases hle : j.val ≤ k
              · have hjk_eq : j.val = k := by omega
                rw [dite_eq_left hle]
                simp [y, gridSeries, hjk_eq]
              · exact dite_eq_right hle
          rw [hsum_rhs]
          refine Finset.sum_bij (fun l hl => ⟨k - l, by omega⟩) ?_ ?_ ?_ ?_
          · intro l hl
            have hlIoc := Finset.mem_Ioc.mp hl
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · intro l₁ hl₁ l₂ hl₂ heq
            have h1 := Finset.mem_Ioc.mp hl₁
            have h2 := Finset.mem_Ioc.mp hl₂
            have hval := congrArg Fin.val heq
            dsimp only at hval
            omega
          · intro j hj
            have hjk := (Finset.mem_filter.mp hj).2
            exact ⟨k - j.val, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩,
              Fin.ext (by dsimp only; omega)⟩
          · intro l hl
            have hle := (Finset.mem_Ioc.mp hl).2
            change (MvPolynomial.X l : GridRing) * _ = MvPolynomial.X (k - (k - l)) * _
            rw [Nat.sub_sub_self hle]
        · have hPm : Pmask ⟨k, hk⟩ = 0 := by
            change sampleMask m P ⟨k, hk⟩ = 0
            rw [sampleMask_pos P (i := ⟨k, hk⟩) hk0, cutBit, ite_eq_right hkP, Int.cast_zero]
          rw [hPm, zero_mul]
          dsimp only [sampleU]
          rw [uSeries_of_notMem (fun l => MvPolynomial.X l) hk0 hkP, map_zero]
  funext ⟨k, hk⟩
  exact hmain k hk

/-! ### Prefix matrix identity over a commutative ring -/

section MatrixBridge

variable {m : ℕ} {A : Type*} [CommRing A]

private lemma projPi_mul_opX {y : Trunc m A} (hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0)
    {P : Fin m → A} (hP0 : ∀ hm : 0 < m, P ⟨0, hm⟩ = 1)
    {C : Fin m → A} (hC : ∀ i, C i * C i = C i) :
    let U := prefixU y P
    let V := tMul (tOne - y) U
    projPi U V C * opX y = mulMat (tInv U 1) * opD y C * mulMat U := by
  intro U V
  have hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1 := fun hm => prefixU_zero hy0 P (hP0 hm)
  have hV0 : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1 := fun hm => by
    rw [show V = tMul (tOne - y) U from rfl, tMul_zero_apply hm]
    simp [tOne, hy0 hm, hU0 hm]
  have hL_eq : matL U V C = (1 - Matrix.diagonal C * mulMat y) * mulMat U := by
    rw [matL, show mulMat V = (1 - mulMat y) * mulMat U by
      rw [show V = tMul (tOne - y) U from rfl, ← mulMat_mul, mulMat_sub, mulMat_one]]
    rw [← Matrix.mul_assoc, ← add_mul, Matrix.mul_sub, Matrix.mul_one]
    have hdiag : Matrix.diagonal C + Matrix.diagonal (fun i => 1 - C i) = 1 := by
      ext i j
      rw [Matrix.add_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [show Matrix.diagonal C - Matrix.diagonal C * mulMat y + Matrix.diagonal (fun i => 1 - C i) =
      (Matrix.diagonal C + Matrix.diagonal (fun i => 1 - C i)) - Matrix.diagonal C * mulMat y by
      abel, hdiag]
  have hLinv : invUnitri (matL U V C) =
      mulMat (tInv U 1) * invUnitri (1 - Matrix.diagonal C * mulMat y) := by
    symm
    refine invUnitri_unique (isUnitri_matL U V C hU0 hV0) ?_
    let K := 1 - Matrix.diagonal C * mulMat y
    rw [hL_eq]
    change (K * mulMat U) * (mulMat (tInv U 1) * invUnitri K) = 1
    calc
      _ = K * (mulMat U * mulMat (tInv U 1)) * invUnitri K := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [mulMat_mul_tInv U 1 (fun hm => by rw [hU0 hm, mul_one]), Matrix.mul_one,
          mul_invUnitri (isUnitri_one_sub_diag_mulMat hy0 C)]
  rw [← invUnitri_matL_mul_diag_mul_V U V C hU0 hV0 hC, hLinv,
    show mulMat V = (1 - mulMat y) * mulMat U by
      rw [show V = tMul (tOne - y) U from rfl, ← mulMat_mul, mulMat_sub, mulMat_one]]
  have hX : (1 - mulMat y) * opX y = 1 := by
    have hH : 1 - mulMat y = mulMat (tOne - y) := by rw [mulMat_sub, mulMat_one]
    rw [hH, opX_eq_mulMat_tInv hy0]
    exact mulMat_mul_tInv (tOne - y) 1 (fun hm => by simp [tOne, hy0 hm])
  have hUX : mulMat U * opX y = opX y * mulMat U := by
    rw [opX_eq_mulMat_tInv hy0, mulMat_comm]
  calc mulMat (tInv U 1) * invUnitri (1 - Matrix.diagonal C * mulMat y) * Matrix.diagonal C *
        ((1 - mulMat y) * mulMat U) * opX y
      = mulMat (tInv U 1) * opD y C * (1 - mulMat y) * (mulMat U * opX y) := by
        rw [opD]; simp only [Matrix.mul_assoc]
    _ = mulMat (tInv U 1) * opD y C * ((1 - mulMat y) * opX y) * mulMat U := by
        rw [hUX]; simp only [Matrix.mul_assoc]
    _ = mulMat (tInv U 1) * opD y C * mulMat U := by rw [hX, Matrix.mul_one]

private lemma matT_mul_opX {y : Trunc m A} (hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0)
    {P : Fin m → A} (hP0 : ∀ hm : 0 < m, P ⟨0, hm⟩ = 1)
    {C : Fin m → A} (hC : ∀ i, C i * C i = C i) (R : Trunc m A) :
    let U := prefixU y P
    let V := tMul (tOne - y) U
    let D := mulMat (tInv U 1) * opD y C * mulMat U
    matT U V R C * opX y = D * mulMat R - mulMat R * D := by
  intro U V D
  have hRX : mulMat R * opX y = opX y * mulMat R := by
    rw [opX_eq_mulMat_tInv hy0, mulMat_comm]
  rw [matT, comm, Matrix.sub_mul, Matrix.mul_assoc, hRX, ← Matrix.mul_assoc,
    Matrix.mul_assoc (mulMat R), projPi_mul_opX hy0 hP0 hC]

private lemma conj_mul_R_sub_R_mul_conj {y : Trunc m A}
    {P Q : Fin m → A} (hP0 : ∀ hm : 0 < m, P ⟨0, hm⟩ = 1)
    (hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0)
    (hQ0 : ∀ hm : 0 < m, Q ⟨0, hm⟩ = 1)
    (M : Matrix (Fin m) (Fin m) A) :
    let U := prefixU y P
    let UQ := prefixU y Q
    let R := tMul UQ (tInv U 1)
    ((mulMat (tInv U 1) * M * mulMat U) * mulMat R -
        mulMat R * (mulMat (tInv U 1) * M * mulMat U)) *ᵥ tOne =
      mulMat R *ᵥ (tMul (M *ᵥ UQ) (tInv UQ 1) - tMul (M *ᵥ U) (tInv U 1)) := by
  intro U UQ R
  have hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1 := fun hm => prefixU_zero hy0 P (hP0 hm)
  have hUQ0 : ∀ hm : 0 < m, UQ ⟨0, hm⟩ = 1 := fun hm => prefixU_zero hy0 Q (hQ0 hm)
  have hUQ_eq : tMul R U = UQ := by
    rw [show R = tMul UQ (tInv U 1) from rfl, tMul_assoc,
      tInv_tMul U 1 (fun hm => by rw [hU0 hm, mul_one]), tMul_one]
  have hinv_eq : mulMat R * mulMat (tInv UQ 1) = mulMat (tInv U 1) := by
    rw [mulMat_mul, show R = tMul UQ (tInv U 1) from rfl, tMul_comm UQ (tInv U 1),
      tMul_assoc, tMul_tInv UQ 1 (fun hm => by rw [hUQ0 hm, mul_one]), tMul_one]
  have h1 : (mulMat (tInv U 1) * M * mulMat U * mulMat R) *ᵥ tOne =
      mulMat R *ᵥ tMul (M *ᵥ UQ) (tInv UQ 1) := by
    calc
      _ = mulMat (tInv U 1) *ᵥ (M *ᵥ UQ) := by
        simp only [← Matrix.mulVec_mulVec, mulMat_mulVec, tMul_one]
        rw [tMul_comm U R, hUQ_eq]
      _ = _ := by
        rw [← hinv_eq, ← Matrix.mulVec_mulVec, mulMat_mulVec (tInv UQ 1) (M *ᵥ UQ),
          tMul_comm (tInv UQ 1)]
  have h2 : (mulMat R * (mulMat (tInv U 1) * M * mulMat U)) *ᵥ tOne =
      mulMat R *ᵥ tMul (M *ᵥ U) (tInv U 1) := by
    simp only [← Matrix.mulVec_mulVec, mulMat_mulVec, tMul_one]
    rw [tMul_comm (tInv U 1)]
  rw [Matrix.sub_mulVec, h1, h2, Matrix.mulVec_sub]

private lemma lem_mixed_collapse {y : Trunc m A} (hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0)
    {P Q Pb Qb Cu Cbu Cr Cbr : Fin m → A}
    (hP0 : ∀ hm : 0 < m, P ⟨0, hm⟩ = 1) (hQ0 : ∀ hm : 0 < m, Q ⟨0, hm⟩ = 1)
    (hPb0 : ∀ hm : 0 < m, Pb ⟨0, hm⟩ = 1) (hQb0 : ∀ hm : 0 < m, Qb ⟨0, hm⟩ = 1)
    (hCu : ∀ i, Cu i * Cu i = Cu i) (hCbu : ∀ i, Cbu i * Cbu i = Cbu i)
    (hCr : ∀ i, Cr i * Cr i = Cr i) (hCbr : ∀ i, Cbr i * Cbr i = Cbr i)
    (hR_eq : tMul (prefixU y Q) (tInv (prefixU y P) 1) =
      tMul (prefixU y Qb) (tInv (prefixU y Pb) 1)) :
    let U := prefixU y P; let V := tMul (tOne - y) U
    let Ub := prefixU y Pb; let Vb := tMul (tOne - y) Ub
    let UQ := prefixU y Q; let UQb := prefixU y Qb
    let R := tMul UQ (tInv U 1); let X := tInv (tOne - y) 1
    let Tu := matT U V R Cu; let Tbu := matT Ub Vb R Cbu
    let Tr := matT U V R Cr; let Tbr := matT Ub Vb R Cbr
    let Piu := projPi U V Cu; let Pibu := projPi Ub Vb Cbu
    let Pir := projPi U V Cr; let Pibr := projPi Ub Vb Cbr
    let Theta := Tr *ᵥ tMul X ((1 + Piu) *ᵥ X) - (1 - Pir) *ᵥ tMul X (Tu *ᵥ X)
    let Thetab := Tbr *ᵥ tMul X (Pibu *ᵥ X) + Pibr *ᵥ tMul X (Tbu *ᵥ X)
    Theta - Thetab + tMul X ((Tu - Tbu) *ᵥ X) =
      tMul R (
        (tMul (opPhi y Cu Cr *ᵥ UQ) (tInv UQ 1) - tMul (opPhi y Cu Cr *ᵥ U) (tInv U 1)) -
        (tMul (opPsi y Cbu Cbr *ᵥ UQb) (tInv UQb 1) -
          tMul (opPsi y Cbu Cbr *ᵥ Ub) (tInv Ub 1))) := by
  intro U V Ub Vb UQ UQb R X Tu Tbu Tr Tbr Piu Pibu Pir Pibr Theta Thetab
  have hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1 := fun hm => prefixU_zero hy0 P (hP0 hm)
  have hUb0 : ∀ hm : 0 < m, Ub ⟨0, hm⟩ = 1 := fun hm => prefixU_zero hy0 Pb (hPb0 hm)
  have hX_vec : X = opX y *ᵥ tOne := by
    rw [opX_eq_mulMat_tInv hy0, mulMat_mulVec, tMul_one]
  have hMX : ∀ v : Trunc m A, tMul X v = opX y *ᵥ v := fun v => by
    rw [opX_eq_mulMat_tInv hy0, mulMat_mulVec]
  have hRX : mulMat R * opX y = opX y * mulMat R := by
    rw [opX_eq_mulMat_tInv hy0, mulMat_comm]
  have hUX : mulMat U * opX y = opX y * mulMat U := by
    rw [opX_eq_mulMat_tInv hy0, mulMat_comm]
  have hUbX : mulMat Ub * opX y = opX y * mulMat Ub := by
    rw [opX_eq_mulMat_tInv hy0, mulMat_comm]
  have hUinv : mulMat U * mulMat (tInv U 1) = 1 :=
    mulMat_mul_tInv U 1 (fun hm => by rw [hU0 hm, mul_one])
  have hUbinv : mulMat Ub * mulMat (tInv Ub 1) = 1 :=
    mulMat_mul_tInv Ub 1 (fun hm => by rw [hUb0 hm, mul_one])
  set Du := mulMat (tInv U 1) * opD y Cu * mulMat U
  set Dr := mulMat (tInv U 1) * opD y Cr * mulMat U
  set Dbu := mulMat (tInv Ub 1) * opD y Cbu * mulMat Ub
  set Dbr := mulMat (tInv Ub 1) * opD y Cbr * mulMat Ub
  have hPiuX : Piu * opX y = Du := projPi_mul_opX hy0 hP0 hCu
  have hPirX : Pir * opX y = Dr := projPi_mul_opX hy0 hP0 hCr
  have hPibuX : Pibu * opX y = Dbu := projPi_mul_opX hy0 hPb0 hCbu
  have hPibrX : Pibr * opX y = Dbr := projPi_mul_opX hy0 hPb0 hCbr
  have hTuX : Tu * opX y = Du * mulMat R - mulMat R * Du := matT_mul_opX hy0 hP0 hCu R
  have hTrX : Tr * opX y = Dr * mulMat R - mulMat R * Dr := matT_mul_opX hy0 hP0 hCr R
  have hTbuX : Tbu * opX y = Dbu * mulMat R - mulMat R * Dbu := matT_mul_opX hy0 hPb0 hCbu R
  have hTbrX : Tbr * opX y = Dbr * mulMat R - mulMat R * Dbr := matT_mul_opX hy0 hPb0 hCbr R
  have hTheta_part : Theta + tMul X (Tu *ᵥ X) =
      ((mulMat (tInv U 1) * opPhi y Cu Cr * mulMat U) * mulMat R -
        mulMat R * (mulMat (tInv U 1) * opPhi y Cu Cr * mulMat U)) *ᵥ tOne := by
    have h1 : Theta + tMul X (Tu *ᵥ X) =
        (Tr * opX y * (opX y + Piu * opX y) + (Pir * opX y) * (Tu * opX y)) *ᵥ tOne := by
      simp only [Theta, hMX]
      simp only [hX_vec, Matrix.mulVec_mulVec, Matrix.add_mul, Matrix.one_mul]
      rw [← Matrix.sub_mulVec, ← Matrix.add_mulVec]
      apply congrArg (· *ᵥ tOne)
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      abel
    rw [h1, hTrX, hPiuX, hPirX, hTuX]
    have hPhi_eq : Dr * (opX y + Du) = mulMat (tInv U 1) * opPhi y Cu Cr * mulMat U := by
      rw [opPhi]
      calc Dr * (opX y + Du)
          = mulMat (tInv U 1) * opD y Cr * (mulMat U * opX y +
              (mulMat U * mulMat (tInv U 1)) * opD y Cu * mulMat U) := by
            simp only [Dr, Du, mul_add, Matrix.mul_assoc]
        _ = mulMat (tInv U 1) * opD y Cr * (opX y * mulMat U + opD y Cu * mulMat U) := by
            rw [hUX, hUinv, Matrix.one_mul]
        _ = mulMat (tInv U 1) * opD y Cr * (opX y + opD y Cu) * mulMat U := by
            rw [← add_mul]; simp only [Matrix.mul_assoc]
        _ = mulMat (tInv U 1) * (opD y Cr * (opX y + opD y Cu)) * mulMat U := by
            simp only [Matrix.mul_assoc]
    rw [← hPhi_eq]
    congr 1
    calc (Dr * mulMat R - mulMat R * Dr) * (opX y + Du) + Dr * (Du * mulMat R - mulMat R * Du)
        = Dr * (mulMat R * opX y) + Dr * mulMat R * Du - mulMat R * Dr * (opX y + Du) +
            Dr * Du * mulMat R - Dr * mulMat R * Du := by
          simp only [mul_add, mul_sub, sub_mul, Matrix.mul_assoc]; abel
      _ = Dr * (opX y * mulMat R) - mulMat R * (Dr * (opX y + Du)) + Dr * Du * mulMat R := by
          rw [hRX]; simp only [Matrix.mul_assoc]; abel
      _ = Dr * (opX y + Du) * mulMat R - mulMat R * (Dr * (opX y + Du)) := by
          simp only [mul_add, add_mul, Matrix.mul_assoc]; abel
  have hThetab_part : Thetab + tMul X (Tbu *ᵥ X) =
      ((mulMat (tInv Ub 1) * opPsi y Cbu Cbr * mulMat Ub) * mulMat R -
        mulMat R * (mulMat (tInv Ub 1) * opPsi y Cbu Cbr * mulMat Ub)) *ᵥ tOne := by
    have h1 : Thetab + tMul X (Tbu *ᵥ X) =
        (Tbr * opX y * (Pibu * opX y) + (opX y + Pibr * opX y) * (Tbu * opX y)) *ᵥ tOne := by
      simp only [Thetab, hMX]
      simp only [hX_vec, Matrix.mulVec_mulVec]
      rw [← Matrix.add_mulVec, ← Matrix.add_mulVec]
      apply congrArg (· *ᵥ tOne)
      simp only [Matrix.add_mul, Matrix.mul_assoc]
      abel
    rw [h1, hTbrX, hPibuX, hPibrX, hTbuX]
    have hPsi_eq : (opX y + Dbr) * Dbu = mulMat (tInv Ub 1) * opPsi y Cbu Cbr * mulMat Ub := by
      rw [opPsi]
      calc (opX y + Dbr) * Dbu
          = (opX y * mulMat (tInv Ub 1) + mulMat (tInv Ub 1) * opD y Cbr *
              (mulMat Ub * mulMat (tInv Ub 1))) * opD y Cbu * mulMat Ub := by
            simp only [Dbr, Dbu, add_mul, Matrix.mul_assoc]
        _ = (mulMat (tInv Ub 1) * opX y + mulMat (tInv Ub 1) * opD y Cbr) *
              opD y Cbu * mulMat Ub := by
            have hinvX : opX y * mulMat (tInv Ub 1) = mulMat (tInv Ub 1) * opX y := by
              rw [opX_eq_mulMat_tInv hy0, mulMat_comm]
            rw [hinvX, hUbinv, Matrix.mul_one]
        _ = mulMat (tInv Ub 1) * ((opX y + opD y Cbr) * opD y Cbu) * mulMat Ub := by
            rw [← mul_add]; simp only [Matrix.mul_assoc]
    rw [← hPsi_eq]
    congr 1
    calc (Dbr * mulMat R - mulMat R * Dbr) * Dbu +
          (opX y + Dbr) * (Dbu * mulMat R - mulMat R * Dbu)
        = (opX y * Dbu * mulMat R - (opX y * mulMat R) * Dbu) +
            (Dbr * Dbu * mulMat R - mulMat R * Dbr * Dbu) := by
          simp only [add_mul, mul_sub, sub_mul, Matrix.mul_assoc]; abel
      _ = (opX y + Dbr) * Dbu * mulMat R - mulMat R * ((opX y + Dbr) * Dbu) := by
          rw [← hRX]; simp only [mul_add, add_mul, Matrix.mul_assoc]; abel
  have hcombine : Theta - Thetab + tMul X ((Tu - Tbu) *ᵥ X) =
      (Theta + tMul X (Tu *ᵥ X)) - (Thetab + tMul X (Tbu *ᵥ X)) := by
    rw [Matrix.sub_mulVec, tMul_sub]; abel
  rw [hcombine, hTheta_part, hThetab_part,
    conj_mul_R_sub_R_mul_conj hP0 hy0 hQ0 (opPhi y Cu Cr),
    show R = tMul UQb (tInv Ub 1) from hR_eq,
    conj_mul_R_sub_R_mul_conj hPb0 hy0 hQb0 (opPsi y Cbu Cbr),
    ← hR_eq]
  simp only [mulMat_mulVec, ← tMul_sub]
  rfl

private lemma opD_zero (y : Trunc m A) : opD y (fun _ => 0) = 0 := by
  rw [opD, Matrix.diagonal_zero, Matrix.mul_zero]

private lemma opD_one (y : Trunc m A) : opD y (fun _ => 1) = opX y := by
  rw [opD, opX]
  simp

private lemma opPhi_one (y : Trunc m A) (B : Fin m → A) :
    opPhi y (fun _ => 1) B = opPhi y 0 B + opPhi y 0 B := by
  rw [opPhi, opPhi, opD_one, show (0 : Fin m → A) = fun _ => 0 from rfl, opD_zero,
    add_zero, mul_add]

private lemma opPsi_zero (y : Trunc m A) (B : Fin m → A) :
    opPsi y 0 B = 0 := by
  rw [opPsi, show (0 : Fin m → A) = fun _ => 0 from rfl, opD_zero, Matrix.mul_zero]

end MatrixBridge

/-! ### Orientation mask helpers and `lem:prefix` (`eq:prefix-test`) -/

private lemma sub_eq_rev_idx {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hid : i < d) (ℓ : Fin m) :
    N - (i + d * ℓ.val) = (d - i) + d * (m - 1 - ℓ.val) ∧ i + d * ℓ.val < N := by
  have hm1 : 1 ≤ m := by have := hprof.three_m; omega
  have h1 : d * (ℓ.val + 1) ≤ d * m := Nat.mul_le_mul_left d ℓ.isLt
  have h2 : d * (ℓ.val + 1) = d * ℓ.val + d := Nat.mul_succ d ℓ.val
  have hlt : i + d * ℓ.val < N := by rw [hprof.N_eq]; omega
  have hsub : N - (i + d * ℓ.val) = (d - i) + d * (m - 1 - ℓ.val) := by
    rw [hprof.N_eq]
    have hm_eq : d * m = d + d * (m - 1) := by
      calc d * m = d * (1 + (m - 1)) := by congr 1; omega
        _ = d + d * (m - 1) := by ring
    have hdl : d * (m - 1 - ℓ.val) + d * ℓ.val = d * (m - 1) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  exact ⟨hsub, hlt⟩

private lemma mem_revCuts_iff {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hid : i < d) (ℓ : Fin m)
    {S : Finset ℕ} (hS : IsCutSet N S) :
    (i + d * ℓ.val ∈ revCuts N S) ↔ ((d - i) + d * (m - 1 - ℓ.val) ∈ S) := by
  have ⟨hsub, hlt⟩ := sub_eq_rev_idx hprof hid ℓ
  simp only [revCuts, Finset.mem_image]
  exact ⟨fun ⟨x, hxS, hxi⟩ => by
      have := Finset.mem_Ioo.mp (hS hxS)
      rwa [show (d - i) + d * (m - 1 - ℓ.val) = x by omega],
    fun hmem => ⟨_, hmem, by omega⟩⟩

private lemma colMask_apply {d m : ℕ} (S : Finset ℕ) (i : ℕ) (ℓ : Fin m) :
    colMask d m S i ℓ = (colBit d S i ℓ.val : GridRing) := by
  by_cases h : i + d * ℓ.val ∈ S <;> simp [colMask, colBit, cutBit, h]

private lemma colBit_revCuts {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hid : i < d)
    (ℓ : Fin m) {S : Finset ℕ} (hS : IsCutSet N S) :
    colBit d (revCuts N S) i ℓ.val = colBit d S (d - i) (m - 1 - ℓ.val) := by
  simp only [colBit, cutBit, mem_revCuts_iff hprof hid ℓ hS]

private lemma colBit_rev_comparison {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hi0 : 0 < i) (hid : i < d) (ℓ : Fin m) :
    colBit d F i ℓ.val - colBit d (revCuts N G') i ℓ.val = γ (i : ZMod d) := by
  rw [colBit_revCuts hprof hid ℓ hprof.hG',
    ← hprof.colBit_eq (by omega : 0 < d - i) (by omega : d - i < d)
      (by have := ℓ.isLt; omega : m - 1 - ℓ.val < m)]
  exact hprof.colBit_rev hi0 hid ℓ.isLt

private lemma colMask_neutral_eq {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hi0 : 0 < i) (hid : i < d)
    (hγi : γ (i : ZMod d) = 0) :
    colMask d m F i = colMask d m (revCuts N G') i := by
  funext ℓ
  have hrev := colBit_rev_comparison hprof hi0 hid ℓ
  rw [hγi, sub_eq_zero] at hrev
  simp only [colMask_apply, hrev]

private lemma colMask_active_orient {N d m p u v r : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hchoice : IsTripleChoice d γ u v r)
    (huv_act : γ (u : ZMod d) = γ (v : ZMod d)) :
    colMask d m (orientFirst N d v γ F G').1 u = (fun _ => 1) ∧
    colMask d m (orientSecond N d v γ F G').1 u = (fun _ => 0) := by
  have hud : u < d := by have := hchoice.2.2.1; have := hchoice.2.2.2.1; omega
  rcases hprof.γ_vals (v : ZMod d) with hv | hv | hv
  · have hne : γ (v : ZMod d) ≠ 1 := by omega
    simp only [orientFirst, orientSecond, hne, ite_false]
    constructor <;> funext ℓ
    · have hrev := colBit_rev_comparison hprof hchoice.1 hud ℓ
      have hf := (hprof.active_colBit hchoice.1 hud ℓ.isLt).2 (huv_act.trans hv)
      have hb : colBit d (revCuts N G') u ℓ.val = 1 := by omega
      rw [colMask_apply, hb, Int.cast_one]
    · rw [colMask_apply, (hprof.active_colBit hchoice.1 hud ℓ.isLt).2 (huv_act.trans hv),
        Int.cast_zero]
  · exact (hchoice.2.2.2.2.1 hv).elim
  · simp only [orientFirst, orientSecond, hv, ite_true]
    constructor <;> funext ℓ
    · rw [colMask_apply, (hprof.active_colBit hchoice.1 hud ℓ.isLt).1 (huv_act.trans hv),
        Int.cast_one]
    · have hrev := colBit_rev_comparison hprof hchoice.1 hud ℓ
      have hf := (hprof.active_colBit hchoice.1 hud ℓ.isLt).1 (huv_act.trans hv)
      have hb : colBit d (revCuts N G') u ℓ.val = 0 := by omega
      rw [colMask_apply, hb, Int.cast_zero]

private lemma orient_R_eq {N d m p v : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G') :
    let P := sampleCuts d m (orientFirst N d v γ F G').1
    let Q := sampleCuts d m (orientFirst N d v γ F G').2
    let Pb := sampleCuts d m (orientSecond N d v γ F G').1
    let Qb := sampleCuts d m (orientSecond N d v γ F G').2
    sampleR m Pb Qb = sampleR m P Q := by
  have hd : 0 < d := by have := hprof.three_d; omega
  have hm : 0 < m := by have := hprof.three_m; omega
  have hrev := sampleR_eq_rev hd hm hprof.N_eq hprof.hF hprof.hG' hall
  by_cases h1 : γ (v : ZMod d) = 1
  · simp only [orientFirst, orientSecond, h1, ite_true,
      sampleCuts_revCuts hprof.N_eq hprof.hG', sampleCuts_revCuts hprof.N_eq hprof.hF]
    exact hrev.symm
  · simp only [orientFirst, orientSecond, h1, ite_false,
      sampleCuts_revCuts hprof.N_eq hprof.hG', sampleCuts_revCuts hprof.N_eq hprof.hF]
    exact hrev

private lemma colMask_idem (d m : ℕ) (S : Finset ℕ) (i : ℕ) (ℓ : Fin m) :
    colMask d m S i ℓ * colMask d m S i ℓ = colMask d m S i ℓ := by
  unfold colMask; split_ifs <;> simp

private lemma negGrid_colMask (d m : ℕ) (S : Finset ℕ) (i : ℕ) (ℓ : Fin m) :
    negGrid (colMask d m S i ℓ) = colMask d m S i ℓ := by
  unfold colMask; split_ifs <;> simp

private lemma tMul_unit_eq_zero_iff {m : ℕ} {A : Type*} [CommRing A]
    {u v : Trunc m A} (hu0 : ∀ hm : 0 < m, u ⟨0, hm⟩ = 1) :
    tMul u v = 0 ↔ v = 0 := by
  constructor
  · intro h
    calc v = tMul tOne v := by rw [tMul_comm, tMul_one]
      _ = tMul (tMul (tInv u 1) u) v := by
        rw [tInv_tMul u 1 (fun hm => by rw [hu0 hm, mul_one])]
      _ = tMul (tInv u 1) (tMul u v) := tMul_assoc _ _ _
      _ = tMul (tInv u 1) 0 := by rw [h]
      _ = 0 := by ext i; simp [tMul]
  · intro h; rw [h]; ext i; simp [tMul]

/-- `lem:prefix`, `eq:prefix-test`: vanishing of the first column `j = 0` of `pinnedMatrix`
is equivalent to `prefixDiff (gridSeries m) P Q Pb Qb A B = 0`.
**Differs from the paper's route.** Specialize `lem_mixed` at start zero and transport to the
negated grid generators instead of differentiating the gradient again. -/
theorem lem_prefix {N d m p u v r : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G')
    (hchoice : IsTripleChoice d γ u v r) (hγr : γ (r : ZMod d) = 0) :
    let hm : 0 < m := by have := hprof.three_m; omega
    let P := sampleMask m (sampleCuts d m (orientFirst N d v γ F G').1)
    let Q := sampleMask m (sampleCuts d m (orientFirst N d v γ F G').2)
    let Pb := sampleMask m (sampleCuts d m (orientSecond N d v γ F G').1)
    let Qb := sampleMask m (sampleCuts d m (orientSecond N d v γ F G').2)
    let A := if γ (u : ZMod d) = 0 then colMask d m F u else 0
    let B := colMask d m F r
    (∀ ℓ : Fin m, pinnedMatrix N d m u v r γ F G' ℓ ⟨0, hm⟩ = 0) ↔
      prefixDiff (gridSeries m) P Q Pb Qb A B = 0 := by
  intro hm P Q Pb Qb A B
  set S₁ := (orientFirst N d v γ F G').1
  set S₂ := (orientFirst N d v γ F G').2
  set S₁b := (orientSecond N d v γ F G').1
  set S₂b := (orientSecond N d v γ F G').2
  set Ps := sampleCuts d m S₁; set Qs := sampleCuts d m S₂
  set Pbs := sampleCuts d m S₁b; set Qbs := sampleCuts d m S₂b
  have hmixed := lem_mixed hprof hall hchoice ⟨0, hm⟩
  dsimp only at hmixed
  have htShift0 : tShift 0 (sampleX m) = sampleX m := by
    ext ⟨ℓ, hℓ⟩; simp [tShift]
  rw [htShift0] at hmixed
  have hcol_iff : (∀ ℓ : Fin m, pinnedMatrix N d m u v r γ F G' ℓ ⟨0, hm⟩ = 0) ↔
      (fun ℓ : Fin m => pinnedMatrix N d m u v r γ F G' ℓ ⟨0, hm⟩) = 0 :=
    ⟨fun h => funext h, fun h ℓ => congrFun h ℓ⟩
  rw [hcol_iff, hmixed, neg_eq_zero]
  have hU_unit : ∀ hm' : 0 < m, tMul (sampleU m Ps) (sampleU m Pbs) ⟨0, hm'⟩ = 1 := fun hm' => by
    rw [tMul_zero_apply hm', sampleU_zero Ps hm', sampleU_zero Pbs hm', mul_one]
  rw [tMul_unit_eq_zero_iff hU_unit]
  have hneg_iff : ∀ f : Trunc m GridRing,
      f = 0 ↔ (fun i => negGrid (f i)) = 0 := fun f => by
    constructor
    · intro hf; ext i; simp [hf]
    · intro hf
      funext i
      exact negGrid_injective ((congrFun hf i).trans (map_zero negGrid).symm)
  rw [hneg_iff]
  set y := gridSeries m
  have hy0 : ∀ hm' : 0 < m, y ⟨0, hm'⟩ = 0 := fun hm' => by simp [y, gridSeries]
  have hP0 : ∀ hm' : 0 < m, P ⟨0, hm'⟩ = 1 := fun hm' => sampleMask_zero Ps hm'
  have hQ0 : ∀ hm' : 0 < m, Q ⟨0, hm'⟩ = 1 := fun hm' => sampleMask_zero Qs hm'
  have hPb0 : ∀ hm' : 0 < m, Pb ⟨0, hm'⟩ = 1 := fun hm' => sampleMask_zero Pbs hm'
  have hQb0 : ∀ hm' : 0 < m, Qb ⟨0, hm'⟩ = 1 := fun hm' => sampleMask_zero Qbs hm'
  have hU_neg : (fun i => negGrid (sampleU m Ps i)) = prefixU y P := negGrid_sampleU m Ps
  have hQ_neg : (fun i => negGrid (sampleU m Qs i)) = prefixU y Q := negGrid_sampleU m Qs
  have hUb_neg : (fun i => negGrid (sampleU m Pbs i)) = prefixU y Pb := negGrid_sampleU m Pbs
  have hQb_neg : (fun i => negGrid (sampleU m Qbs i)) = prefixU y Qb := negGrid_sampleU m Qbs
  have hV_neg : (fun i => negGrid (sampleV m Ps i)) = tMul (tOne - y) (prefixU y P) := by
    rw [sampleV, PrefixTransport.map_tMul, negGrid_sampleH, hU_neg]
  have hVb_neg : (fun i => negGrid (sampleV m Pbs i)) = tMul (tOne - y) (prefixU y Pb) := by
    rw [sampleV, PrefixTransport.map_tMul, negGrid_sampleH, hUb_neg]
  have hR_neg : (fun i => negGrid (sampleR m Ps Qs i)) =
      tMul (prefixU y Q) (tInv (prefixU y P) 1) := by
    rw [sampleR, PrefixTransport.map_tMul, hQ_neg,
      PrefixTransport.map_tInv negGrid (sampleU_zero Ps), hU_neg]
  have hR_eq : tMul (prefixU y Q) (tInv (prefixU y P) 1) =
      tMul (prefixU y Qb) (tInv (prefixU y Pb) 1) := by
    rw [← hR_neg, ← orient_R_eq hprof hall, sampleR, PrefixTransport.map_tMul, hQb_neg,
      PrefixTransport.map_tInv negGrid (sampleU_zero Pbs), hUb_neg]
  have hCu_neg : (fun i => negGrid (colMask d m S₁ u i)) = colMask d m S₁ u :=
    funext (negGrid_colMask d m S₁ u)
  have hCbu_neg : (fun i => negGrid (colMask d m S₁b u i)) = colMask d m S₁b u :=
    funext (negGrid_colMask d m S₁b u)
  have hCr_neg : (fun i => negGrid (colMask d m S₁ r i)) = colMask d m S₁ r :=
    funext (negGrid_colMask d m S₁ r)
  have hCbr_neg : (fun i => negGrid (colMask d m S₁b r i)) = colMask d m S₁b r :=
    funext (negGrid_colMask d m S₁b r)
  have hmap_expr :
      (fun i => negGrid ((
        (matT (sampleU m Ps) (sampleV m Ps) (sampleR m Ps Qs) (colMask d m S₁ r) *ᵥ
          tMul (sampleX m) ((1 + projPi (sampleU m Ps) (sampleV m Ps) (colMask d m S₁ u)) *ᵥ
            sampleX m) -
        (1 - projPi (sampleU m Ps) (sampleV m Ps) (colMask d m S₁ r)) *ᵥ
          tMul (sampleX m) (matT (sampleU m Ps) (sampleV m Ps) (sampleR m Ps Qs)
            (colMask d m S₁ u) *ᵥ sampleX m)) -
        (matT (sampleU m Pbs) (sampleV m Pbs) (sampleR m Ps Qs) (colMask d m S₁b r) *ᵥ
          tMul (sampleX m) (projPi (sampleU m Pbs) (sampleV m Pbs) (colMask d m S₁b u) *ᵥ
            sampleX m) +
        projPi (sampleU m Pbs) (sampleV m Pbs) (colMask d m S₁b r) *ᵥ
          tMul (sampleX m) (matT (sampleU m Pbs) (sampleV m Pbs) (sampleR m Ps Qs)
            (colMask d m S₁b u) *ᵥ sampleX m)) +
        tMul (sampleX m) ((matT (sampleU m Ps) (sampleV m Ps) (sampleR m Ps Qs)
            (colMask d m S₁ u) -
          matT (sampleU m Pbs) (sampleV m Pbs) (sampleR m Ps Qs) (colMask d m S₁b u)) *ᵥ
            sampleX m) : Trunc m GridRing) i)) =
      tMul (tMul (prefixU y Q) (tInv (prefixU y P) 1)) (
        (tMul (opPhi y (colMask d m S₁ u) (colMask d m S₁ r) *ᵥ prefixU y Q)
            (tInv (prefixU y Q) 1) -
          tMul (opPhi y (colMask d m S₁ u) (colMask d m S₁ r) *ᵥ prefixU y P)
            (tInv (prefixU y P) 1)) -
        (tMul (opPsi y (colMask d m S₁b u) (colMask d m S₁b r) *ᵥ prefixU y Qb)
            (tInv (prefixU y Qb) 1) -
          tMul (opPsi y (colMask d m S₁b u) (colMask d m S₁b r) *ᵥ prefixU y Pb)
            (tInv (prefixU y Pb) 1))) := by
    simp only [PrefixTransport.map_trunc_add, map_trunc_sub, PrefixTransport.map_mulVec,
      PrefixTransport.map_tMul, Matrix.map_add negGrid (map_add negGrid),
      Matrix.map_sub negGrid (map_sub negGrid),
      Matrix.map_one (n := Fin m) negGrid (map_zero negGrid) (map_one negGrid),
      map_matT negGrid (sampleU_zero Ps) (sampleV_zero Ps),
      map_matT negGrid (sampleU_zero Pbs) (sampleV_zero Pbs),
      map_projPi negGrid (sampleU_zero Ps) (sampleV_zero Ps),
      map_projPi negGrid (sampleU_zero Pbs) (sampleV_zero Pbs),
      hU_neg, hV_neg, hUb_neg, hVb_neg, hR_neg, hCu_neg, hCbu_neg, hCr_neg, hCbr_neg,
      negGrid_sampleX]
    exact lem_mixed_collapse hy0 hP0 hQ0 hPb0 hQb0
      (colMask_idem d m S₁ u) (colMask_idem d m S₁b u)
      (colMask_idem d m S₁ r) (colMask_idem d m S₁b r) hR_eq
  rw [hmap_expr]
  have hR_unit : ∀ hm' : 0 < m,
      tMul (prefixU y Q) (tInv (prefixU y P) 1) ⟨0, hm'⟩ = 1 := fun hm' => by
    rw [tMul_zero_apply hm', prefixU_zero hy0 Q (hQ0 hm'), tInv_zero hm', mul_one]
  rw [tMul_unit_eq_zero_iff hR_unit]
  have hr0 : 0 < r := by have := hchoice.1; have := hchoice.2.1; have := hchoice.2.2.1; omega
  have hrd := hchoice.2.2.2.1
  have hu0 := hchoice.1
  have hud : u < d := by have := hchoice.2.1; have := hchoice.2.2.1; have := hchoice.2.2.2.1; omega
  have hnr := colMask_neutral_eq hprof hr0 hrd hγr
  have hCr_B : colMask d m S₁ r = B ∧ colMask d m S₁b r = B := by
    rcases hprof.γ_vals (v : ZMod d) with h | h | h
    · have hne : γ (v : ZMod d) ≠ 1 := by rw [h]; norm_num
      simp only [S₁, S₁b, orientFirst, orientSecond, hne, ite_false]
      exact ⟨hnr.symm, rfl⟩
    · exact absurd h hchoice.2.2.2.2.1
    · simp only [S₁, S₁b, orientFirst, orientSecond, h, ite_true]
      exact ⟨rfl, hnr.symm⟩
  rcases hchoice.2.2.2.2.2 with hu0' | huv'
  · have hnu := colMask_neutral_eq hprof hu0 hud hu0'
    have hCu_A : colMask d m S₁ u = A ∧ colMask d m S₁b u = A := by
      simp only [A, hu0', ite_true]
      rcases hprof.γ_vals (v : ZMod d) with h | h | h
      · have hne : γ (v : ZMod d) ≠ 1 := by rw [h]; norm_num
        simp only [S₁, S₁b, orientFirst, orientSecond, hne, ite_false]
        exact ⟨hnu.symm, trivial⟩
      · exact absurd h hchoice.2.2.2.2.1
      · simp only [S₁, S₁b, orientFirst, orientSecond, h, ite_true]
        exact ⟨trivial, hnu.symm⟩
    rw [hCu_A.1, hCu_A.2, hCr_B.1, hCr_B.2]
    rfl
  · have hne : γ (u : ZMod d) ≠ 0 := by rw [huv']; exact hchoice.2.2.2.2.1
    have hA_zero : A = 0 := by simp [A, hne]
    have ⟨hCu1, hCbu0⟩ := colMask_active_orient hprof hchoice huv'
    have hCbu_zero : colMask d m S₁b u = (0 : Fin m → GridRing) := hCbu0
    change _ = 0 ↔ prefixDiff y P Q Pb Qb A B = 0
    rw [hA_zero, hCu1, hCbu_zero, hCr_B.1, hCr_B.2, opPhi_one, opPsi_zero]
    have htwo :
        (tMul ((opPhi y 0 B + opPhi y 0 B) *ᵥ prefixU y Q) (tInv (prefixU y Q) 1) -
          tMul ((opPhi y 0 B + opPhi y 0 B) *ᵥ prefixU y P) (tInv (prefixU y P) 1)) -
        (tMul ((0 : Matrix (Fin m) (Fin m) GridRing) *ᵥ prefixU y Qb) (tInv (prefixU y Qb) 1) -
          tMul ((0 : Matrix (Fin m) (Fin m) GridRing) *ᵥ prefixU y Pb) (tInv (prefixU y Pb) 1)) =
        (2 : GridRing) • prefixDiff y P Q Pb Qb 0 B := by
      have hz (g : Trunc m GridRing) : tMul 0 g = 0 := by ext i; simp [tMul]
      simp only [prefixDiff, opPsi_zero, Matrix.add_mulVec, Matrix.zero_mulVec, add_tMul, hz,
        sub_self, sub_zero]
      rw [← one_add_one_eq_two, add_smul, one_smul]
      abel
    rw [htwo]
    constructor
    · intro h2
      funext i
      have hi : (2 : GridRing) * prefixDiff y P Q Pb Qb 0 B i = 0 := by
        simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun h2 i
      exact (mul_eq_zero.mp hi).resolve_left two_ne_zero
    · intro h0
      rw [h0, smul_zero]

/-- Direct inventory form of `lem:prefix`: agreement on `EntryEq N d u v r k 0 F G'` for all
`1 ≤ k < m` together with `EqThroughThree N F G'` implies `prefixDiff ... = 0`. -/
theorem lem_prefix_of_inventory {N d m p u v r : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G')
    (hchoice : IsTripleChoice d γ u v r) (hγr : γ (r : ZMod d) = 0)
    (h1 : ∀ k, 1 ≤ k → k < m → EntryEq N d u v r k 0 F G')
    (h3 : EqThroughThree N F G') :
    let P := sampleMask m (sampleCuts d m (orientFirst N d v γ F G').1)
    let Q := sampleMask m (sampleCuts d m (orientFirst N d v γ F G').2)
    let Pb := sampleMask m (sampleCuts d m (orientSecond N d v γ F G').1)
    let Qb := sampleMask m (sampleCuts d m (orientSecond N d v γ F G').2)
    let A := if γ (u : ZMod d) = 0 then colMask d m F u else 0
    let B := colMask d m F r
    prefixDiff (gridSeries m) P Q Pb Qb A B = 0 := by
  have hm : 0 < m := by have := hprof.three_m; omega
  refine (lem_prefix hprof hall hchoice hγr).mp fun ℓ => ?_
  rw [show ℓ = ⟨0 + ℓ.val, by omega⟩ from Fin.ext (by simp),
    pinnedMatrix_eq_zero_iff hprof.N_eq hprof.hF hprof.hG' hchoice (by omega)]
  rcases Nat.eq_zero_or_pos ℓ.val with h0 | hpos
  · rw [h0]
    intro ν hν_pos hν_sum
    have hν0 : ν = 0 := by
      by_contra hne
      obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hne
      have hq_pos := hν_pos q hq
      have hle : q ≤ ν.sum := Multiset.le_sum_of_mem hq
      omega
    subst hν0
    simp only [Multiset.map_zero, add_zero]
    refine h3 (Bfamily N d u v r 0 0) ⟨fun q hq => ?_, ?_, ?_⟩
    · simp only [Bfamily, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        Nat.mul_zero, Nat.add_zero, Nat.sub_zero] at hq
      rcases hq with hq | hq | hq <;> subst q
      · exact hchoice.1
      · exact hchoice.2.1
      · have hd : 3 ≤ d := hprof.three_d
        have hrd := hchoice.2.2.2.1
        have hN := hprof.N_eq
        have hdm : d ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_right d hm
        omega
    · simp only [Bfamily, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
        Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
      have hrd := hchoice.2.2.2.1
      have hN := hprof.N_eq
      have hdm : d ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_right d hm
      have huv := hchoice.2.2.1
      omega
    · simp [Bfamily]
  · exact h1 ℓ.val hpos ℓ.isLt

end SkewRibbonTensor.FirstColumn
