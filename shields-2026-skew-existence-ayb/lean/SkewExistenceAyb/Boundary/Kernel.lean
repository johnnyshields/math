/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Derivation
import SkewExistenceAyb.Boundary.PairedInput

/-!
# The proper inverse and the kernels `Q_A`, `C_A`

Formalizes `shields-2026-skew-existence-ayb.tex`, «Visible ranks and support changes»
(`subsec:flags`, `eq:individual`) and the differential formulas `eq:riccati` of «The polarized
identity and its first nonzero diagonals» (`sec:lowest`).

`L_A` is the inverse of the proper square padded by zero to `[0, N]`, rows indexed by inputs and
columns by tests; `Q_A = -M_{1/U_A} L_A M_{U_A}`, `H_W = J M_W`, `C_A = Q_A H_W^{-1}`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words MvPolynomial Matrix
open PowerSeries (coeff)

/-- The series `U_A`. -/
noncomputable def uS {A : Diagram} (hA : IsConnectedSkew A) : PowerSeries HField :=
  PowerSeries.mk (uA hA)

/-- The series `H = ∑ h_i z^i`. -/
noncomputable def hS : PowerSeries HField := PowerSeries.mk hK

theorem coeff_hS_mul_uS {A : Diagram} (hA : IsConnectedSkew A) (n : ℕ) :
    coeff n (hS * uS hA) = vA hA n := by
  rw [mul_comm hS, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, vA,
    heat]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [uS, hS, PowerSeries.coeff_mk]
  exact mul_comm _ _

theorem constantCoeff_uS {A : Diagram} (hA : IsConnectedSkew A) :
    PowerSeries.constantCoeff (uS hA) ≠ 0 := by
  rw [uS, PowerSeries.constantCoeff_mk, uA_zero]; exact one_ne_zero

theorem uS_mul_inv {A : Diagram} (hA : IsConnectedSkew A) : uS hA * (uS hA)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (constantCoeff_uS hA)

variable {N : ℕ}

/-! ## The proper inverse -/

/-- `L` is the inverse of the proper square of `A`, padded by zero. -/
structure IsProperInv (A : Diagram) (N : ℕ)
    (L : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) : Prop where
  support : ∀ y x, L y x ≠ 0 →
    (y.val ∈ boundaryY A ∧ y.val ≠ 0) ∧ (x.val ∈ boundaryX A ∧ x.val ≠ N)
  left : ∀ y y' : Fin (N + 1), y.val ∈ boundaryY A → y.val ≠ 0 → y'.val ∈ boundaryY A →
    y'.val ≠ 0 → (L * toep N hS) y y' = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) y y'
  right : ∀ x x' : Fin (N + 1), x.val ∈ boundaryX A → x.val ≠ N → x'.val ∈ boundaryX A →
    x'.val ≠ N → (toep N hS * L) x x' = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) x x'

namespace IsProperInv

variable {A : Diagram} {L L' : Matrix (Fin (N + 1)) (Fin (N + 1)) HField}

theorem row_eq_zero (h : IsProperInv A N L) {y : Fin (N + 1)}
    (hy : ¬ (y.val ∈ boundaryY A ∧ y.val ≠ 0)) (x : Fin (N + 1)) : L y x = 0 :=
  not_not.mp fun hne => hy (h.support y x hne).1

theorem col_eq_zero (h : IsProperInv A N L) {x : Fin (N + 1)}
    (hx : ¬ (x.val ∈ boundaryX A ∧ x.val ≠ N)) (y : Fin (N + 1)) : L y x = 0 :=
  not_not.mp fun hne => hx (h.support y x hne).2

/-- `L T M = M` for any matrix `M` supported on the input rows. -/
private theorem left_absorb (h : IsProperInv A N L) {M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField}
    (hM : ∀ y x, M y x ≠ 0 → y.val ∈ boundaryY A ∧ y.val ≠ 0) {y : Fin (N + 1)}
    (hy : y.val ∈ boundaryY A ∧ y.val ≠ 0) (x : Fin (N + 1)) :
    (L * toep N hS * M) y x = M y x := by
  rw [mul_apply, Finset.sum_eq_single y]
  · rw [h.left y y hy.1 hy.2 hy.1 hy.2, one_apply_eq, one_mul]
  · intro z _ hz
    rcases eq_or_ne (M z x) 0 with h0 | h0
    · rw [h0, mul_zero]
    · rw [h.left y z hy.1 hy.2 (hM z x h0).1 (hM z x h0).2, one_apply_ne hz.symm, zero_mul]
  · simp

/-- `M T L = M` for any matrix `M` supported on the test columns. -/
private theorem right_absorb (h : IsProperInv A N L)
    {M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField}
    (hM : ∀ y x, M y x ≠ 0 → x.val ∈ boundaryX A ∧ x.val ≠ N) (y x : Fin (N + 1)) :
    (M * toep N hS * L) y x = M y x := by
  rw [Matrix.mul_assoc, mul_apply]
  by_cases hx : x.val ∈ boundaryX A ∧ x.val ≠ N
  · rw [Finset.sum_eq_single x]
    · rw [h.right x x hx.1 hx.2 hx.1 hx.2, one_apply_eq, mul_one]
    · intro z _ hz
      rcases eq_or_ne (M y z) 0 with h0 | h0
      · rw [h0, zero_mul]
      · rw [h.right z x (hM y z h0).1 (hM y z h0).2 hx.1 hx.2, one_apply_ne hz, mul_zero]
    · simp
  · have hMx : M y x = 0 := not_not.mp fun hne => hx (hM y x hne)
    rw [hMx]
    refine Finset.sum_eq_zero fun z _ => ?_
    have : (toep N hS * L) z x = 0 := by
      rw [mul_apply]
      exact Finset.sum_eq_zero fun w _ => by rw [h.col_eq_zero hx, mul_zero]
    rw [this, mul_zero]

/-- `L T L = L`. -/
theorem mul_toep_mul (h : IsProperInv A N L) : L * toep N hS * L = L := by
  ext y x
  exact h.right_absorb (fun y x hne => (h.support y x hne).2) y x

theorem unique (h : IsProperInv A N L) (h' : IsProperInv A N L') : L = L' := by
  ext y x
  have e1 : (L * toep N hS * L') y x = L y x :=
    h'.right_absorb (fun y x hne => (h.support y x hne).2) y x
  by_cases hy : y.val ∈ boundaryY A ∧ y.val ≠ 0
  · rw [← e1]
    exact h.left_absorb (fun y x hne => (h'.support y x hne).1) hy x
  · rw [h.row_eq_zero hy, h'.row_eq_zero hy]

end IsProperInv

theorem exists_isProperInv {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) :
    ∃ L, IsProperInv A N L := by
  obtain ⟨S⟩ := nonempty_seats hA
  have hx : ∀ i : Fin S.rows, S.properX i < N + 1 := fun i => by
    have := S.properX_lt i; omega
  have hy : ∀ i : Fin S.rows, S.properY i < N + 1 := fun i => by
    have := S.y_lt i.succ; simp only [Seats.properY]; omega
  set px : Fin S.rows → Fin (N + 1) := fun i => ⟨S.properX i, hx i⟩ with hpx
  set py : Fin S.rows → Fin (N + 1) := fun i => ⟨S.properY i, hy i⟩ with hpy
  have pxinj : Function.Injective px := fun a b e =>
    S.properX_mono.injective (Fin.ext_iff.mp e)
  have pyinj : Function.Injective py := fun a b e =>
    S.properY_mono.injective (Fin.ext_iff.mp e)
  set I : Matrix (Fin (N + 1)) (Fin (N + 1)) HField := 1 with hI
  set Ey : Matrix (Fin (N + 1)) (Fin S.rows) HField := I.submatrix id py with hEy
  set Ex : Matrix (Fin S.rows) (Fin (N + 1)) HField := I.submatrix px id with hEx
  set P : Matrix (Fin S.rows) (Fin S.rows) HField :=
    S.properMatrix.map (algebraMap Lambda HField) with hP
  have hdet : IsUnit P.det := by
    have := (algebraMap Lambda HField).map_det S.properMatrix
    rw [RingHom.mapMatrix_apply] at this
    rw [hP, ← this, S.det_properMatrix]
    exact isUnit_iff_ne_zero.mpr S.properDet_map_ne_zero
  have hXTY : Ex * toep N hS * Ey = P := by
    have : Ex * toep N hS * Ey = (toep N hS).submatrix px py := by
      ext i j
      simp [hEx, hEy, hI, mul_apply, submatrix_apply, one_apply]
    rw [this]
    ext i j
    simp only [submatrix_apply, toep, of_apply, hP, map_apply, Seats.properMatrix, hpx, hpy,
      Fin.le_def]
    split_ifs with h
    · rw [← Nat.cast_sub h, hh_natCast, hS, PowerSeries.coeff_mk, hK]
    · rw [hh_of_neg (by omega), map_zero]
  have hEyy : Ey.submatrix py id = 1 := by
    ext i j
    simp only [hEy, hI, submatrix_apply, id_eq, one_apply, pyinj.eq_iff]
  have hExx : Ex.submatrix id px = 1 := by
    ext i j
    simp only [hEx, hI, submatrix_apply, id_eq, one_apply, pxinj.eq_iff]
  have memY : ∀ y : Fin (N + 1), y.val ∈ boundaryY A → y.val ≠ 0 → ∃ j, py j = y := by
    intro y h1 h2
    obtain ⟨i, hi⟩ := S.mem_boundaryY.mp h1
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact absurd (hi.symm.trans S.y_zero) h2
    · exact ⟨j, Fin.ext hi⟩
  have memX : ∀ x : Fin (N + 1), x.val ∈ boundaryX A → x.val ≠ N → ∃ i, px i = x := by
    intro x h1 h2
    obtain ⟨i, hi⟩ := S.mem_boundaryX.mp h1
    obtain ⟨j, rfl⟩ : ∃ j : Fin S.rows, j.castSucc = i :=
      Fin.exists_castSucc_eq.mpr fun e => h2 (by rw [← hi, e, S.x_last, hN])
    exact ⟨j, Fin.ext hi⟩
  refine ⟨Ey * P⁻¹ * Ex, ?_, ?_, ?_⟩
  · intro y x h
    rw [mul_apply] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := left_ne_zero_of_mul hi
    have h2 := right_ne_zero_of_mul hi
    rw [mul_apply] at h1
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have h3 := left_ne_zero_of_mul hj
    simp only [hEy, hEx, hI, submatrix_apply, id_eq, one_apply, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at h2 h3
    subst h3 h2
    exact ⟨⟨S.mem_boundaryY.mpr ⟨_, rfl⟩, (S.y_succ_pos j).ne'⟩,
      ⟨S.mem_boundaryX.mpr ⟨_, rfl⟩, by have := S.properX_lt i; simp only [hpx]; omega⟩⟩
  · intro y y' h1 h2 h3 h4
    obtain ⟨j, rfl⟩ := memY y h1 h2
    obtain ⟨j', rfl⟩ := memY y' h3 h4
    have e : (Ey * P⁻¹ * Ex * toep N hS).submatrix py py = 1 := by
      have : (Ey * P⁻¹ * Ex * toep N hS).submatrix py py
          = Ey.submatrix py id * P⁻¹ * (Ex * toep N hS * Ey) := by
        have e1 : (Ey * P⁻¹ * Ex * toep N hS).submatrix py py
            = Ey.submatrix py id * (P⁻¹ * (Ex * toep N hS)).submatrix id py := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc]
          rfl
        have e2 : (P⁻¹ * (Ex * toep N hS)).submatrix id py = P⁻¹ * (Ex * toep N hS * Ey) := by
          rw [← Matrix.mul_assoc, Matrix.mul_assoc P⁻¹]
          have : (Ex * toep N hS).submatrix id py = Ex * toep N hS * Ey := by
            ext a b
            simp [hEy, hI, mul_apply (M := Ex * toep N hS), submatrix_apply, one_apply]
          rw [← this]
          rfl
        rw [e1, e2]
        simp only [Matrix.mul_assoc]
      rw [this, hEyy, hXTY, Matrix.one_mul, nonsing_inv_mul _ hdet]
    have := congrFun (congrFun e j) j'
    rw [submatrix_apply] at this
    rw [this]
    simp [one_apply, pyinj.eq_iff]
  · intro x x' h1 h2 h3 h4
    obtain ⟨i, rfl⟩ := memX x h1 h2
    obtain ⟨i', rfl⟩ := memX x' h3 h4
    have e : (toep N hS * (Ey * P⁻¹ * Ex)).submatrix px px = 1 := by
      have : (toep N hS * (Ey * P⁻¹ * Ex)).submatrix px px
          = (Ex * toep N hS * Ey) * P⁻¹ * Ex.submatrix id px := by
        have e1 : (toep N hS * (Ey * P⁻¹ * Ex)).submatrix px px
            = (toep N hS * Ey).submatrix px id * P⁻¹ * Ex.submatrix id px := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
          rfl
        have e2 : (toep N hS * Ey).submatrix px id = Ex * toep N hS * Ey := by
          rw [Matrix.mul_assoc]
          ext a b
          change _ = ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField).submatrix px id
            * (toep N hS * Ey)) a b
          rw [mul_apply]
          simp [submatrix_apply, one_apply]
        rw [e1, e2]
      rw [this, hExx, hXTY, Matrix.mul_one, mul_nonsing_inv _ hdet]
    have := congrFun (congrFun e i) i'
    rw [submatrix_apply] at this
    rw [this]
    simp [one_apply, pxinj.eq_iff]

/-- `L_A`, padded to `[0, N]`. -/
noncomputable def lM {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
  Classical.choose (exists_isProperInv hA hN)

theorem isProperInv_lM {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) :
    IsProperInv A N (lM hA hN) :=
  Classical.choose_spec (exists_isProperInv hA hN)

/-! ## The input through `L_A` -/

/-- The `j`th coordinate vector, `0` for `j > N`. -/
noncomputable abbrev eVec (N j : ℕ) : Fin (N + 1) → HField := vec N (PowerSeries.X ^ j)

theorem toep_mulVec_eVec_zero (f : PowerSeries HField) : toep N f *ᵥ eVec N 0 = vec N f := by
  rw [eVec, toep_mulVec_vec, pow_zero, mul_one]

/-- `L_A V_A = 0`: the heat annihilation of the proper tests. -/
theorem lM_mulVec_output {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) :
    lM hA hN *ᵥ vec N (hS * uS hA) = 0 := by
  funext y
  change (∑ x, lM hA hN y x * vec N (hS * uS hA) x) = 0
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x.val ∈ boundaryX A ∧ x.val ≠ N
  · have : vec N (hS * uS hA) x = 0 := by
      rw [vec, coeff_hS_mul_uS]
      exact vA_test hA hx.1 (hN ▸ hx.2)
    rw [this, mul_zero]
  · rw [(isProperInv_lM hA hN).col_eq_zero hx, zero_mul]

/-- `U_A = 1 - L_A H`. -/
theorem vec_uS {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) :
    vec N (uS hA) = eVec N 0 - lM hA hN *ᵥ vec N hS := by
  have h := isProperInv_lM hA hN
  have h0 : (lM hA hN * toep N hS) *ᵥ vec N (uS hA) = 0 := by
    rw [← mulVec_mulVec, toep_mulVec_vec, lM_mulVec_output]
  have hcol : lM hA hN *ᵥ vec N hS = (lM hA hN * toep N hS) *ᵥ eVec N 0 := by
    rw [← mulVec_mulVec, toep_mulVec_eVec_zero]
  funext y
  have hu0 : ∀ z : Fin (N + 1), z.val ∉ boundaryY A → vec N (uS hA) z = 0 := fun z hz => by
    rw [vec, uS, PowerSeries.coeff_mk, (isInput_uA hA).support _ hz]
  have hone : vec N (uS hA) 0 = 1 := by
    rw [vec, uS, PowerSeries.coeff_mk, Fin.val_zero, uA_zero]
  have he : eVec N 0 y = if y = 0 then 1 else 0 := by
    simp only [eVec, vec, pow_zero, PowerSeries.coeff_one, Fin.ext_iff, Fin.val_zero]
  rw [Pi.sub_apply, he]
  by_cases hy : y.val ∈ boundaryY A ∧ y.val ≠ 0
  · have hy0 : y ≠ 0 := fun e => hy.2 (by rw [e, Fin.val_zero])
    rw [ite_eq_right hy0, zero_sub, eq_neg_iff_add_eq_zero]
    have hrow := congrFun h0 y
    rw [Pi.zero_apply, mulVec, dotProduct, ← Finset.sum_erase_add _ _ (Finset.mem_univ 0),
      hone, mul_one] at hrow
    have h1 : ∑ z ∈ Finset.univ.erase 0, (lM hA hN * toep N hS) y z * vec N (uS hA) z
        = vec N (uS hA) y := by
      rw [Finset.sum_eq_single y]
      · rw [h.left y y hy.1 hy.2 hy.1 hy.2, one_apply_eq, one_mul]
      · intro z hz hzy
        by_cases hzY : z.val ∈ boundaryY A
        · have hz0 : z.val ≠ 0 := fun e => (Finset.mem_erase.mp hz).1 (Fin.ext e)
          rw [h.left y z hy.1 hy.2 hzY hz0, one_apply_ne hzy.symm, zero_mul]
        · rw [hu0 z hzY, mul_zero]
      · exact fun hne => absurd (Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩) hne
    have h2 : (lM hA hN *ᵥ vec N hS) y = (lM hA hN * toep N hS) y 0 := by
      rw [hcol, mulVec, dotProduct, Finset.sum_eq_single 0]
      · rw [show eVec N 0 0 = 1 by simp [eVec, vec], mul_one]
      · intro z _ hz
        rw [show eVec N 0 z = 0 by
          simp only [eVec, vec, pow_zero, PowerSeries.coeff_one]
          exact ite_eq_right fun e => hz (Fin.ext e), mul_zero]
      · simp
    rw [h1] at hrow
    rw [h2]; exact hrow
  · have hL : (lM hA hN *ᵥ vec N hS) y = 0 := by
      change (∑ x, lM hA hN y x * vec N hS x) = 0
      exact Finset.sum_eq_zero fun x _ => by rw [h.row_eq_zero hy, zero_mul]
    rw [hL, sub_zero]
    split_ifs with hy0
    · rw [hy0, hone]
    · exact hu0 y fun hm => hy ⟨hm, fun e => hy0 (Fin.ext e)⟩

/-! ## Derivatives -/

theorem dM_toep_hS (ℓ : ℕ+) : dM ℓ (toep N hS) = toep N (PowerSeries.X ^ (ℓ : ℕ)) := by
  rw [dM_toep]
  congr 1
  ext n
  simp only [dS, hS, PowerSeries.coeff_mk, dh_hK, PowerSeries.coeff_X_pow]

theorem dM_eq_zero_of_apply {M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField} (ℓ : ℕ+)
    {y x : Fin (N + 1)} (h : M y x = 0) : dM ℓ M y x = 0 := by
  rw [dM, map_apply, h, dh_zero]

/-- **`∂_{h_ℓ} L_A = -L_A Z^ℓ L_A`** (`eq:riccati`). -/
theorem dM_lM {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) (ℓ : ℕ+) :
    dM ℓ (lM hA hN) = -(lM hA hN * toep N (PowerSeries.X ^ (ℓ : ℕ)) * lM hA hN) := by
  have h := isProperInv_lM hA hN
  set L := lM hA hN
  have hsupp : ∀ y x, dM ℓ L y x ≠ 0 →
      (y.val ∈ boundaryY A ∧ y.val ≠ 0) ∧ (x.val ∈ boundaryX A ∧ x.val ≠ N) := fun y x hne =>
    h.support y x fun h0 => hne (dM_eq_zero_of_apply ℓ h0)
  have h1 : dM ℓ L * toep N hS * L = dM ℓ L := by
    ext y x
    exact h.right_absorb (fun y x hne => (hsupp y x hne).2) y x
  have h2 : L * toep N hS * dM ℓ L = dM ℓ L := by
    ext y x
    by_cases hy : y.val ∈ boundaryY A ∧ y.val ≠ 0
    · exact h.left_absorb (fun y x hne => (hsupp y x hne).1) hy x
    · have : dM ℓ L y x = 0 := not_not.mp fun hne => hy (hsupp y x hne).1
      rw [this, Matrix.mul_assoc, mul_apply]
      exact Finset.sum_eq_zero fun z _ => by rw [h.row_eq_zero hy, zero_mul]
  have hd := congrArg (dM ℓ) h.mul_toep_mul
  rw [dM_mul, dM_mul, dM_toep_hS, Matrix.add_mul, h1, h2] at hd
  have := sub_eq_zero.mpr hd
  rw [eq_neg_iff_add_eq_zero, ← this]
  abel

/-- `∂_{h_ℓ} U_A = -L_A (z^ℓ U_A)`. -/
theorem vec_dS_uS {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) (ℓ : ℕ+) :
    vec N (dS ℓ (uS hA))
      = -(lM hA hN *ᵥ vec N (PowerSeries.X ^ (ℓ : ℕ) * uS hA)) := by
  have hv : ∀ f : PowerSeries HField, vec N (dS ℓ f) = fun i => dh ℓ (vec N f i) := fun f => by
    funext i; simp only [vec, dS, PowerSeries.coeff_mk]
  have hmv : ∀ (M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (v : Fin (N + 1) → HField),
      (fun i => dh ℓ ((M *ᵥ v) i)) = dM ℓ M *ᵥ v + M *ᵥ fun i => dh ℓ (v i) := by
    intro M v
    funext i
    simp only [mulVec, dotProduct, dh_sum, dh_mul, Finset.sum_add_distrib, Pi.add_apply, dM,
      map_apply]
  have he : (fun i => dh ℓ (eVec N 0 i)) = 0 := by
    funext i
    simp only [eVec, vec, pow_zero, PowerSeries.coeff_one, Pi.zero_apply]
    split_ifs
    · exact dh_one ℓ
    · exact dh_zero ℓ
  have hh' : (fun i => dh ℓ (vec N hS i)) = eVec N ℓ := by
    funext i
    simp only [vec, hS, PowerSeries.coeff_mk, dh_hK, eVec, PowerSeries.coeff_X_pow]
  have hz : vec N (PowerSeries.X ^ (ℓ : ℕ) * uS hA)
      = toep N (PowerSeries.X ^ (ℓ : ℕ)) *ᵥ vec N (uS hA) := (toep_mulVec_vec _ _).symm
  have hXe : toep N (PowerSeries.X ^ (ℓ : ℕ)) *ᵥ eVec N 0 = eVec N ℓ := by
    rw [toep_mulVec_eVec_zero]
  have hd : (fun i => dh ℓ (vec N (uS hA) i))
      = -(dM ℓ (lM hA hN) *ᵥ vec N hS + lM hA hN *ᵥ eVec N ℓ) := by
    have e : (fun i => dh ℓ (vec N (uS hA) i))
        = (fun i => dh ℓ (eVec N 0 i)) - fun i => dh ℓ ((lM hA hN *ᵥ vec N hS) i) := by
      funext i
      rw [vec_uS hA hN, Pi.sub_apply, Pi.sub_apply, sub_eq_add_neg, dh_add, dh_neg,
        ← sub_eq_add_neg]
    rw [e, he, hmv, hh', zero_sub]
  rw [hv, hd, hz, vec_uS hA hN, dM_lM, neg_mulVec, mulVec_sub, hXe, mulVec_sub]
  simp only [mulVec_mulVec, Matrix.mul_assoc]
  abel

/-! ## The kernel `Q_A` -/

/-- `Q_A = -M_{1/U_A} L_A M_{U_A}`. -/
noncomputable def qM {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
  -(toep N (uS hA)⁻¹ * lM hA hN * toep N (uS hA))

/-- `∂_{h_ℓ} log U_A`. -/
noncomputable def qS {A : Diagram} (hA : IsConnectedSkew A) (ℓ : ℕ+) : PowerSeries HField :=
  dS ℓ (uS hA) * (uS hA)⁻¹

/-- **`∂_{h_ℓ} log U_A = Q_A e_ℓ`** (`eq:riccati`). -/
theorem qM_mulVec_eVec {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) (ℓ : ℕ+) :
    qM hA hN *ᵥ eVec N ℓ = vec N (qS hA ℓ) := by
  rw [qS, mul_comm, ← toep_mulVec_vec, vec_dS_uS hA hN, qM, neg_mulVec, mulVec_neg,
    ← mulVec_mulVec, ← mulVec_mulVec, eVec, toep_mulVec_vec (uS hA), mul_comm (uS hA)]

/-- `M_v`, the multiplication matrix of a column vector. -/
noncomputable def mcol (v : Fin (N + 1) → HField) : Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
  Matrix.of fun i j => if j ≤ i then v ⟨i.val - j.val, by omega⟩ else 0

theorem mcol_vec (f : PowerSeries HField) : mcol (vec N f) = toep N f := rfl

theorem mcol_add (v w : Fin (N + 1) → HField) : mcol (v + w) = mcol v + mcol w := by
  ext i j
  simp only [mcol, of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

theorem mcol_zero : mcol (0 : Fin (N + 1) → HField) = 0 := by
  ext i j
  simp [mcol]

/-- The bilinear form `P Z^ℓ R + P M_{R e_ℓ} - M_{R e_ℓ} P`. -/
noncomputable def bForm (ℓ : ℕ) (P R : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
  P * toep N (PowerSeries.X ^ ℓ) * R + P * mcol (R *ᵥ eVec N ℓ) - mcol (R *ᵥ eVec N ℓ) * P

theorem bForm_add_left (ℓ : ℕ) (P P' R : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) :
    bForm ℓ (P + P') R = bForm ℓ P R + bForm ℓ P' R := by
  simp only [bForm, Matrix.add_mul, Matrix.mul_add]
  abel

theorem bForm_add_right (ℓ : ℕ) (P R R' : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) :
    bForm ℓ P (R + R') = bForm ℓ P R + bForm ℓ P R' := by
  simp only [bForm, add_mulVec, mcol_add, Matrix.add_mul, Matrix.mul_add]
  abel

/-- **`∂_{h_ℓ} Q_A = Q_A Z^ℓ Q_A + [Q_A, M_{Q_A e_ℓ}]`** (`eq:riccati`). -/
theorem dM_qM {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) (ℓ : ℕ+) :
    dM ℓ (qM hA hN) = bForm ℓ (qM hA hN) (qM hA hN) := by
  rw [bForm, qM_mulVec_eVec, mcol_vec]
  set b := toep N (uS hA) with hb
  set a := toep N (uS hA)⁻¹ with ha
  set Mq := toep N (qS hA ℓ) with hMq
  set Z := toep N (PowerSeries.X ^ (ℓ : ℕ) : PowerSeries HField) with hZ
  set L := lM hA hN with hL
  have hba : b * a = 1 := by rw [hb, ha, toep_mul, uS_mul_inv, toep_one]
  have hab : a * b = 1 := by rw [hb, ha, toep_comm, toep_mul, uS_mul_inv, toep_one]
  have hdb : dM ℓ b = Mq * b := by
    rw [hb, hMq, dM_toep, toep_mul, qS]
    congr 1
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS hA), mul_one]
  have haMq : a * Mq = Mq * a := by rw [ha, hMq, toep_comm]
  have hbMq : Mq * b = b * Mq := by rw [hb, hMq, toep_comm]
  have hZb : b * Z = Z * b := by rw [hb, hZ, toep_comm]
  have hda : dM ℓ a = -(Mq * a) := by
    have h := congrArg (dM ℓ) hab
    rw [dM_mul, dM_one, hdb] at h
    have h' := congrArg (· * a) h
    simp only [Matrix.add_mul, Matrix.mul_assoc, hba, Matrix.mul_one, Matrix.zero_mul] at h'
    rw [eq_neg_iff_add_eq_zero, ← haMq]
    exact h'
  have hZZ : b * Z * a = Z := by rw [hZb, Matrix.mul_assoc, hba, Matrix.mul_one]
  have hq : qM hA hN = -(a * L * b) := rfl
  rw [hq, dM_neg, dM_mul, dM_mul, hda, dM_lM, hdb, ← hL, ← hZ]
  have key : a * (L * Z * L) * b = a * L * b * Z * (a * L * b) := by
    conv_lhs => rw [← hZZ]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.add_mul]
  rw [key, hbMq]
  simp only [Matrix.mul_assoc]
  abel

/-- `Q_A H = 0`. -/
theorem qM_mulVec_hS {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) :
    qM hA hN *ᵥ vec N hS = 0 := by
  rw [qM, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, toep_mulVec_vec (uS hA),
    mul_comm (uS hA), lM_mulVec_output, mulVec_zero, neg_zero]

/-- `Q_A T Q_A = -Q_A`. -/
theorem qM_toep_qM {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) :
    qM hA hN * toep N hS * qM hA hN = -qM hA hN := by
  have hZ : toep N (uS hA) * toep N hS * toep N (uS hA)⁻¹ = toep N hS := by
    rw [toep_comm (uS hA), Matrix.mul_assoc, toep_mul (uS hA), uS_mul_inv, toep_one,
      Matrix.mul_one]
  have h := (isProperInv_lM hA hN).mul_toep_mul
  simp only [qM, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  set a := toep N (uS hA)⁻¹
  set b := toep N (uS hA)
  set L := lM hA hN
  calc a * L * b * toep N hS * (a * L * b)
      = a * (L * (b * toep N hS * a) * L) * b := by simp only [Matrix.mul_assoc]
    _ = a * L * b := by rw [hZ, h]

/-- The head row of `Q_A` vanishes. -/
theorem qM_zero_row {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) (j : Fin (N + 1)) :
    qM hA hN 0 j = 0 := by
  have hrow : ∀ x, (toep N (uS hA)⁻¹ * lM hA hN) 0 x = 0 := by
    intro x
    rw [mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : z = 0
    · rw [(isProperInv_lM hA hN).row_eq_zero (y := z) (by simp [hz]), mul_zero]
    · have : toep N (uS hA)⁻¹ 0 z = 0 := by
        simp only [toep, of_apply]
        exact ite_eq_right fun h => hz (le_antisymm h (Fin.zero_le z))
      rw [this, zero_mul]
  rw [qM, Matrix.neg_apply, mul_apply, Finset.sum_eq_zero fun x _ => by rw [hrow, zero_mul],
    neg_zero]

/-! ## `H_W`, `C_A` and turning -/

/-- `H_W = J M_W`. -/
noncomputable def hankelW (N : ℕ) (w : PowerSeries HField) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
  (toep N w).submatrix Fin.rev id

/-- `H_W^{-1} = M_{1/W} J`. -/
noncomputable def hankelInv (N : ℕ) (w : PowerSeries HField) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
  (toep N w⁻¹).submatrix id Fin.rev

theorem hankelInv_mul {w : PowerSeries HField} (hw : PowerSeries.constantCoeff w ≠ 0) :
    hankelInv N w * hankelW N w = 1 := by
  have : hankelInv N w * hankelW N w = toep N w⁻¹ * toep N w := by
    have := Matrix.submatrix_mul_equiv (toep N w⁻¹) (toep N w) id Fin.revPerm id
    simpa [hankelInv, hankelW, Fin.revPerm] using this
  rw [this, toep_mul, PowerSeries.inv_mul_cancel _ hw, toep_one]

theorem hankelW_mul_inv {w : PowerSeries HField} (hw : PowerSeries.constantCoeff w ≠ 0) :
    hankelW N w * hankelInv N w = 1 :=
  mul_eq_one_comm.mp (hankelInv_mul hw)

/-- `W = U_A U_{A*}`. -/
noncomputable def wS {A : Diagram} (hA : IsConnectedSkew A) : PowerSeries HField :=
  uS hA * uS (isConnectedSkew_rotate hA)

theorem coeff_wS {A : Diagram} (hA : IsConnectedSkew A) (n : ℕ) :
    coeff n (wS hA) = pairedW hA n := by
  rw [wS, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, pairedW]
  simp [uS]

theorem constantCoeff_wS {A : Diagram} (hA : IsConnectedSkew A) :
    PowerSeries.constantCoeff (wS hA) ≠ 0 := by
  rw [wS, map_mul]
  exact mul_ne_zero (constantCoeff_uS _) (constantCoeff_uS _)

/-- **`C_A = Q_A H_W^{-1}`** (`eq:individual`). -/
noncomputable def cM {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
  qM hA hN * hankelInv N (wS hA)

/-- `C_A = -M_{1/U_A} L_A M_{1/U_{A*}} J` (`eq:individual`). -/
theorem cM_eq {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) :
    cM hA hN = -(toep N (uS hA)⁻¹ * lM hA hN
      * toep N (uS (isConnectedSkew_rotate hA))⁻¹).submatrix id Fin.rev := by
  have e : hankelInv N (wS hA) = (toep N (wS hA)⁻¹).submatrix id Fin.rev := rfl
  have hmul : ∀ M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField,
      M * (toep N (wS hA)⁻¹).submatrix id Fin.rev
        = (M * toep N (wS hA)⁻¹).submatrix id Fin.rev := fun M => rfl
  have huw : toep N (uS hA) * toep N (wS hA)⁻¹
      = toep N (uS (isConnectedSkew_rotate hA))⁻¹ := by
    rw [toep_mul, wS, PowerSeries.mul_inv_rev, mul_comm (uS (isConnectedSkew_rotate hA))⁻¹,
      ← mul_assoc, uS_mul_inv, one_mul]
  rw [cM, e, hmul, qM, Matrix.neg_mul, Matrix.mul_assoc _ (toep N (uS hA)), huw]
  rfl

theorem rotate_rotate_uS {A : Diagram} (hA : IsConnectedSkew A) :
    uS (isConnectedSkew_rotate (isConnectedSkew_rotate hA)) = uS hA := by
  have : ∀ (B : Diagram) (hB : IsConnectedSkew B), B = A → uS hB = uS hA := by
    intro B hB e; subst e; rfl
  exact this _ _ (rotate_rotate (D := A))

/-- `L_{A*} = J L_A^t J`. -/
theorem lM_rotate {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    (hN' : span (rotate A) = N) :
    lM (isConnectedSkew_rotate hA) hN' = (lM hA hN)ᵀ.submatrix Fin.rev Fin.rev := by
  have h := isProperInv_lM hA hN
  refine (isProperInv_lM (isConnectedSkew_rotate hA) hN').unique ?_
  have hrev : ∀ i : Fin (N + 1), i.rev.val = N - i.val := fun i => by
    rw [Fin.val_rev]; omega
  have memY : ∀ y : Fin (N + 1), y.val ∈ boundaryY (rotate A) ↔ y.rev.val ∈ boundaryX A := by
    intro y
    rw [mem_boundaryY_rotate hA, hrev, hN]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have memX : ∀ y : Fin (N + 1), y.val ∈ boundaryX (rotate A) ↔ y.rev.val ∈ boundaryY A := by
    intro y
    rw [mem_boundaryX_rotate hA, hrev, hN]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have ne0 : ∀ y : Fin (N + 1), y.val ≠ 0 ↔ y.rev.val ≠ N := fun y => by rw [hrev]; omega
  have neN : ∀ y : Fin (N + 1), y.val ≠ N ↔ y.rev.val ≠ 0 := fun y => by rw [hrev]; omega
  have swap1 : (lM hA hN)ᵀ.submatrix Fin.rev Fin.rev * toep N hS
      = (toep N hS * lM hA hN)ᵀ.submatrix Fin.rev Fin.rev := by
    ext i j
    simp only [mul_apply, submatrix_apply, transpose_apply]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
    rw [Fin.revPerm_apply, toep_rev, mul_comm]
  have swap2 : toep N hS * (lM hA hN)ᵀ.submatrix Fin.rev Fin.rev
      = (lM hA hN * toep N hS)ᵀ.submatrix Fin.rev Fin.rev := by
    ext i j
    simp only [mul_apply, submatrix_apply, transpose_apply]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
    rw [Fin.revPerm_apply, toep_rev, mul_comm]
  have one_rev : ∀ i j : Fin (N + 1),
      (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) j.rev i.rev
        = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) i j := fun i j => by
    simp only [one_apply, Fin.rev_inj, eq_comm]
  refine ⟨fun y x hne => ?_, fun y y' h1 h2 h3 h4 => ?_, fun x x' h1 h2 h3 h4 => ?_⟩
  · have := h.support _ _ hne
    exact ⟨⟨(memY y).mpr this.2.1, (ne0 y).mpr this.2.2⟩,
      ⟨(memX x).mpr this.1.1, (neN x).mpr this.1.2⟩⟩
  · rw [swap1]
    change (toep N hS * lM hA hN) y'.rev y.rev = _
    rw [h.right _ _ ((memY y').mp h3) ((ne0 y').mp h4) ((memY y).mp h1) ((ne0 y).mp h2), one_rev]
  · rw [swap2]
    change (lM hA hN * toep N hS) x'.rev x.rev = _
    rw [h.left _ _ ((memX x').mp h3) ((neN x').mp h4) ((memX x).mp h1) ((neN x).mp h2), one_rev]

/-- **`C_{A*} = C_A^t`.** -/
theorem cM_rotate {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    (hN' : span (rotate A) = N) :
    cM (isConnectedSkew_rotate hA) hN' = (cM hA hN)ᵀ := by
  rw [cM_eq hA hN, cM_eq (isConnectedSkew_rotate hA) hN', rotate_rotate_uS hA, lM_rotate hA hN,
    transpose_neg]
  refine congrArg Neg.neg ?_
  generalize (uS hA)⁻¹ = a
  generalize (uS (isConnectedSkew_rotate hA))⁻¹ = a'
  have hT : ∀ f : PowerSeries HField, toep N f = (toep N f)ᵀ.submatrix Fin.rev Fin.rev := by
    intro f
    ext i j
    rw [submatrix_apply, transpose_apply, toep_rev]
  have hmul : ∀ X Y : Matrix (Fin (N + 1)) (Fin (N + 1)) HField,
      X.submatrix Fin.rev Fin.rev * Y.submatrix Fin.rev Fin.rev
        = (X * Y).submatrix Fin.rev Fin.rev := fun X Y => by
    have := Matrix.submatrix_mul_equiv X Y Fin.rev Fin.revPerm Fin.rev
    simpa [Fin.revPerm] using this
  have e : toep N a' * (lM hA hN)ᵀ.submatrix Fin.rev Fin.rev * toep N a
      = (toep N a * lM hA hN * toep N a')ᵀ.submatrix Fin.rev Fin.rev := by
    conv_lhs => rw [hT a', hT a]
    rw [hmul, hmul, transpose_mul, transpose_mul, Matrix.mul_assoc]
  rw [e]
  ext i j
  simp only [submatrix_apply, transpose_apply, id_eq, Fin.rev_rev]

end SkewExistenceAyb
