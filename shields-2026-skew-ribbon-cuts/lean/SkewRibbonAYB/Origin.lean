/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/Origin.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.Polarized
import SkewRibbonAYB.PrivatePeriodDefs
import SkewRibbonAYB.OriginTau
import SkewRibbonAYB.OriginValues

/-!
# The constant and linear equations at the origin

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:two-readings`, subsection
"The constant and linear equations" (`eq:cyclic`, `eq:linear-slice`, `eq:linear`).

For cut sets `S, S'` of weight `N` with equal ribbon Schur functions, evaluation at the origin of
the proper generators (`evO`) sends `X = D_a H_W⁻¹` and `Y = D_b H_W⁻¹` of
`lem:polarized-readings` to the constant matrices supported on `i + j = N` with entries
`a_i, b_i` (`Xorigin_apply`, `Yorigin_apply`; `Qmat_origin` and `Rvec_origin` in
`OriginValues`).  The first derivative `∂_{h_t}` at the origin has entries `L_f(t, i) / 2` on
`i + j = N + t` (`ddM_X_entry`, `ddM_Y_entry`: `eq:linear-slice`), from `eq:inclusive` and the
logarithmic derivative of `W`.  The coefficient of `eq:ayb` at `i + j + k = 2 N` is `eq:cyclic`
(`cyclic_nat`, `cyclic_identity`), and its derivative at `i + j + k = 2 N + t` is `eq:linear`
(`linear_nat`).  `aybIdentities` assembles the structure `AybIdentities N S S'` consumed by
`private_period`; the oddness, nonvanishing and disjointness of the contrasts `a = c - d`,
`b = c - d(-·)` are in `OriginTau`.  Sorry-free.
-/

open scoped Matrix

namespace SkewRibbonAYB

open Matrix Finset SkewRibbonCoarsenings

namespace Origin

section Evaluation

variable {N : ℕ}

/-- Evaluation at the origin of the proper generators: every `h_j`, `j > 0`, is sent to zero. -/
noncomputable def evO : Lam →+* ℤ := MvPolynomial.constantCoeff

theorem evO_hgen_zero : (evO ∘ hgen) 0 = 1 := by simp [evO, hgen]

theorem evO_hgen_pos (j : ℕ) (hj : 0 < j) : (evO ∘ hgen) j = 0 := by
  simp only [Function.comp, evO, hgen, dite_eq_left hj]
  exact MvPolynomial.constantCoeff_X (R := ℤ) _

theorem evO_Qmat (U : CutList N) : (Qmat hgen U).map evO = -Matrix.diagonal (cutBit U) := by
  rw [map_Qmat evO hgen_zero, ← cutDiag_eq]
  exact Qmat_origin evO_hgen_zero (fun j hj _ => evO_hgen_pos j hj) U

theorem evO_Rvec (U : CutList N) : evO ∘ Rvec hgen U = unitVec 0 := by
  rw [map_Rvec evO hgen_zero]
  exact Rvec_origin evO_hgen_zero (fun j hj _ => evO_hgen_pos j hj) U

theorem evO_Wvec (U : CutList N) : evO ∘ Wvec U = unitVec 0 := by
  unfold Wvec Lvec
  rw [map_serMul, evO_Rvec, evO_Rvec, serMul_unitVec_zero_left]

theorem evO_recip_Wvec (U : CutList N) : evO ∘ recipVec (Wvec U) = unitVec 0 := by
  rw [map_recipVec evO (Wvec_zero U), evO_Wvec, recipVec_unitVec_zero]

theorem Jm_map {K K' : Type*} [CommRing K] [CommRing K'] (f : K →+* K') :
    (Jm : Mat N K).map f = Jm := by
  ext i j
  simp only [Matrix.map_apply, Jm_apply]
  split_ifs <;> simp

theorem evO_HWinv (U : CutList N) : (HWinv (Wvec U)).map evO = Jm := by
  unfold HWinv
  rw [Matrix.map_mul, map_mulMat, evO_recip_Wvec, mulMat_unitVec_zero, Jm_map, Matrix.one_mul]

end Evaluation

section Derivative

variable {N : ℕ}

/-- The partial derivative `∂_{h_t}` of `Λ_ℤ`, `t > 0`. -/
noncomputable abbrev dT {t : ℕ} (ht0 : 0 < t) : Derivation ℤ Lam Lam :=
  MvPolynomial.pderiv (⟨t, ht0⟩ : ℕ+)

/-- The first-order part at the origin of a matrix over `Λ_ℤ` in the direction `h_t`:
apply `∂_{h_t}` to every entry, then evaluate at the origin. -/
noncomputable def ddM {t : ℕ} (ht0 : 0 < t) {I J : Type*} (A : Matrix I J Lam) : Matrix I J ℤ :=
  (matrixDerivative (dT ht0) A).map evO

variable {t : ℕ} (ht0 : 0 < t)

theorem ddM_mul {I J L : Type*} [Fintype J] (A : Matrix I J Lam) (B : Matrix J L Lam) :
    ddM ht0 (A * B) = ddM ht0 A * B.map evO + A.map evO * ddM ht0 B := by
  unfold ddM
  rw [matrixDerivative_mul, Matrix.map_add evO (map_add evO), Matrix.map_mul, Matrix.map_mul]

theorem ddM_Jm : ddM ht0 (Jm : Mat N Lam) = 0 := by
  unfold ddM; rw [matrixDerivative_Jm]; ext i j; simp

theorem ddM_mulMat (v : Fin (N + 1) → Lam) :
    ddM ht0 (mulMat v) = mulMat (evO ∘ vecDerivative (dT ht0) v) := by
  unfold ddM; rw [matrixDerivative_mulMat, map_mulMat]

/-- `∂_t W` at the origin: `-(1_{C_U}(t) + 1_{C_{U*}}(t)) e_t`. -/
theorem evO_deriv_Wvec (U : CutList N) (htN : t < N) :
    evO ∘ vecDerivative (dT ht0) (Wvec U) =
      (-(cutBit U ⟨t, by omega⟩ + cutBit U.rev ⟨t, by omega⟩)) • unitVec ⟨t, by omega⟩ := by
  rw [vecDerivative_Wvec U ht0 htN, map_serMul, evO_Wvec, serMul_unitVec_zero_left, map_mulVec,
    map_unitVec, Matrix.map_add evO (map_add evO), evO_Qmat, evO_Qmat]
  ext i
  simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.mulVec_diagonal, Pi.add_apply,
    Pi.neg_apply, Pi.smul_apply, unitVec, Pi.single_apply, smul_eq_mul]
  by_cases h : i = ⟨t, by omega⟩
  · subst h; simp; ring
  · simp [h]

/-- `∂_t` of `1 / W` at the origin: `(1_{C_U}(t) + 1_{C_{U*}}(t)) e_t`. -/
theorem evO_deriv_recip (U : CutList N) (htN : t < N) :
    evO ∘ vecDerivative (dT ht0) (recipVec (Wvec U)) =
      (cutBit U ⟨t, by omega⟩ + cutBit U.rev ⟨t, by omega⟩) • unitVec ⟨t, by omega⟩ := by
  have h1 := serMul_recipVec_left (Wvec_zero U)
  have h2 := congrArg (vecDerivative (dT ht0)) h1
  rw [vecDerivative_serMul, vecDerivative_unitVec] at h2
  have h3 := congrArg (fun v => evO ∘ v) h2
  rw [comp_add evO, map_serMul, map_serMul, evO_Wvec, evO_recip_Wvec, serMul_unitVec_zero_right,
    serMul_unitVec_zero_left, evO_deriv_Wvec ht0 U htN] at h3
  have h4 : (evO ∘ (0 : Fin (N + 1) → Lam)) = 0 := by funext i; simp
  rw [h4] at h3
  have := eq_neg_of_add_eq_zero_left h3
  rw [this, neg_smul, neg_neg]

theorem ddM_HWinv (U : CutList N) (htN : t < N) :
    ddM ht0 (HWinv (Wvec U)) =
      (cutBit U ⟨t, by omega⟩ + cutBit U.rev ⟨t, by omega⟩) •
        ((shiftMat ⟨t, by omega⟩ : Mat N ℤ) * Jm) := by
  unfold HWinv
  rw [ddM_mul, ddM_Jm, ddM_mulMat, evO_deriv_recip ht0 U htN, mulMat_smul, Jm_map, Matrix.mul_zero,
    add_zero, Matrix.smul_mul]
  rfl

end Derivative

section Entries

variable {N : ℕ}

theorem map_Bmat {K K' : Type*} [CommRing K] [CommRing K'] (f : K →+* K')
    (p : Fin (N + 1) → K) (A₁ A₂ : Mat N K) :
    (Bmat p A₁ A₂).map f = Bmat (f ∘ p) (A₁.map f) (A₂.map f) := by
  have key : ∀ X : Mat N K, X.map f = f.mapMatrix X := fun _ => rfl
  have k0 : f.mapMatrix (mulMat p) = mulMat (f ∘ p) := by rw [← key, map_mulMat]
  have k1 : f.mapMatrix (mulMat (A₂ *ᵥ p)) = mulMat (f.mapMatrix A₂ *ᵥ (f ∘ p)) := by
    rw [← key, map_mulMat, map_mulVec, key]
  have k2 : f.mapMatrix (mulMat (A₁ *ᵥ p)) = mulMat (f.mapMatrix A₁ *ᵥ (f ∘ p)) := by
    rw [← key, map_mulMat, map_mulVec, key]
  unfold Bmat
  simp only [key, map_add, map_sub, map_mul, k0, k1, k2]

theorem Bmat_diag_apply (α β : Fin (N + 1) → ℤ) (t r s : Fin (N + 1)) :
    Bmat (unitVec t) (Matrix.diagonal α) (Matrix.diagonal β) r s =
      if (r : ℕ) = s + t then
        α r * β s + β r * α s + β t * (α r - α s) + α t * (β r - β s) else 0 := by
  have e1 : (Matrix.diagonal β *ᵥ unitVec t : Fin (N + 1) → ℤ) = β t • unitVec t := by
    ext i
    simp only [Matrix.mulVec_diagonal, unitVec, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : i = t
    · subst h; simp
    · simp [h]
  have e2 : (Matrix.diagonal α *ᵥ unitVec t : Fin (N + 1) → ℤ) = α t • unitVec t := by
    ext i
    simp only [Matrix.mulVec_diagonal, unitVec, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : i = t
    · subst h; simp
    · simp [h]
  unfold Bmat
  rw [e1, e2, mulMat_smul, mulMat_smul]
  have hs : (mulMat (unitVec t) : Mat N ℤ) = shiftMat t := rfl
  rw [hs]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_assoc, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul, shiftMat_apply,
    smul_eq_mul]
  split_ifs <;> ring

/-- `D = Q_G - Q_F` at the origin is the diagonal matrix of `1_{C_F} - 1_{C_G}`. -/
theorem evO_D (UF UG : CutList N) :
    (Qmat hgen UG - Qmat hgen UF).map evO =
      Matrix.diagonal (fun r => cutBit UF r - cutBit UG r) := by
  have e : (Qmat hgen UG - Qmat hgen UF).map evO =
      (Qmat hgen UG).map evO - (Qmat hgen UF).map evO := by
    ext r s; simp [Matrix.map_apply]
  rw [e, evO_Qmat, evO_Qmat]
  ext r s
  by_cases h : r = s
  · subst h; simp; ring
  · simp [h]

theorem evO_X_apply (UF UG : CutList N) (fF fG : ℕ → ℤ)
    (hF : ∀ r : Fin (N + 1), cutBit UF r = fF r) (hG : ∀ r : Fin (N + 1), cutBit UG r = fG r)
    (i j : Fin (N + 1)) :
    ((Qmat hgen UG - Qmat hgen UF) * HWinv (Wvec UF)).map evO i j =
      if (i : ℕ) + j = N then fF i - fG i else 0 := by
  rw [Matrix.map_mul, evO_HWinv, evO_D, Matrix.diagonal_mul, Jm_apply]
  by_cases h : i.rev = j
  · rw [ite_eq_left h, ite_eq_left (rev_val_eq.mp h), hF, hG]; ring
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (rev_val_eq.mpr h'))]; ring

variable {t : ℕ} (ht0 : 0 < t)

theorem evO_smul_two {I J : Type*} (A : Matrix I J Lam) :
    ((2 : Lam) • A).map evO = (2 : ℤ) • A.map evO := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_ofNat]

theorem ddM_D_two (UF UG : CutList N) (htN : t < N)
    (hB : (2 : Lam) • matrixDerivative (dT ht0) (Qmat hgen UG - Qmat hgen UF) =
      Bmat (unitVec ⟨t, by omega⟩) (Qmat hgen UF + Qmat hgen UF.rev)
        (Qmat hgen UG - Qmat hgen UF)) :
    (2 : ℤ) • ddM ht0 (Qmat hgen UG - Qmat hgen UF) =
      Bmat (unitVec ⟨t, by omega⟩)
        (Matrix.diagonal fun r => -(cutBit UF r + cutBit UF.rev r))
        (Matrix.diagonal fun r => cutBit UF r - cutBit UG r) := by
  have h1 := congrArg (fun A : Mat N Lam => A.map evO) hB
  rw [evO_smul_two, map_Bmat, map_unitVec, Matrix.map_add evO (map_add evO), evO_Qmat, evO_Qmat,
    evO_D] at h1
  unfold ddM
  rw [h1]
  congr 1
  ext r s
  by_cases h : r = s
  · subst h; simp; ring
  · simp [h]

theorem ddM_X_apply (UF UG : CutList N) (htN : t < N)
    (hB : (2 : Lam) • matrixDerivative (dT ht0) (Qmat hgen UG - Qmat hgen UF) =
      Bmat (unitVec ⟨t, by omega⟩) (Qmat hgen UF + Qmat hgen UF.rev)
        (Qmat hgen UG - Qmat hgen UF))
    (fF fFr fG : ℕ → ℤ) (hF : ∀ r : Fin (N + 1), cutBit UF r = fF r)
    (hFr : ∀ r : Fin (N + 1), cutBit UF.rev r = fFr r)
    (hG : ∀ r : Fin (N + 1), cutBit UG r = fG r) (i j : Fin (N + 1)) :
    2 * ddM ht0 ((Qmat hgen UG - Qmat hgen UF) * HWinv (Wvec UF)) i j =
      if (i : ℕ) + j = N + t then
        (-(fF i + fFr i)) * (fF (i - t) - fG (i - t)) +
          (fF i - fG i) * (-(fF (i - t) + fFr (i - t))) +
          (fF t - fG t) * ((-(fF i + fFr i)) - (-(fF (i - t) + fFr (i - t)))) +
          (-(fF t + fFr t)) * ((fF i - fG i) - (fF (i - t) - fG (i - t))) +
          2 * (fF t + fFr t) * (fF i - fG i)
      else 0 := by
  have hD := ddM_D_two ht0 UF UG htN hB
  rw [ddM_mul, evO_HWinv, evO_D, ddM_HWinv ht0 UF htN, Matrix.add_apply, mul_add]
  have h1 : 2 * ((ddM ht0 (Qmat hgen UG - Qmat hgen UF) * (Jm : Mat N ℤ) : Mat N ℤ) i j) =
      Bmat (unitVec ⟨t, by omega⟩) (Matrix.diagonal fun r => -(cutBit UF r + cutBit UF.rev r))
        (Matrix.diagonal fun r => cutBit UF r - cutBit UG r) i j.rev := by
    rw [← hD]; simp [mul_Jm_apply, Matrix.smul_apply]
  rw [h1, Bmat_diag_apply]
  simp only [Matrix.diagonal_mul, Matrix.smul_apply, mul_Jm_apply, shiftMat_apply, smul_eq_mul]
  by_cases hij : (i : ℕ) = (j.rev : ℕ) + t
  · have hr := rev_val j
    have hsum : (i : ℕ) + j = N + t := by omega
    have hs : (j.rev : ℕ) = (i : ℕ) - t := by omega
    rw [ite_eq_left hij, ite_eq_left hij, ite_eq_left hsum]
    simp only [hF, hFr, hG, hs]
    ring
  · have hr := rev_val j
    have hsum : ¬ (i : ℕ) + j = N + t := by omega
    rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right hsum]
    ring

end Entries


section ExtSums

variable {N : ℕ}

theorem matExt_map {K K' : Type*} [CommRing K] [CommRing K'] (g : K → K') (hg : g 0 = 0)
    (X : Mat N K) (i j : ℕ) : matExt (X.map g) i j = g (matExt X i j) := by
  unfold matExt
  by_cases h : i < N + 1 ∧ j < N + 1
  · rw [dite_eq_left h, dite_eq_left h]; rfl
  · rw [dite_eq_right h, dite_eq_right h, hg]

theorem matExt_of_apply {M : Mat N ℤ} {P : ℕ} {φ : ℕ → ℤ}
    (h : ∀ i j : Fin (N + 1), M i j = if (i : ℕ) + j = P then φ i else 0) (r s : ℕ) :
    matExt M r s = if r + s = P ∧ r ≤ N ∧ s ≤ N then φ r else 0 := by
  by_cases hrs : r < N + 1 ∧ s < N + 1
  · have h1 := h ⟨r, hrs.1⟩ ⟨s, hrs.2⟩
    simp only [matExt, dite_eq_left hrs, h1]
    split_ifs <;> first | rfl | omega
  · simp only [matExt, dite_eq_right hrs]
    rw [ite_eq_right (fun h' => hrs ⟨by omega, by omega⟩)]

theorem aybPC_support {X Y : Mat N ℤ} {P Q : ℕ} {x y : ℕ → ℤ}
    (hX : ∀ r b : ℕ, matExt X r b = if r + b = P then x r else 0)
    (hY : ∀ r k : ℕ, matExt Y r k = if r + k = Q then y r else 0) (i j k : ℕ) :
    aybPC X Y i j k =
      if i ≤ P ∧ P - i ≤ j ∧ i + j + k = P + Q then x i * y (i + j - P) else 0 := by
  unfold aybPC
  by_cases hc : i ≤ P ∧ P - i ≤ j
  · rw [Finset.sum_eq_single (P - i)]
    · rw [hX, hY, ite_eq_left (by omega)]
      by_cases hq : i + j + k = P + Q
      · rw [ite_eq_left (by omega : j - (P - i) + k = Q), ite_eq_left ⟨hc.1, hc.2, hq⟩]
        congr 2; omega
      · rw [ite_eq_right (by omega), ite_eq_right (fun h => hq h.2.2)]; simp
    · intro b _ hb
      rw [hX, ite_eq_right (by omega)]; simp
    · intro h; exfalso; apply h; rw [Finset.mem_range]; omega
  · rw [ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩)]
    apply Finset.sum_eq_zero
    intro b hb
    rw [hX, ite_eq_right]
    · simp
    · intro hib; exact hc ⟨by omega, by have := Finset.mem_range.mp hb; omega⟩

theorem aybPD_support {X Y : Mat N ℤ} {P Q : ℕ} {x y : ℕ → ℤ}
    (hX : ∀ r b : ℕ, matExt X r b = if r + b = P then x r else 0)
    (hY : ∀ r k : ℕ, matExt Y r k = if r + k = Q then y r else 0) (i j k : ℕ) :
    aybPD X Y i j k =
      if j ≤ P ∧ P - j ≤ i ∧ i + j + k = P + Q then x (P - j) * y k else 0 := by
  unfold aybPD
  by_cases hc : j ≤ P ∧ P - j ≤ i
  · rw [Finset.sum_eq_single (P - j)]
    · rw [hX, hY, ite_eq_left (by omega)]
      by_cases hq : i + j + k = P + Q
      · rw [ite_eq_left (by omega : k + (i - (P - j)) = Q), ite_eq_left ⟨hc.1, hc.2, hq⟩]
      · rw [ite_eq_right (by omega), ite_eq_right (fun h => hq h.2.2)]; simp
    · intro b _ hb
      rw [hX, ite_eq_right (by omega)]; simp
    · intro h; exfalso; apply h; rw [Finset.mem_range]; omega
  · rw [ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩)]
    apply Finset.sum_eq_zero
    intro b hb
    rw [hX, ite_eq_right]
    · simp
    · intro hib; exact hc ⟨by omega, by have := Finset.mem_range.mp hb; omega⟩

theorem ddM_eq_map {t : ℕ} (ht0 : 0 < t) {I J : Type*} (A : Matrix I J Lam) :
    ddM ht0 A = A.map (fun p => evO (dT ht0 p)) := by
  unfold ddM matrixDerivative
  rw [Matrix.map_map]
  rfl

theorem matExt_ddM {t : ℕ} (ht0 : 0 < t) (X : Mat N Lam) (i j : ℕ) :
    matExt (ddM ht0 X) i j = evO (dT ht0 (matExt X i j)) := by
  rw [ddM_eq_map, matExt_map _ (by simp)]

theorem aybPC_map (X Y : Mat N Lam) (i j k : ℕ) :
    evO (aybPC X Y i j k) = aybPC (X.map evO) (Y.map evO) i j k := by
  unfold aybPC
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, matExt_map evO (map_zero evO), matExt_map evO (map_zero evO)]

theorem aybPD_map (X Y : Mat N Lam) (i j k : ℕ) :
    evO (aybPD X Y i j k) = aybPD (X.map evO) (Y.map evO) i j k := by
  unfold aybPD
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, matExt_map evO (map_zero evO), matExt_map evO (map_zero evO)]

theorem aybPC_deriv {t : ℕ} (ht0 : 0 < t) (X Y : Mat N Lam) (i j k : ℕ) :
    evO (dT ht0 (aybPC X Y i j k)) =
      aybPC (X.map evO) (ddM ht0 Y) i j k + aybPC (ddM ht0 X) (Y.map evO) i j k := by
  unfold aybPC
  rw [map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
    matExt_ddM, matExt_ddM, matExt_map evO (map_zero evO), matExt_map evO (map_zero evO)]
  ring

theorem aybPD_deriv {t : ℕ} (ht0 : 0 < t) (X Y : Mat N Lam) (i j k : ℕ) :
    evO (dT ht0 (aybPD X Y i j k)) =
      aybPD (X.map evO) (ddM ht0 Y) i j k + aybPD (ddM ht0 X) (Y.map evO) i j k := by
  unfold aybPD
  rw [map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
    matExt_ddM, matExt_ddM, matExt_map evO (map_zero evO), matExt_map evO (map_zero evO)]
  ring

theorem aybSum_map (X Y : Mat N Lam) (i j k : ℕ) :
    evO (aybSum X Y i j k) = aybSum (X.map evO) (Y.map evO) i j k := by
  simp only [aybSum, map_add, aybPC_map, aybPD_map]

theorem aybSum_deriv {t : ℕ} (ht0 : 0 < t) (X Y : Mat N Lam) (i j k : ℕ) :
    evO (dT ht0 (aybSum X Y i j k)) =
      aybSum (X.map evO) (ddM ht0 Y) i j k + aybSum (ddM ht0 X) (Y.map evO) i j k := by
  simp only [aybSum, map_add, aybPC_deriv, aybPD_deriv]
  ring

end ExtSums

section Assembly

variable {N : ℕ} {S S' : Finset ℕ}

theorem matExt_smul (c : ℤ) (X : Mat N ℤ) (i j : ℕ) :
    matExt (c • X) i j = c * matExt X i j := by
  unfold matExt
  by_cases h : i < N + 1 ∧ j < N + 1
  · rw [dite_eq_left h, dite_eq_left h]; simp
  · rw [dite_eq_right h, dite_eq_right h]; simp

theorem aybSum_smul_left (c : ℤ) (X Y : Mat N ℤ) (i j k : ℕ) :
    aybSum (c • X) Y i j k = c * aybSum X Y i j k := by
  have hD : ∀ i j k, aybPD (c • X) Y i j k = c * aybPD X Y i j k := by
    intro i j k
    unfold aybPD; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [matExt_smul]; ring
  have hC' : ∀ i j k, aybPC (c • X) Y i j k = c * aybPC X Y i j k := by
    intro i j k
    unfold aybPC; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [matExt_smul]; ring
  simp only [aybSum, hC', hD]
  ring

theorem aybSum_smul_right (c : ℤ) (X Y : Mat N ℤ) (i j k : ℕ) :
    aybSum X (c • Y) i j k = c * aybSum X Y i j k := by
  have hD : ∀ i j k, aybPD X (c • Y) i j k = c * aybPD X Y i j k := by
    intro i j k
    unfold aybPD; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [matExt_smul]; ring
  have hC' : ∀ i j k, aybPC X (c • Y) i j k = c * aybPC X Y i j k := by
    intro i j k
    unfold aybPC; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [matExt_smul]; ring
  simp only [aybSum, hC', hD]
  ring

theorem aybSum_support {X Y : Mat N ℤ} {P Q : ℕ} {x y : ℕ → ℤ}
    (hX : ∀ r b : ℕ, matExt X r b = if r + b = P then x r else 0)
    (hY : ∀ r k : ℕ, matExt Y r k = if r + k = Q then y r else 0)
    {i j k : ℕ} (hi : i ≤ P) (hj : j ≤ P) (hk : k ≤ P) (hi' : i ≤ Q) (hj' : j ≤ Q) (hk' : k ≤ Q)
    (hs : i + j + k = P + Q) :
    aybSum X Y i j k = x i * y (i + j - P) + x j * y (j + k - P) + x k * y (k + i - P) +
      (x (P - j) * y k + x (P - k) * y i + x (P - i) * y j) := by
  have c1 : i ≤ P ∧ P - i ≤ j ∧ i + j + k = P + Q := ⟨hi, by omega, hs⟩
  have c2 : j ≤ P ∧ P - j ≤ k ∧ j + k + i = P + Q := ⟨hj, by omega, by omega⟩
  have c3 : k ≤ P ∧ P - k ≤ i ∧ k + i + j = P + Q := ⟨hk, by omega, by omega⟩
  have d1 : j ≤ P ∧ P - j ≤ i ∧ i + j + k = P + Q := ⟨hj, by omega, hs⟩
  have d2 : k ≤ P ∧ P - k ≤ j ∧ j + k + i = P + Q := ⟨hk, by omega, by omega⟩
  have d3 : i ≤ P ∧ P - i ≤ k ∧ k + i + j = P + Q := ⟨hi, by omega, by omega⟩
  unfold aybSum
  rw [aybPC_support hX hY, aybPC_support hX hY, aybPC_support hX hY, aybPD_support hX hY,
    aybPD_support hX hY, aybPD_support hX hY, ite_eq_left c1, ite_eq_left c2, ite_eq_left c3,
    ite_eq_left d1, ite_eq_left d2, ite_eq_left d3]

theorem contr_natCast_sub {f : ZMod N → ℤ} (hf : IsOdd f) {k : ℕ} (hk : k ≤ N) :
    f ((N - k : ℕ) : ZMod N) = -f (k : ZMod N) := by
  rw [← neg_natCast_eq hk]; exact hf _

theorem sliceL_eq_zero_of (v f : ZMod N → ℤ) (t r : ℕ) (h : ¬ (t < r ∧ r < N)) :
    sliceL v f t r = 0 := by
  unfold sliceL; rw [ite_eq_right h]

/-- The values of `X` and `Y` at the origin, as functions of the ribbon data: `X` has entry `a_i`
at `(i, N - i)` and `Y` has entry `b_i`. -/
theorem Xorigin_apply (hS : IsCutSet N S) (hS' : IsCutSet N S') (i j : Fin (N + 1)) :
    (Xmat (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS')).map evO i j =
      if (i : ℕ) + j = N then contrA (cutInd N S) (cutInd N S') ((i : ℕ) : ZMod N) else 0 :=
  evO_X_apply _ _ (fun n => cutInd N S (n : ZMod N)) (fun n => cutInd N S' (n : ZMod N))
    (fun r => cutBit_ofFinset hS r) (fun r => cutBit_ofFinset hS' r) i j

theorem Yorigin_apply (hS : IsCutSet N S) (hS' : IsCutSet N S') (i j : Fin (N + 1)) :
    (Ymat (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS')).map evO i j =
      if (i : ℕ) + j = N then contrB (cutInd N S) (cutInd N S') ((i : ℕ) : ZMod N) else 0 :=
  evO_X_apply _ _ (fun n => cutInd N S (n : ZMod N)) (fun n => cutInd N S' (-(n : ZMod N)))
    (fun r => cutBit_ofFinset hS r) (fun r => cutBit_rev_ofFinset hS' r) i j

theorem matExt_Xorigin (hS : IsCutSet N S) (hS' : IsCutSet N S') (r s : ℕ) :
    matExt ((Xmat (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS')).map evO) r s =
      if r + s = N then contrA (cutInd N S) (cutInd N S') (r : ZMod N) else 0 := by
  rw [matExt_of_apply (φ := fun n : ℕ => contrA (cutInd N S) (cutInd N S') (n : ZMod N)) (P := N)
    (Xorigin_apply hS hS')]
  split_ifs <;> first | rfl | omega

theorem matExt_Yorigin (hS : IsCutSet N S) (hS' : IsCutSet N S') (r s : ℕ) :
    matExt ((Ymat (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS')).map evO) r s =
      if r + s = N then contrB (cutInd N S) (cutInd N S') (r : ZMod N) else 0 := by
  rw [matExt_of_apply (φ := fun n : ℕ => contrB (cutInd N S) (cutInd N S') (n : ZMod N)) (P := N)
    (Yorigin_apply hS hS')]
  split_ifs <;> first | rfl | omega

/-- The constant coefficient of `eq:ayb` at `i + j + k = 2 N`. -/
theorem cyclic_nat (hn : 0 < N) (hS : IsCutSet N S) (hS' : IsCutSet N S')
    (h : ribbon N S = ribbon N S') {i j k : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hk : k ≤ N)
    (hs : i + j + k = 2 * N) :
    contrA (cutInd N S) (cutInd N S') (i : ZMod N) *
          (contrB (cutInd N S) (cutInd N S') (j : ZMod N) +
            contrB (cutInd N S) (cutInd N S') (k : ZMod N)) +
        contrA (cutInd N S) (cutInd N S') (j : ZMod N) *
          (contrB (cutInd N S) (cutInd N S') (k : ZMod N) +
            contrB (cutInd N S) (cutInd N S') (i : ZMod N)) +
      contrA (cutInd N S) (cutInd N S') (k : ZMod N) *
        (contrB (cutInd N S) (cutInd N S') (i : ZMod N) +
          contrB (cutInd N S) (cutInd N S') (j : ZMod N)) = 0 := by
  have hW := product_eq hn hS hS' h
  have hz := (polarized_readings (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS') hn hW
    ).2.2.2.2.2.2 i j k hi hj hk
  have h1 := congrArg evO hz
  rw [aybSum_map, map_zero] at h1
  rw [aybSum_support (matExt_Xorigin hS hS') (matExt_Yorigin hS hS') hi hj hk hi hj hk
    (by omega)] at h1
  have oa := contrA_odd hn hS hS' h
  have ob := contrB_odd hn hS hS' h
  have e1 : i + j - N = N - k := by omega
  have e2 : j + k - N = N - i := by omega
  have e3 : k + i - N = N - j := by omega
  rw [e1, e2, e3, contr_natCast_sub ob hk, contr_natCast_sub ob hi, contr_natCast_sub ob hj,
    contr_natCast_sub oa hi, contr_natCast_sub oa hj, contr_natCast_sub oa hk] at h1
  linear_combination -h1

/-- `eq:linear-slice` for `f = a`: the entry of `∂_{h_t}(X)` at the origin on `i + j = N + t` is
`L_a(t, i) / 2`, stated as `2 · entry = L_a(t, i)` over `ℤ`. -/
theorem ddM_X_entry (hn : 0 < N) (hS : IsCutSet N S) (hS' : IsCutSet N S')
    (h : ribbon N S = ribbon N S') {t : ℕ} (ht0 : 0 < t) (htN : t < N) (i j : Fin (N + 1)) :
    2 * ddM ht0 (Xmat (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS')) i j =
      if (i : ℕ) + j = N + t then
        sliceL (vBit (cutInd N S)) (contrA (cutInd N S) (cutInd N S')) t i else 0 := by
  have hW := product_eq hn hS hS' h
  have htau := tau_eq_of_ribbon_eq hn hS hS' h
  change 2 * ddM ht0 ((Qmat hgen (CutList.ofFinset N S' hS') -
    Qmat hgen (CutList.ofFinset N S hS)) * HWinv (Wvec (CutList.ofFinset N S hS))) i j = _
  rw [ddM_X_apply ht0 (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS') htN
    (inclusive_deriv_a (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS') hn hW ht0 htN)
    (fun n => cutInd N S (n : ZMod N)) (fun n => cutInd N S (-(n : ZMod N)))
    (fun n => cutInd N S' (n : ZMod N)) (fun r => cutBit_ofFinset hS r)
    (fun r => cutBit_rev_ofFinset hS r) (fun r => cutBit_ofFinset hS' r) i j]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs with hij
  · exact Phi_eq_sliceL (cutInd N S) (cutInd N S') (cutInd_zero hS) (cutInd_zero hS') htau _ _ _
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) htN (by omega) (by omega)
  · rfl

/-- `eq:linear-slice` for `f = b`: `2 · ∂_{h_t}(Y)` has the entry `L_b(t, i)` at the origin. -/
theorem ddM_Y_entry (hn : 0 < N) (hS : IsCutSet N S) (hS' : IsCutSet N S')
    (h : ribbon N S = ribbon N S') {t : ℕ} (ht0 : 0 < t) (htN : t < N) (i j : Fin (N + 1)) :
    2 * ddM ht0 (Ymat (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS')) i j =
      if (i : ℕ) + j = N + t then
        sliceL (vBit (cutInd N S)) (contrB (cutInd N S) (cutInd N S')) t i else 0 := by
  have hW := product_eq hn hS hS' h
  have htau := tau_eq_of_ribbon_eq hn hS hS' h
  change 2 * ddM ht0 ((Qmat hgen (CutList.ofFinset N S' hS').rev -
    Qmat hgen (CutList.ofFinset N S hS)) * HWinv (Wvec (CutList.ofFinset N S hS))) i j = _
  rw [ddM_X_apply ht0 (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS').rev htN
    (inclusive_deriv_b (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS') hn hW ht0 htN)
    (fun n => cutInd N S (n : ZMod N)) (fun n => cutInd N S (-(n : ZMod N)))
    (fun n => cutInd N S' (-(n : ZMod N))) (fun r => cutBit_ofFinset hS r)
    (fun r => cutBit_rev_ofFinset hS r) (fun r => cutBit_rev_ofFinset hS' r) i j]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs with hij
  · refine Phi_eq_sliceL (cutInd N S) (fun x => cutInd N S' (-x)) (cutInd_zero hS)
      (by simp [cutInd_zero hS']) ?_ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) htN
      (by omega) (by omega)
    intro x
    have := htau x
    rw [neg_neg]; linarith
  · rfl

theorem matExt_X1 (hn : 0 < N) (hS : IsCutSet N S) (hS' : IsCutSet N S')
    (h : ribbon N S = ribbon N S') {t : ℕ} (ht0 : 0 < t) (htN : t < N) (r s : ℕ) :
    matExt ((2 : ℤ) • ddM ht0 (Xmat (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS'))) r s =
      if r + s = N + t then
        sliceL (vBit (cutInd N S)) (contrA (cutInd N S) (cutInd N S')) t r else 0 := by
  rw [matExt_of_apply (φ := fun n : ℕ =>
      sliceL (vBit (cutInd N S)) (contrA (cutInd N S) (cutInd N S')) t n) (P := N + t)
    (fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact ddM_X_entry hn hS hS' h ht0 htN i j)]
  by_cases hrs : r + s = N + t
  · by_cases hb : r ≤ N ∧ s ≤ N
    · rw [ite_eq_left ⟨hrs, hb⟩, ite_eq_left hrs]
    · rw [ite_eq_right (fun h' => hb h'.2), ite_eq_left hrs]
      exact (sliceL_eq_zero_of _ _ _ _ (by omega)).symm
  · rw [ite_eq_right (fun h' => hrs h'.1), ite_eq_right hrs]

theorem matExt_Y1 (hn : 0 < N) (hS : IsCutSet N S) (hS' : IsCutSet N S')
    (h : ribbon N S = ribbon N S') {t : ℕ} (ht0 : 0 < t) (htN : t < N) (r s : ℕ) :
    matExt ((2 : ℤ) • ddM ht0 (Ymat (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS'))) r s =
      if r + s = N + t then
        sliceL (vBit (cutInd N S)) (contrB (cutInd N S) (cutInd N S')) t r else 0 := by
  rw [matExt_of_apply (φ := fun n : ℕ =>
      sliceL (vBit (cutInd N S)) (contrB (cutInd N S) (cutInd N S')) t n) (P := N + t)
    (fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact ddM_Y_entry hn hS hS' h ht0 htN i j)]
  by_cases hrs : r + s = N + t
  · by_cases hb : r ≤ N ∧ s ≤ N
    · rw [ite_eq_left ⟨hrs, hb⟩, ite_eq_left hrs]
    · rw [ite_eq_right (fun h' => hb h'.2), ite_eq_left hrs]
      exact (sliceL_eq_zero_of _ _ _ _ (by omega)).symm
  · rw [ite_eq_right (fun h' => hrs h'.1), ite_eq_right hrs]

theorem ddM_skew {t : ℕ} (ht0 : 0 < t) (X : Mat N Lam) (hX : Xᵀ = -X) :
    ((2 : ℤ) • ddM ht0 X)ᵀ = -((2 : ℤ) • ddM ht0 X) := by
  have h1 : ddM ht0 Xᵀ = (ddM ht0 X)ᵀ := by ext i j; simp [ddM, matrixDerivative]
  have h2 : ddM ht0 (-X) = -ddM ht0 X := by ext i j; simp [ddM, matrixDerivative]
  rw [Matrix.transpose_smul, ← h1, hX, h2, smul_neg]

theorem matExt_antisymm {M : Mat N ℤ} (hM : Mᵀ = -M) (r s : ℕ) : matExt M r s = -matExt M s r := by
  by_cases h : r < N + 1 ∧ s < N + 1
  · have h1 := congrFun (congrFun hM ⟨r, h.1⟩) ⟨s, h.2⟩
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1
    unfold matExt
    rw [dite_eq_left h, dite_eq_left ⟨h.2, h.1⟩]
    linarith
  · have h' : ¬ (s < N + 1 ∧ r < N + 1) := fun h2 => h ⟨h2.2, h2.1⟩
    unfold matExt
    rw [dite_eq_right h, dite_eq_right h']; simp

theorem sliceL_antisymm_a (hn : 0 < N) (hS : IsCutSet N S) (hS' : IsCutSet N S')
    (h : ribbon N S = ribbon N S') {t : ℕ} (ht0 : 0 < t) (htN : t < N) {r s : ℕ}
    (hrs : r + s = N + t) :
    sliceL (vBit (cutInd N S)) (contrA (cutInd N S) (cutInd N S')) t r =
      -sliceL (vBit (cutInd N S)) (contrA (cutInd N S) (cutInd N S')) t s := by
  have hW := product_eq hn hS hS' h
  have e1 := matExt_X1 hn hS hS' h ht0 htN r s
  have e2 := matExt_X1 hn hS hS' h ht0 htN s r
  have e3 := matExt_antisymm (ddM_skew ht0 _ (polarized_readings (CutList.ofFinset N S hS)
    (CutList.ofFinset N S' hS') hn hW).1) r s
  rw [ite_eq_left hrs] at e1
  rw [ite_eq_left (by omega)] at e2
  rw [e1, e2] at e3
  exact e3

theorem sliceL_antisymm_b (hn : 0 < N) (hS : IsCutSet N S) (hS' : IsCutSet N S')
    (h : ribbon N S = ribbon N S') {t : ℕ} (ht0 : 0 < t) (htN : t < N) {r s : ℕ}
    (hrs : r + s = N + t) :
    sliceL (vBit (cutInd N S)) (contrB (cutInd N S) (cutInd N S')) t r =
      -sliceL (vBit (cutInd N S)) (contrB (cutInd N S) (cutInd N S')) t s := by
  have hW := product_eq hn hS hS' h
  have e1 := matExt_Y1 hn hS hS' h ht0 htN r s
  have e2 := matExt_Y1 hn hS hS' h ht0 htN s r
  have e3 := matExt_antisymm (ddM_skew ht0 _ (polarized_readings (CutList.ofFinset N S hS)
    (CutList.ofFinset N S' hS') hn hW).2.1) r s
  rw [ite_eq_left hrs] at e1
  rw [ite_eq_left (by omega)] at e2
  rw [e1, e2] at e3
  exact e3

/-- `eq:cyclic`: the cyclic identity for every zero-sum triple of `ℤ/N`. -/
theorem cyclic_identity (hn : 0 < N) (hS : IsCutSet N S) (hS' : IsCutSet N S')
    (h : ribbon N S = ribbon N S') :
    SwitchLemma.CyclicIdentity (contrA (cutInd N S) (cutInd N S'))
      (contrB (cutInd N S) (cutInd N S')) := by
  have : NeZero N := ⟨hn.ne'⟩
  have oa := contrA_odd hn hS hS' h
  have ob := contrB_odd hn hS hS' h
  intro x y z hxyz
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hz := ZMod.val_lt z
  have hxe : ((x.val : ℕ) : ZMod N) = x := ZMod.natCast_zmod_val x
  have hye : ((y.val : ℕ) : ZMod N) = y := ZMod.natCast_zmod_val y
  have hze : ((z.val : ℕ) : ZMod N) = z := ZMod.natCast_zmod_val z
  have hdiv : N ∣ x.val + y.val + z.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hxe, hye, hze]; exact hxyz
  obtain ⟨m, hm⟩ := hdiv
  have hm3 : m < 3 := by
    by_contra hcon
    have : 3 * N ≤ N * m := by rw [mul_comm]; exact Nat.mul_le_mul_left N (by omega)
    omega
  interval_cases m
  · -- all three vanish
    have hx0 : x.val = 0 := by omega
    have hy0 : y.val = 0 := by omega
    have hz0 : z.val = 0 := by omega
    have hx' : x = 0 := by rw [← hxe, hx0]; simp
    have hy' : y = 0 := by rw [← hye, hy0]; simp
    have hz' : z = 0 := by rw [← hze, hz0]; simp
    have ha0 : contrA (cutInd N S) (cutInd N S') 0 = 0 := by
      have := oa 0; rw [neg_zero] at this; linarith
    subst hx' hy' hz'
    simp [ha0]
  · -- sum N: reflect all three indices
    have key := cyclic_nat hn hS hS' h (i := N - x.val) (j := N - y.val) (k := N - z.val)
      (by omega) (by omega) (by omega) (by omega)
    have c1 : (((N - x.val : ℕ)) : ZMod N) = -x := by rw [← neg_natCast_eq (by omega), hxe]
    have c2 : (((N - y.val : ℕ)) : ZMod N) = -y := by rw [← neg_natCast_eq (by omega), hye]
    have c3 : (((N - z.val : ℕ)) : ZMod N) = -z := by rw [← neg_natCast_eq (by omega), hze]
    rw [c1, c2, c3, oa, oa, oa, ob, ob, ob] at key
    linear_combination key
  · have key := cyclic_nat hn hS hS' h (i := x.val) (j := y.val) (k := z.val)
      (by omega) (by omega) (by omega) (by omega)
    rw [hxe, hye, hze] at key
    exact key

/-- `eq:linear`: the coefficient of `eq:ayb` differentiated in `h_t` at the origin, at
`i + j + k = 2 N + t`. -/
theorem linear_nat (hn : 0 < N) (hS : IsCutSet N S) (hS' : IsCutSet N S')
    (h : ribbon N S = ribbon N S') {t i j k : ℕ} (ht0 : 0 < t) (htN : t < N) (hi : i ≤ N)
    (hj : j ≤ N) (hk : k ≤ N) (hs : i + j + k = 2 * N + t) :
    (sliceL (vBit (cutInd N S)) (contrA (cutInd N S) (cutInd N S')) t i *
          (contrB (cutInd N S) (cutInd N S') (j : ZMod N) +
            contrB (cutInd N S) (cutInd N S') (k : ZMod N)) +
        sliceL (vBit (cutInd N S)) (contrB (cutInd N S) (cutInd N S')) t i *
          (contrA (cutInd N S) (cutInd N S') (j : ZMod N) +
            contrA (cutInd N S) (cutInd N S') (k : ZMod N))) +
      (sliceL (vBit (cutInd N S)) (contrA (cutInd N S) (cutInd N S')) t j *
          (contrB (cutInd N S) (cutInd N S') (k : ZMod N) +
            contrB (cutInd N S) (cutInd N S') (i : ZMod N)) +
        sliceL (vBit (cutInd N S)) (contrB (cutInd N S) (cutInd N S')) t j *
          (contrA (cutInd N S) (cutInd N S') (k : ZMod N) +
            contrA (cutInd N S) (cutInd N S') (i : ZMod N))) +
      (sliceL (vBit (cutInd N S)) (contrA (cutInd N S) (cutInd N S')) t k *
          (contrB (cutInd N S) (cutInd N S') (i : ZMod N) +
            contrB (cutInd N S) (cutInd N S') (j : ZMod N)) +
        sliceL (vBit (cutInd N S)) (contrB (cutInd N S) (cutInd N S')) t k *
          (contrA (cutInd N S) (cutInd N S') (i : ZMod N) +
            contrA (cutInd N S) (cutInd N S') (j : ZMod N))) = 0 := by
  have hW := product_eq hn hS hS' h
  have hz := (polarized_readings (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS') hn hW
    ).2.2.2.2.2.2 i j k hi hj hk
  have h1 := congrArg (fun p => evO (dT ht0 p)) hz
  simp only [map_zero] at h1
  rw [aybSum_deriv] at h1
  have h2 : 2 * (aybSum (((Xmat (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS'))).map evO)
        (ddM ht0 (Ymat (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS'))) i j k +
      aybSum (ddM ht0 (Xmat (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS')))
        ((Ymat (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS')).map evO) i j k) = 0 := by
    linear_combination 2 * h1
  have h3 : aybSum (((Xmat (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS'))).map evO)
        ((2 : ℤ) • ddM ht0 (Ymat (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS'))) i j k +
      aybSum ((2 : ℤ) • ddM ht0 (Xmat (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS')))
        ((Ymat (CutList.ofFinset N S hS) (CutList.ofFinset N S' hS')).map evO) i j k = 0 := by
    rw [aybSum_smul_right, aybSum_smul_left]; linear_combination h2
  rw [aybSum_support (matExt_Xorigin hS hS') (matExt_Y1 hn hS hS' h ht0 htN)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    aybSum_support (matExt_X1 hn hS hS' h ht0 htN) (matExt_Yorigin hS hS')
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at h3
  have oa := contrA_odd hn hS hS' h
  have ob := contrB_odd hn hS hS' h
  have e1 : i + j - N = N + t - k := by omega
  have e2 : j + k - N = N + t - i := by omega
  have e3 : k + i - N = N + t - j := by omega
  have f1 : i + j - (N + t) = N - k := by omega
  have f2 : j + k - (N + t) = N - i := by omega
  have f3 : k + i - (N + t) = N - j := by omega
  rw [e1, e2, e3, f1, f2, f3, contr_natCast_sub ob hk, contr_natCast_sub ob hi,
    contr_natCast_sub ob hj, contr_natCast_sub oa hi, contr_natCast_sub oa hj,
    contr_natCast_sub oa hk,
    sliceL_antisymm_a hn hS hS' h ht0 htN (r := N + t - j) (s := j) (by omega),
    sliceL_antisymm_a hn hS hS' h ht0 htN (r := N + t - k) (s := k) (by omega),
    sliceL_antisymm_a hn hS hS' h ht0 htN (r := N + t - i) (s := i) (by omega),
    sliceL_antisymm_b hn hS hS' h ht0 htN (r := N + t - j) (s := j) (by omega),
    sliceL_antisymm_b hn hS hS' h ht0 htN (r := N + t - k) (s := k) (by omega),
    sliceL_antisymm_b hn hS hS' h ht0 htN (r := N + t - i) (s := i) (by omega)] at h3
  linear_combination -h3

end Assembly

end Origin

open Origin

section Facts

variable {N : ℕ} {S S' : Finset ℕ}

/-- `eq:cyclic` and `eq:linear` for the two readings of an equal pair of ribbons: the output of
the matrix computation, in the form `AybIdentities N S S'` consumed by `private_period`.  The
constant coefficient of `eq:ayb` at `i + j + k = 2 N` gives `eq:cyclic` (`cyclic_identity`); its
first derivative at `i + j + k = 2 N + t` gives `eq:linear` (`linear_nat`). -/
theorem aybIdentities (hn : 0 < N) (hS : IsCutSet N S) (hS' : IsCutSet N S')
    (h : ribbon N S = ribbon N S') (hne : S' ≠ S) (hrev : S' ≠ revCuts N S) :
    AybIdentities N S S' where
  odd_a := contrA_odd hn hS hS' h
  odd_b := contrB_odd hn hS hS' h
  a_ne := contrA_ne hS hS' hne
  b_ne := contrB_ne hn hS hS' hrev
  disj := contr_disj hn hS hS' h
  cyclic := cyclic_identity hn hS hS' h
  linear := fun _ _ _ _ ht1 htN _ hiN _ hjN _ hkN hs =>
    linear_nat hn hS hS' h ht1 htN hiN hjN hkN hs

end Facts

end SkewRibbonAYB
