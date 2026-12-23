/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ExtremeValue.lean (border matching and window readout)
import SkewRestorationClock.Ribbon.SortedSquare
import SkewRestorationClock.Ribbon.CompInv
import SkewGluing.Irreducibility
import SkewRestorationClock.Ribbon.Letters

/-!
# The diagonal block of the padded inverse

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`): "The determinant factors over the diagonal blocks, not
the inverse."  Here the padded inverse `L` of `M_H` is block lower triangular for the components
`b`, and its diagonal block on a component enumerated by `φ` is the inverse of the diagonal block of
the selected square (`fiber_inv_mul`).  For a positive component with increasing rows and columns
the extreme entry `L[c_0, r_n]` satisfies `∂_{h_ℓ}(1 / L[c_0, r_n]) = 1`, `ℓ = r_n - c_0`
(`extreme_value`): the corner `h_ℓ` occurs only in the entry `(n, 0)` of the block.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {m : ℕ} {H : K⟦X⟧}
  {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

/-- **The diagonal block of `L` is a left inverse of the diagonal block of the square.** -/
theorem fiber_inv_mul (hL : IsPaddedInverse (mulMat m H) L C I) (e : C ≃ I) (b : C → ℕ)
    (hcut : ∀ c c', b c < b c' → ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)))
    (k n : ℕ) (φ : Fin n ≃ {c : C // b c = k}) :
    (Matrix.of fun i j : Fin n => L (φ i).1 (e (φ j).1)) *
      (Matrix.of fun i j : Fin n => mulMat m H (e (φ i).1) (φ j).1) = 1 := by
  classical
  ext i j
  have h := congrFun (congrFun (hL.squareInv_mul e) (φ i).1) (φ j).1
  simp only [Matrix.mul_apply, squareInv, squareOf, Matrix.of_apply, Matrix.one_apply] at h ⊢
  have hz : ∀ d : C, b d ≠ k → L (φ i).1 (e d) * mulMat m H (e d) (φ j).1 = 0 := by
    intro d hd
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · have : mulMat m H (e d) (φ j).1 = 0 := by
        have := hcut d (φ j).1 (by rw [(φ j).2]; exact hlt)
        simp only [mulMat_apply, show ¬ ((((φ j).1 : C) : Fin (m + 1)) : ℕ) ≤
          ((e d : Fin (m + 1)) : ℕ) by omega, ↓reduceIte]
      rw [this, mul_zero]
    · have : L (φ i).1 (e d) = 0 :=
        L_eq_zero_of_lt hL e b hcut (φ i).1 d (by rw [(φ i).2]; exact hgt)
      rw [this, zero_mul]
  have hs : ∑ d : C, L (φ i).1 (e d) * mulMat m H (e d) (φ j).1 =
      ∑ d : {c : C // b c = k}, L (φ i).1 (e d.1) * mulMat m H (e d.1) (φ j).1 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun d : C => b d = k)
      (fun d => by simp) (fun d => L (φ i).1 (e d) * mulMat m H (e d) (φ j).1)]
    symm
    refine (Finset.sum_filter_of_ne fun d _ hne => ?_)
    by_contra hb; exact hne (hz d hb)
  rw [hs, ← Equiv.sum_comp φ] at h
  have e1 : ((φ i).1 = (φ j).1) ↔ i = j := by
    rw [← Subtype.ext_iff, φ.injective.eq_iff]
  simpa only [e1] using h

/-- **The extreme entry of an inverse by cofactors.**  If `B A = 1`, the entry `B[0, n]` is
`(-1)^n` times the determinant of `A` without its last row and first column, over `det A`. -/
theorem inv_entry_extreme {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (h : B * A = 1) :
    B 0 (Fin.last n) = (-1) ^ n *
      (A.submatrix (Fin.last n).succAbove (0 : Fin (n + 1)).succAbove).det / A.det := by
  have hdet : A.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse h
  have hB : A⁻¹ = B := Matrix.inv_eq_left_inv h
  rw [← hB, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
    Matrix.adjugate_fin_succ_eq_det_submatrix, smul_eq_mul]
  simp only [Fin.val_last, Fin.val_zero, add_zero]
  field_simp

section DerHelpers

variable {F : Type*} [Field F] (D : DerOn F)

theorem der_div_const (a b : F) (h : D b = 0) : D (a / b) = b⁻¹ * D a := by
  have := Derivation.leibniz_div_const D a b h
  simpa [smul_eq_mul] using this

theorem der_neg_one_pow (n : ℕ) : D ((-1 : F) ^ n) = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Derivation.leibniz, ih]
    have : D (-1 : F) = 0 := by
      rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
    simp [this]

theorem der_mul_zero (a b : F) (ha : D a = 0) (hb : D b = 0) : D (a * b) = 0 := by
  rw [Derivation.leibniz, ha, hb]; simp

end DerHelpers

section Letter

open SkewGluing MvPolynomial

/-- The Jacobi--Trudi matrix of increasing row and column lists. -/
noncomputable def jtInc {n : ℕ} (r c : Fin (n + 1) → ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
  Matrix.of fun i j => hh (r i - c j)

/-- Every entry except the corner `(n, 0)` is free of the letter `h_ℓ`, `ℓ = r_n - c_0`. -/
theorem jtInc_entry_mem {n : ℕ} (r c : Fin (n + 1) → ℤ) (hr : StrictMono r) (hc : StrictMono c)
    (ℓ : ℕ+) (hℓ : (ℓ : ℤ) = r (Fin.last n) - c 0) (i j : Fin (n + 1))
    (h : ¬ (i = Fin.last n ∧ j = 0)) : jtInc r c i j ∈ supported ℚ {k : ℕ+ | k ≠ ℓ} := by
  refine hh_mem_supported _ ℓ ?_
  have h1 : r i ≤ r (Fin.last n) := hr.monotone (Fin.le_last i)
  have h2 : c 0 ≤ c j := hc.monotone (Fin.zero_le j)
  have : r i - c j < r (Fin.last n) - c 0 := by
    by_cases hi : i = Fin.last n
    · have hj : j ≠ 0 := fun hj => h ⟨hi, hj⟩
      have := hc (Fin.pos_iff_ne_zero.mpr hj)
      subst hi; omega
    · have := hr (lt_of_le_of_ne (Fin.le_last i) hi)
      omega
  intro heq
  have : ((ℓ : ℕ) : ℤ) = r i - c j := heq.symm
  omega

/-- The minor without the corner is free of `h_ℓ`. -/
theorem pderiv_minor {n : ℕ} (r c : Fin (n + 1) → ℤ) (hr : StrictMono r) (hc : StrictMono c)
    (ℓ : ℕ+) (hℓ : (ℓ : ℤ) = r (Fin.last n) - c 0) (j : Fin (n + 1)) :
    pderiv ℓ ((jtInc r c).submatrix (Fin.last n).succAbove j.succAbove).det = 0 := by
  have hm : ((jtInc r c).submatrix (Fin.last n).succAbove j.succAbove).det ∈
      supported ℚ {k : ℕ+ | k ≠ ℓ} := by
    refine det_mem_subalgebra _ _ fun a b => ?_
    refine jtInc_entry_mem r c hr hc ℓ hℓ _ _ ?_
    rintro ⟨h1, -⟩
    exact absurd h1 (Fin.succAbove_ne _ a)
  exact pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hm)

/-- The letter derivative of the determinant is the signed corner minor. -/
theorem pderiv_det_jtInc {n : ℕ} (r c : Fin (n + 1) → ℤ) (hr : StrictMono r) (hc : StrictMono c)
    (ℓ : ℕ+) (hℓ : (ℓ : ℤ) = r (Fin.last n) - c 0) :
    pderiv ℓ (jtInc r c).det = (-1) ^ n *
      ((jtInc r c).submatrix (Fin.last n).succAbove (0 : Fin (n + 1)).succAbove).det := by
  have hneg : ∀ k : ℕ, pderiv ℓ ((-1 : Lambda) ^ k) = 0 := fun k => by
    have : ((-1 : Lambda) ^ k) = MvPolynomial.C ((-1 : ℚ) ^ k) := by simp
    rw [this, pderiv_C]
  rw [Matrix.det_succ_row _ (Fin.last n), map_sum, Finset.sum_eq_single (0 : Fin (n + 1))]
  · rw [pderiv_mul, pderiv_mul, hneg, pderiv_minor r c hr hc ℓ hℓ 0]
    have hh1 : pderiv ℓ (jtInc r c (Fin.last n) 0) = 1 := by
      simp only [jtInc, Matrix.of_apply]
      have : r (Fin.last n) - c 0 = ((ℓ : ℕ) : ℤ) := hℓ.symm
      rw [this, hh_natCast, hPos_pnat ℓ]
      · exact pderiv_X_self ℓ
    simp only [hh1, mul_zero, zero_mul, add_zero, zero_add, mul_one, Fin.val_last,
      Fin.val_zero, add_zero]
  · intro j _ hj
    have hjne : ¬ ((Fin.last n) = Fin.last n ∧ j = 0) := fun h => hj h.2
    have h1 : pderiv ℓ (jtInc r c (Fin.last n) j) = 0 :=
      pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported
        (jtInc_entry_mem r c hr hc ℓ hℓ _ _ hjne))
    rw [pderiv_mul, pderiv_mul, hneg, h1, pderiv_minor r c hr hc ℓ hℓ j]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem jtInc_minor_eq {n : ℕ} (r c : Fin (n + 1) → ℤ) :
    (jtInc r c).submatrix (Fin.last n).succAbove (0 : Fin (n + 1)).succAbove =
      Matrix.of fun i j : Fin n => hh (r i.castSucc - c j.succ) := by
  ext i j
  simp [jtInc, Fin.succAbove_last, Fin.succAbove_zero]

/-- The corner minor is nonzero when each column is at most the row of its predecessor. -/
theorem jtInc_minor_det_ne_zero {n : ℕ} (r c : Fin (n + 1) → ℤ) (hr : StrictMono r)
    (hc : StrictMono c) (hint : ∀ t : Fin n, c t.succ ≤ r t.castSucc) :
    ((jtInc r c).submatrix (Fin.last n).succAbove (0 : Fin (n + 1)).succAbove).det ≠ 0 := by
  rw [jtInc_minor_eq]
  have h := det_jtMatrix_ne_zero (k := n) (ξ := fun i : Fin n => r i.rev.castSucc)
    (ζ := fun i : Fin n => c i.rev.succ)
    (fun i j hij => hr (by
      simpa [Fin.lt_def] using Fin.rev_lt_rev.mpr hij))
    (fun i j hij => hc (by
      simpa [Fin.lt_def] using Fin.rev_lt_rev.mpr hij))
    (fun i => hint i.rev)
  have e : jtMatrix (fun i : Fin n => r i.rev.castSucc) (fun i : Fin n => c i.rev.succ) =
      (Matrix.of fun i j : Fin n => hh (r i.castSucc - c j.succ)).submatrix Fin.revPerm
        Fin.revPerm := by
    ext i j; rfl
  rw [e, Matrix.det_submatrix_equiv_self] at h
  exact h

theorem mulMat_jt_apply {m : ℕ} (x y : Fin (m + 1)) :
    mulMat m jtSeries x y = algebraMap Lambda LambdaField (hh (((x : Fin (m + 1)) : ℤ) -
      ((y : Fin (m + 1)) : ℤ))) := by
  rw [mulMat_apply]
  by_cases h : (y : ℕ) ≤ (x : ℕ)
  · simp only [h, ↓reduceIte, jtSeries, coeff_mk]
    congr 2
    omega
  · simp only [h, ↓reduceIte]
    have : ((x : Fin (m + 1)) : ℤ) - ((y : Fin (m + 1)) : ℤ) < 0 := by omega
    rw [hh_of_neg this, map_zero]

/-- **The extreme entry of a positive component.**  Let a component be enumerated increasingly by
`φ`, with rows `r_i = e c_i` and columns `c_i` strictly increasing and `c_{t+1} ≤ r_t`.  The entry
`L[c_0, r_n]` of the padded inverse of `M_H`, `H = jtSeries`, satisfies
`∂_{h_ℓ}(1 / L[c_0, r_n]) = 1` for the letter `ℓ = r_n - c_0`; in particular it is nonzero. -/
theorem extreme_value {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (e : C ≃ I)
    (b : C → ℕ) (hcut : ∀ c c', b c < b c' → ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)))
    (k n : ℕ) (φ : Fin (n + 1) ≃ {c : C // b c = k})
    (hr : StrictMono fun i => (((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ))
    (hc : StrictMono fun i => ((((φ i).1 : C) : Fin (m + 1)).val : ℤ))
    (hint : ∀ t : Fin n, ((((φ t.succ).1 : C) : Fin (m + 1)).val : ℤ) ≤
      (((e (φ t.castSucc).1 : Fin (m + 1)) : ℕ) : ℤ))
    (ℓ : ℕ+) (hℓ : (ℓ : ℤ) = (((e (φ (Fin.last n)).1 : Fin (m + 1)) : ℕ) : ℤ) -
      ((((φ 0).1 : C) : Fin (m + 1)).val : ℤ)) :
    extendDer (letterDer ℓ) (L (φ 0).1 (e (φ (Fin.last n)).1))⁻¹ = 1 := by
  set r : Fin (n + 1) → ℤ := fun i => (((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ) with hrdef
  set c : Fin (n + 1) → ℤ := fun i => ((((φ i).1 : C) : Fin (m + 1)).val : ℤ) with hcdef
  have hmul := fiber_inv_mul hL e b hcut k (n + 1) φ
  have hv := inv_entry_extreme _ _ hmul
  have hS : (Matrix.of fun i j : Fin (n + 1) => mulMat m jtSeries (e (φ i).1) (φ j).1) =
      (jtInc r c).map (algebraMap Lambda LambdaField) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.map_apply, jtInc, mulMat_jt_apply]
    rfl
  rw [hS] at hv
  simp only [Matrix.of_apply] at hv
  rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hv
  have hdet : (Matrix.det (Matrix.of fun i j : Fin (n + 1) =>
      mulMat m jtSeries (e (φ i).1) (φ j).1)) ≠ 0 := Matrix.det_ne_zero_of_left_inverse hmul
  rw [hS, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  have hs0 : (jtInc r c).det ≠ 0 := fun h => hdet (by rw [h, map_zero])
  have hs1 := jtInc_minor_det_ne_zero r c hr hc hint
  set s := (jtInc r c).det with hsdef
  set s' := ((jtInc r c).submatrix (Fin.last n).succAbove (0 : Fin (n + 1)).succAbove).det
    with hs'def
  have hD : ∀ a : Lambda, extendDer (letterDer ℓ) (algebraMap Lambda LambdaField a) =
      algebraMap Lambda LambdaField (pderiv ℓ a) := fun a => by
    rw [extendDer_algebraMap, letterDer_eq_pderiv]
  have hneg : extendDer (letterDer ℓ) ((-1 : LambdaField) ^ n) = 0 := der_neg_one_pow _ n
  have hb0 : extendDer (letterDer ℓ) ((-1 : LambdaField) ^ n * algebraMap Lambda LambdaField s')
      = 0 := by
    exact der_mul_zero _ _ _ hneg (by rw [hD, pderiv_minor r c hr hc ℓ hℓ 0, map_zero])
  have hy : (-1 : LambdaField) ^ n * algebraMap Lambda LambdaField s' ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      ((map_ne_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).mpr hs1)
  rw [hv, inv_div, der_div_const _ _ _ hb0, hD, pderiv_det_jtInc r c hr hc ℓ hℓ]
  simp only [map_mul, map_pow, map_neg, map_one]
  have hs1' : algebraMap Lambda LambdaField s' ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).mpr hs1
  rw [← hs'def]
  field_simp

end Letter

end SkewRestorationClock.Ribbon
