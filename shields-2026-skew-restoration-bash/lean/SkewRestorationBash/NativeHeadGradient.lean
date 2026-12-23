/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.BiasObservation
import SkewRibbonRecognition.Comparison.Currents

/-!
# Logarithmic gradients for the two native head surgeries

For `rs:cap-log-gradients`, both deletion of the genuine `(s,0)` cofactor and
replacement of the genuine column zero satisfy the same physical rank-one
inverse identity. Jacobi's formula evaluates the partial derivative of the
coherent determinant before setting the homogeneous unit to one. Thus the
identity includes offset zero without assuming a physical unit derivative.
-/

open scoped Matrix BigOperators
open MvPolynomial

namespace SkewRestorationBash

noncomputable section

private abbrev ZRaw := MvPolynomial ℕ+ ℤ
private abbrev Coherent (w : ℕ) := MvPolynomial (Fin (w + 1)) ℤ

section PhysicalSolve

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
local notation "Mat" => Matrix ι ι K
local notation "Sel" => fun e => Matrix.submatrix (1 : Mat) e id
local notation "Inc" => fun e => Matrix.submatrix (1 : Mat) id e

private theorem native_select_mul {I J : Type*} (e : I → ι) (A : Matrix ι J K) :
    Sel e * A = A.submatrix e id := by
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
    Matrix.one_submatrix_mul e (Equiv.refl ι) A

private theorem native_mul_include {I J : Type*} (A : Matrix J ι K) (e : I → ι) :
    A * Inc e = A.submatrix id e := by
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
    Matrix.mul_submatrix_one (Equiv.refl ι) e A

private theorem native_selected_raw {I C : Type*} (rows : I → ι) (cols : C → ι) (H : Mat) :
    Sel rows * H * Inc cols = H.submatrix rows cols := by
  simp only [native_select_mul, native_mul_include, Matrix.submatrix_submatrix,
    Function.comp_id, Function.id_comp]

omit [Fintype ι] in
private theorem native_embed_eq {I C : Type*} [Fintype I] [Fintype C]
    (rows : I ↪ ι) (cols : C ↪ ι) (A : Matrix C I K) :
    embeddedNegativeInverse rows cols A = -(Inc cols * A * Sel rows) := by
  change -(Matrix.transpose (Sel cols) * A * Sel rows) = _
  rw [Matrix.transpose_submatrix, Matrix.transpose_one]

omit [Fintype ι] in
private theorem native_embed_zero {I C : Type*} [Fintype I] [Fintype C]
    (rows : I ↪ ι) (cols : C ↪ ι) (A : Matrix C I K) {i j : ι}
    (hi : i ∉ Set.range cols) : embeddedNegativeInverse rows cols A i j = 0 := by
  rw [native_embed_eq, Matrix.mul_assoc, Matrix.neg_apply, Matrix.mul_apply]
  have hh (c : C) : (Inc cols : Matrix ι C K) i c = 0 :=
    Matrix.one_apply_ne (fun e => hi ⟨c, e.symm⟩)
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun k _ => ?_
  change (Inc cols : Matrix ι C K) i k * ((A * Sel rows) k j) = 0
  rw [hh k, zero_mul]

private theorem native_row_solve {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    (rows : I ↪ ι) (cols : C ↪ ι) (H : Mat) (A : Matrix C I K)
    (hA : H.submatrix rows cols * A = 1) (i : I) (j : ι) :
    (H * embeddedNegativeInverse rows cols A) (rows i) j = -(1 : Mat) (rows i) j := by
  have h : Sel rows * (H * embeddedNegativeInverse rows cols A) = -Sel rows := by
    rw [native_embed_eq, Matrix.mul_neg, Matrix.mul_neg]
    congr 1
    calc
      _ = ((Sel rows * H * Inc cols) * A) * Sel rows := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [native_selected_raw, hA, Matrix.one_mul]
  rw [native_select_mul] at h
  exact congrArg (fun (M : Matrix I ι K) => M i j) h

private theorem native_supported_projection {C : Type*} [Fintype C] (cols : C ↪ ι)
    (D : Mat) (hs : ∀ i, i ∉ Set.range cols → ∀ j, D i j = 0) :
    Inc cols * (Sel cols * D) = D := by
  apply Matrix.ext
  intro i j
  rw [native_select_mul, Matrix.mul_apply]
  by_cases hi : i ∈ Set.range cols
  · obtain ⟨k, rfl⟩ := hi
    rw [Finset.sum_eq_single k]
    · simp [Matrix.one_apply]
    · intro l _ hl
      have hkl : cols k ≠ cols l := fun e => hl (cols.injective e).symm
      simp [hkl]
    · simp
  · have hh (k : C) : (Inc cols : Matrix ι C K) i k = 0 :=
      Matrix.one_apply_ne (fun e => hi ⟨k, e.symm⟩)
    rw [hs i hi j]
    refine Finset.sum_eq_zero fun k _ => ?_
    change (Inc cols : Matrix ι C K) i k * D (cols k) j = 0
    rw [hh k, zero_mul]

/-- The cap-to-head inverse difference for the actual cofactor deletion or the
actual column replacement. Only the common rows and the retained positive
output columns are needed; this is a full inverse identity, not a rank test. -/
theorem native_cap_inverse_difference {I C I' C' : Type*}
    [Fintype I] [Fintype C] [Fintype I'] [Fintype C'] [DecidableEq I] [DecidableEq C]
    [DecidableEq I']
    (ra : I ↪ ι) (ca : C ↪ ι) (rb : I' ↪ ι) (cb : C' ↪ ι)
    (H : Mat) (A : Matrix C I K) (B : Matrix C' I' K) (z : ι)
    (hA : H.submatrix ra ca * A = 1) (hA' : A * H.submatrix ra ca = 1)
    (hB : H.submatrix rb cb * B = 1)
    (hz : z ∉ Set.range ca) (hr : Set.range ra ⊆ Set.range rb)
    (hc : ∀ i ∈ Set.range cb, i ≠ z → i ∈ Set.range ca) :
    let Pa := embeddedNegativeInverse ra ca A
    let Pb := embeddedNegativeInverse rb cb B
    let g := creationColumn Pa H (Pi.single z 1)
    Pb - Pa = Matrix.vecMulVec g (Pb z) := by
  let Pa := embeddedNegativeInverse ra ca A
  let Pb := embeddedNegativeInverse rb cb B
  let g := creationColumn Pa H (Pi.single z 1)
  let D := Pb - Matrix.vecMulVec g (Pb z)
  change Pb - Pa = Matrix.vecMulVec g (Pb z)
  have hg (i : ι) (hi : i ∉ Set.range ca) : g i = (Pi.single z 1 : ι → K) i := by
    simp [g, creationColumn, Matrix.mulVec, dotProduct, Pa, native_embed_zero ra ca A hi]
  have hs (i : ι) (hi : i ∉ Set.range ca) (j : ι) : D i j = 0 := by
    by_cases he : i = z
    · subst i
      have hgz : g z = 1 := by simpa only [Pi.single_eq_same] using hg z hz
      change Pb z j - g z * Pb z j = 0
      rw [hgz, one_mul, sub_self]
    · have hb : i ∉ Set.range cb := fun hp => hi (hc i hp he)
      have hgi : g i = 0 := by simpa only [Pi.single_eq_of_ne he] using hg i hi
      have hbi : Pb i j = 0 := native_embed_zero rb cb B hb
      change Pb i j - g i * Pb z j = 0
      rw [hgi, hbi, zero_mul, sub_zero]
  have hproj := native_supported_projection ca D hs
  have hgRow (i : I) : (H *ᵥ g) (ra i) = 0 :=
    congrFun (creation_column_on_retained_rows ra ca H A (Pi.single z 1) hA) i
  have hrows : Sel ra * (H * D) = -Sel ra := by
    rw [native_select_mul]
    apply Matrix.ext
    intro i j
    obtain ⟨k, hk⟩ := hr (Set.mem_range_self i)
    have hh : (H * Pb) (ra i) j = -(1 : Mat) (ra i) j := by
      rw [← hk]
      exact native_row_solve rb cb H B hB k j
    change (H * (Pb - Matrix.vecMulVec g (Pb z))) (ra i) j = -(1 : Mat) (ra i) j
    rw [Matrix.mul_sub, Matrix.mul_vecMulVec]
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, hh, hgRow i, zero_mul, sub_zero]
  have hsol : H.submatrix ra ca * (Sel ca * D) = -Sel ra := calc
    _ = Sel ra * (H * (Inc ca * (Sel ca * D))) := by
      rw [← native_selected_raw]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hproj, hrows]
  have hcoef : Sel ca * D = -(A * Sel ra) := calc
    _ = A * (H.submatrix ra ca * (Sel ca * D)) := by
      rw [← Matrix.mul_assoc, hA', Matrix.one_mul]
    _ = _ := by rw [hsol, Matrix.mul_neg]
  have hD : D = Pa := calc
    _ = Inc ca * (Sel ca * D) := hproj.symm
    _ = Pa := by
      change Inc ca * (Sel ca * D) = embeddedNegativeInverse ra ca A
      rw [hcoef, Matrix.mul_neg, native_embed_eq, Matrix.mul_assoc]
  change Pb - Matrix.vecMulVec g (Pb z) = Pa at hD
  rw [← hD]
  abel

private theorem native_trace_embed {I C : Type*} [Fintype I] [Fintype C]
    (rows : I ↪ ι) (cols : C ↪ ι) (A : Matrix C I K) (T : Mat) :
    Matrix.trace (embeddedNegativeInverse rows cols A * T) =
      -Matrix.trace (A * T.submatrix rows cols) := by
  rw [native_embed_eq, Matrix.neg_mul, Matrix.trace_neg]
  congr 1
  calc
    _ = Matrix.trace (Inc cols * (A * (Sel rows * T))) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((A * (Sel rows * T)) * Inc cols) := Matrix.trace_mul_comm _ _
    _ = _ := by
      rw [Matrix.mul_assoc A, native_selected_raw]

end PhysicalSolve

section CoherentJacobi

variable {w : ℕ} {K : Type*} [Field K]

private def coherentBiasRaw (w : ℕ) : Matrix (Fin (w + 1)) (Fin (w + 1)) (Coherent w) :=
  biasCoframeMatrix fun i => X i

private theorem coherentBiasRaw_apply (i j : Fin (w + 1)) :
    coherentBiasRaw w i j = if (j : ℕ) ≤ (i : ℕ) then
      X ⟨(i : ℕ) - (j : ℕ), (Nat.sub_le _ _).trans_lt i.isLt⟩ else 0 := by
  unfold coherentBiasRaw biasCoframeMatrix
  rw [Shields.toeplitzLower_apply]
  simp only [columnCoefficients, dite_eq_left ((Nat.sub_le (i : ℕ) (j : ℕ)).trans_lt i.isLt)]

private theorem coherentBiasRaw_map (f : ZRaw →+* K) :
    (coherentBiasRaw w).map (f.comp (biasFixUnit w)) = (biasIntegralRaw w).map f := by
  apply Matrix.ext
  intro i j
  by_cases h : (j : ℕ) ≤ (i : ℕ)
  · simp only [Matrix.map_apply, coherentBiasRaw_apply, RingHom.comp_apply, biasIntegralRaw,
      biasCoframeMatrix, Shields.toeplitzLower_apply, columnCoefficients, ite_eq_left h,
      dite_eq_left ((Nat.sub_le (i : ℕ) (j : ℕ)).trans_lt i.isLt)]
  · simp only [Matrix.map_apply, coherentBiasRaw_apply, biasIntegralRaw,
      biasCoframeMatrix, Shields.toeplitzLower_apply, columnCoefficients, ite_eq_right h, map_zero]

private theorem coherentBiasRaw_deriv_map (f : ZRaw →+* K) (q : Fin (w + 1)) :
    ((coherentBiasRaw w).map (pderiv q)).map (f.comp (biasFixUnit w)) = biasFiniteShift q := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, coherentBiasRaw_apply, biasFiniteShift, Matrix.of_apply]
  by_cases h : (j : ℕ) ≤ (i : ℕ)
  · have hh : (⟨(i : ℕ) - (j : ℕ), (Nat.sub_le _ _).trans_lt i.isLt⟩ : Fin (w + 1)) = q ↔
        (i : ℕ) = (j : ℕ) + (q : ℕ) := by
      rw [Fin.ext_iff]
      change (i : ℕ) - (j : ℕ) = (q : ℕ) ↔ _
      omega
    let k : Fin (w + 1) := ⟨(i : ℕ) - (j : ℕ), (Nat.sub_le _ _).trans_lt i.isLt⟩
    rw [ite_eq_left h]
    change (f.comp (biasFixUnit w)) (pderiv q (X k)) = _
    by_cases hk : k = q
    · have he := hh.mp hk
      rw [hk, pderiv_X_self, map_one, ite_eq_left he]
    · have he := fun he => hk (hh.mpr he)
      rw [pderiv_X_of_ne hk, map_zero, ite_eq_right he]
  · have hh : (i : ℕ) ≠ (j : ℕ) + (q : ℕ) := by omega
    simp [h, hh]

private theorem native_det_live {n : ℕ} (D : BiasBoard w n) (f : ZRaw →+* K)
    (hf : Function.Injective f) : f D.integralMatrix.det ≠ 0 := by
  intro h
  have hz : D.integralMatrix.det = 0 := hf (h.trans f.map_zero.symm)
  exact D.integralMatrix_det_mod_two (by rw [hz, map_zero])

private theorem native_entire_det_partial {n : ℕ} (D : BiasBoard w n)
    (f : ZRaw →+* K) (q : Fin (w + 1)) :
    (f.comp (biasFixUnit w)) (pderiv q D.coherentDet) =
      Matrix.trace ((D.integralMatrix.map f).adjugate *
        (biasFiniteShift q).submatrix D.rows D.cols) := by
  let A := (coherentBiasRaw w).submatrix D.rows D.cols
  let ev := f.comp (biasFixUnit w)
  have hdet : A.det = D.coherentDet := by
    congr 1
    apply Matrix.ext
    intro i j
    change coherentBiasRaw w (D.rows i) (D.cols j) = _
    rw [coherentBiasRaw_apply]
    by_cases h : D.cols j ≤ D.rows i
    · simp only [ite_eq_left h, ite_eq_left (Fin.le_def.mp h), Matrix.of_apply]
    · have hh : ¬ (D.cols j : ℕ) ≤ (D.rows i : ℕ) := fun he => h (Fin.le_def.mpr he)
      simp only [ite_eq_right h, ite_eq_right hh, Matrix.of_apply]
  have hA : A.map ev = D.integralMatrix.map f := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) K => M (D.rows i) (D.cols j))
      (coherentBiasRaw_map (w := w) f)
  have hT : (A.map (pderiv q)).map ev = (biasFiniteShift q).submatrix D.rows D.cols := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) K => M (D.rows i) (D.cols j))
      (coherentBiasRaw_deriv_map f q)
  change ev (pderiv q D.coherentDet) = _
  have hAdj : A.adjugate.map ev = (A.map ev).adjugate := ev.map_adjugate A
  rw [← hdet, SkewRibbonRecognition.Comparison.derivation_det_eq_trace,
    AddMonoidHom.map_trace, Matrix.map_mul, hAdj, hA, hT]

private theorem native_logDet_partial {n : ℕ} (D : BiasBoard w n)
    (f : ZRaw →+* K) (q : Fin (w + 1)) :
    (f.comp (biasFixUnit w)) (pderiv q D.coherentDet) /
      (f.comp (biasFixUnit w)) D.coherentDet =
        -Matrix.trace (D.embeddedInverse f * biasFiniteShift q) := by
  rw [native_entire_det_partial, RingHom.comp_apply, ← D.integralMatrix_det]
  have H : (D.integralMatrix.map f).det = f D.integralMatrix.det := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_det]
  change _ = -Matrix.trace (embeddedNegativeInverse (⟨D.rows, D.rows_strict.injective⟩ :
    Fin n ↪ Fin (w + 1)) (⟨D.cols, D.cols_strict.injective⟩ : Fin n ↪ Fin (w + 1))
    (D.integralMatrix.map f)⁻¹ * biasFiniteShift q)
  rw [native_trace_embed, neg_neg, Matrix.inv_def, Ring.inverse_eq_inv', H,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv]
  exact mul_comm _ _

end CoherentJacobi

/-- The common HH log-gradient theorem under the literal flag inclusions of the
two native surgeries. Jacobi differentiates the coherent determinant, so `q = 0`
is the derivative in the homogeneous unit before its specialization. -/
theorem BiasLocalRead.normalizedHead_logGradient_of_inclusions {w m n : ℕ} {K : Type*} [Field K]
    (L : BiasLocalRead w m n) (f : ZRaw →+* K) (hf : Function.Injective f)
    (hr : Set.range L.cap.rows ⊆ Set.range L.head.rows)
    (hc : ∀ i ∈ Set.range L.head.cols, i ≠ 0 → i ∈ Set.range L.cap.cols)
    (q : Fin (w + 1)) : L.normalizedHead f 0 q =
      biasLogGradient (f.comp (biasFixUnit w)) L.cap.coherentDet L.head.coherentDet q := by
  let H := (biasIntegralRaw w).map f
  let ca : Fin m ↪ Fin (w + 1) := ⟨L.cap.cols, L.cap.cols_strict.injective⟩
  let ra : Fin m ↪ Fin (w + 1) := ⟨L.cap.rows, L.cap.rows_strict.injective⟩
  let cb : Fin n ↪ Fin (w + 1) := ⟨L.head.cols, L.head.cols_strict.injective⟩
  let rb : Fin n ↪ Fin (w + 1) := ⟨L.head.rows, L.head.rows_strict.injective⟩
  have live {k : ℕ} (D : BiasBoard w k) : IsUnit (D.integralMatrix.map f).det := by
    rw [← RingHom.mapMatrix_apply, ← f.map_det]
    exact isUnit_iff_ne_zero.mpr (native_det_live D f hf)
  have ha : H.submatrix ra ca * (L.cap.integralMatrix.map f)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (live L.cap)
  have ha' : (L.cap.integralMatrix.map f)⁻¹ * H.submatrix ra ca = 1 :=
    Matrix.nonsing_inv_mul _ (live L.cap)
  have hb : H.submatrix rb cb * (L.head.integralMatrix.map f)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (live L.head)
  have hz : (0 : Fin (w + 1)) ∉ Set.range ca := fun ⟨i, hi⟩ => L.cap_no_zero i hi
  have hh : L.head.embeddedInverse f - L.cap.embeddedInverse f =
      Matrix.vecMulVec (L.cap.capCreation f) (L.head.embeddedInverse f 0) :=
    native_cap_inverse_difference ra ca rb cb H _ _ 0 ha ha' hb hz hr hc
  rw [L.normalizedHead_first_row_shift, biasLogGradient,
    native_logDet_partial L.cap f, native_logDet_partial L.head f]
  have hsign : -Matrix.trace (L.cap.embeddedInverse f * biasFiniteShift q) -
      -Matrix.trace (L.head.embeddedInverse f * biasFiniteShift q) =
      Matrix.trace (L.head.embeddedInverse f * biasFiniteShift q) -
        Matrix.trace (L.cap.embeddedInverse f * biasFiniteShift q) := by abel
  rw [hsign]
  rw [← Matrix.trace_sub, ← Matrix.sub_mul, hh, Matrix.trace_mul_comm,
    Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, Matrix.mulVec, dotProduct_comm]

/-- HH live head: the true cap is the actual `(s,0)` cofactor. The use of ranges
records the deletion independently of its sorted matrix indexing. -/
theorem BiasLocalRead.normalizedHead_logGradient_delete {w n : ℕ} {K : Type*} [Field K]
    (L : BiasLocalRead w n (n + 1)) (f : ZRaw →+* K) (hf : Function.Injective f)
    (s q : Fin (w + 1))
    (hrows : Set.range L.cap.rows = Set.range L.head.rows \ {s})
    (hcols : Set.range L.cap.cols = Set.range L.head.cols \ {0}) :
    L.normalizedHead f 0 q = biasLogGradient (f.comp (biasFixUnit w))
      L.cap.coherentDet L.head.coherentDet q := by
  apply L.normalizedHead_logGradient_of_inclusions f hf _ _ q
  · rw [hrows]
    exact Set.sdiff_subset
  · intro i hi hne
    rw [hcols]
    exact ⟨hi, hne⟩

/-- HH zero head with nonzero contact: replacement of the actual column zero
leaves the rows unchanged and keeps all the positive head columns. -/
theorem BiasLocalRead.normalizedHead_logGradient_replace {w n : ℕ} {K : Type*} [Field K]
    (L : BiasLocalRead w n n) (f : ZRaw →+* K) (hf : Function.Injective f)
    (t q : Fin (w + 1))
    (hrows : Set.range L.cap.rows = Set.range L.head.rows)
    (hcols : Set.range L.cap.cols = insert t (Set.range L.head.cols \ {0})) :
    L.normalizedHead f 0 q = biasLogGradient (f.comp (biasFixUnit w))
      L.cap.coherentDet L.head.coherentDet q := by
  apply L.normalizedHead_logGradient_of_inclusions f hf _ _ q
  · rw [hrows]
  · intro i hi hne
    rw [hcols]
    exact Or.inr ⟨hi, hne⟩

/-- At the zero contact there is no replacement: the cap and zero head coincide. -/
theorem BiasLocalRead.normalizedHead_logGradient_zero_contact {w n : ℕ} {K : Type*} [Field K]
    (L : BiasLocalRead w n n) (f : ZRaw →+* K) (h : L.head = L.cap)
    (q : Fin (w + 1)) : L.normalizedHead f 0 q =
      biasLogGradient (f.comp (biasFixUnit w)) L.cap.coherentDet L.head.coherentDet q :=
  L.normalizedHead_logGradient_of_eq f h q

/-- The two native source rows together are exactly the gradient of the quotient
of the paired cap and head determinants. This supplies the native-source receipt
of `ordinary_hh_no_variation_of_actual_rows`; it gives no same-index transfer
to the mate. -/
theorem native_paired_head_logGradient {w m n a b : ℕ} {K : Type*} [Field K]
    (Lm : BiasLocalRead w m n) (Lp : BiasLocalRead w a b)
    (f : ZRaw →+* K) (hf : Function.Injective f)
    (hrm : Set.range Lm.cap.rows ⊆ Set.range Lm.head.rows)
    (hrp : Set.range Lp.cap.rows ⊆ Set.range Lp.head.rows)
    (hcm : ∀ i ∈ Set.range Lm.head.cols, i ≠ 0 → i ∈ Set.range Lm.cap.cols)
    (hcp : ∀ i ∈ Set.range Lp.head.cols, i ≠ 0 → i ∈ Set.range Lp.cap.cols)
    (q : Fin (w + 1)) :
    Lm.normalizedHead f 0 q + Lp.normalizedHead f 0 q =
      biasLogGradient (f.comp (biasFixUnit w))
        (Lm.cap.coherentDet * Lp.cap.coherentDet)
        (Lm.head.coherentDet * Lp.head.coherentDet) q := by
  rw [Lm.normalizedHead_logGradient_of_inclusions f hf hrm hcm,
    Lp.normalizedHead_logGradient_of_inclusions f hf hrp hcp]
  let ev := f.comp (biasFixUnit w)
  have live {k : ℕ} (D : BiasBoard w k) : ev D.coherentDet ≠ 0 := by
    change f (biasFixUnit w D.coherentDet) ≠ 0
    rw [← D.integralMatrix_det]
    exact native_det_live D f hf
  have hcM := live Lm.cap
  have hcP := live Lp.cap
  have hhM := live Lm.head
  have hhP := live Lp.head
  change biasLogGradient ev _ _ q + biasLogGradient ev _ _ q =
    biasLogGradient ev _ _ q
  simp only [biasLogGradient, pderiv_mul, map_add, map_mul]
  field_simp [hcM, hcP, hhM, hhP]
  ring

end

end SkewRestorationBash
