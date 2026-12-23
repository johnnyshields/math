/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ActualWeakCap
import SkewRestorationBash.GlobalWholeQ
import SkewRestorationBash.PackedCapPrefixes
import SkewRestorationBash.PureCellSynchronization
import SkewRibbonRecognition.Comparison.LandingStageC2Const
import SkewRibbonRecognition.Comparison.Currents
import SkewRibbonPeriod.Empty.KappaLead
import SkewRibbonRecognition.Endpoints.LambdaBridge
import SkewAreaInduction.SingleAnchorRestoration
import SkewGluing.SchurFunction
import SkewRibbonPeriod.Aligned.Lift.TailCompare

/-!
# Individual middle determinant and rank

The complete cap comparison uses the original paired product. The log-derivative
trace gives the determinant, and the raw trace counts all retained flags, including
fixed scalar units. These observations do not order the strict blocks of a middle.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewCofactorIndependence (CompleteRing betaBoard complete)
open SkewCoframeRigidity.Coframe (CohField CohRing cohLetters physInclude physInclude_injective)
open SkewCoframeRigidity.CapRecognition (WeakCap)
open SkewRibbonRecognition.Comparison (partialField partialField_coordElt coordElt
  derivation_det_eq_trace exists_rat_of_partialField_eq_zero)
open SkewRibbonPeriod (LeadC leadC_betaDet)

noncomputable local instance (priority := 1100) : Algebra ℚ CohField :=
  OreLocalization.instAlgebra

private theorem weak_det_eq_betaDet {r : ℕ} (B : WeakCap r) :
    B.detA = SkewGluing.betaDet B.X B.Y := by
  simp only [WeakCap.detA, betaBoard, SkewGluing.betaDet,
    SkewRibbonRecognition.Endpoints.complete_eq_hh]

private theorem complete_embed_inj : Function.Injective completeIntoCohField :=
  (IsFractionRing.injective CohRing CohField).comp physInclude_injective

private theorem gauge_commutes_toeplitz {n : ℕ} (B : PhysicalCoframeCap n) (a : ℕ → CohField) :
    Commute (B.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField)
      (Shields.toeplitzLower a (n + 1)) := by
  change Shields.toeplitzLower B.coefficients (n + 1) * Shields.toeplitzLower a (n + 1) =
    Shields.toeplitzLower a (n + 1) * Shields.toeplitzLower B.coefficients (n + 1)
  rw [Shields.toeplitzLower_mul, Shields.toeplitzLower_mul]
  congr 1
  funext k
  simp only [Shields.convCoeff]
  rw [← Finset.sum_range_reflect (fun j => a (k - j) * B.coefficients j) (k + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk := Finset.mem_range_succ_iff.mp hj
  rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega, mul_comm]

private theorem embedded_trace {ι I C : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I] [Fintype C] (r : I ↪ ι) (c : C ↪ ι) (V : Matrix C I CohField)
    (T : Matrix ι ι CohField) :
    Matrix.trace (embeddedNegativeInverse r c V * T) = -Matrix.trace (V * T.submatrix r c) := by
  let S := (1 : Matrix ι ι CohField).submatrix r id
  let U := ((1 : Matrix ι ι CohField).submatrix c id).transpose
  have hST : S * T = T.submatrix r id := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (r i)]
    · change (1 : Matrix ι ι CohField) (r i) (r i) * T (r i) j = T (r i) j
      rw [Matrix.one_apply_eq, one_mul]
    · intro k _ h
      change (1 : Matrix ι ι CohField) (r i) k * T k j = 0
      rw [Matrix.one_apply_ne (Ne.symm h), zero_mul]
    · simp
  have hSU : S * T * U = T.submatrix r c := by
    rw [hST]
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (c j)]
    · change T (r i) (c j) * (1 : Matrix ι ι CohField) (c j) (c j) = T (r i) (c j)
      rw [Matrix.one_apply_eq, mul_one]
    · intro k _ h
      change T (r i) k * (1 : Matrix ι ι CohField) (c j) k = 0
      rw [Matrix.one_apply_ne (Ne.symm h), mul_zero]
    · simp
  change Matrix.trace (-(U * V * S) * T) = _
  rw [Matrix.neg_mul, Matrix.trace_neg]
  congr 1
  calc
    _ = Matrix.trace (U * (V * (S * T))) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((V * (S * T)) * U) := Matrix.trace_mul_comm _ _
    _ = _ := by rw [Matrix.mul_assoc, hSU]

private theorem raw_partial_entry {n k : ℕ} (i j : Fin (n + 1)) :
    partialField k (physicalRawMatrix (n + 1) i j) =
      if k = 0 then 0 else physicalShift (n + 1) k i j := by
  rw [physicalRawMatrix, Shields.toeplitzLower_apply, physical_shift_apply]
  by_cases hji : j.val ≤ i.val
  · rw [ite_eq_left hji]
    by_cases hij : i.val = j.val
    · have hsub : i.val - j.val = 0 := by omega
      rw [hsub]
      simp [physicalLetters, hij]
    · have hn : i.val - j.val ≠ 0 := by omega
      rw [physicalLetters, ite_eq_right hn]
      change partialField k (coordElt (i.val - j.val)) = _
      rw [partialField_coordElt]
      by_cases hk : k = 0
      · simp [hk, Ne.symm hn]
      · simp [hk, show k = i.val - j.val ↔ i.val = j.val + k by omega]
  · simp [hji, show i.val ≠ j.val + k by omega]

private theorem partial_cap_det {n r k : ℕ} (B : WeakCap r)
    (hb : ∀ i, B.X i < ((n + 1 : ℕ) : ℤ)) (hk : k ≠ 0) :
    let A := weakCapRawSubmatrix B hb
    let Q := (physicalCoframeCapOfWeakCap B hb).normalized
    partialField k A.det / A.det = -Matrix.trace (Q * physicalShift (n + 1) k) := by
  intro A Q
  let rows := weakCapRowEmbedding B hb
  let cols := weakCapColEmbedding B hb
  let T := physicalShift (n + 1) k
  let K := physicalCoframeCapOfWeakCap B hb
  have hT : A.map (partialField k) = T.submatrix rows cols := by
    ext i j
    change partialField k (physicalRawMatrix (n + 1) (rows i) (cols j)) = T (rows i) (cols j)
    rw [raw_partial_entry, ite_eq_right hk]
  have hP : K.negativeInverse = embeddedNegativeInverse rows cols A⁻¹ := by
    exact (physical_coframe_cap_of_embeddings_preserves rows cols A⁻¹ _ _ _ _).2.2
  have hQ : Matrix.trace (Q * T) = Matrix.trace (K.negativeInverse * T) := by
    exact trace_normalized_inverse_mul K.gauge K.negativeInverse T (gauge_commutes_toeplitz K _)
  rw [hQ, hP, embedded_trace, neg_neg, derivation_det_eq_trace, hT, Matrix.inv_def,
    Ring.inverse_eq_inv', Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem partial_cap_det_fixed {n r k : ℕ} (B : WeakCap r)
    (hb : ∀ i, B.X i < ((n + 1 : ℕ) : ℤ)) (hk : k = 0 ∨ n < k) :
    partialField k (weakCapRawSubmatrix B hb).det = 0 := by
  rw [derivation_det_eq_trace]
  have hZ : (weakCapRawSubmatrix B hb).map (partialField k) = 0 := by
    ext i j
    let a := weakCapRowEmbedding B hb i
    let b := weakCapColEmbedding B hb j
    change partialField k (physicalRawMatrix (n + 1) a b) = 0
    rw [raw_partial_entry]
    rcases hk with rfl | hk
    · simp
    · rw [ite_eq_right (by omega), physical_shift_apply]
      have ha := a.isLt
      exact ite_eq_right (by omega)
  rw [hZ, Matrix.mul_zero, Matrix.trace_zero]

private theorem weak_cap_det_embed {n r : ℕ} (B : WeakCap r)
    (hb : ∀ i, B.X i < ((n + 1 : ℕ) : ℤ)) :
    (weakCapRawSubmatrix B hb).det = completeIntoCohField B.detA := by
  rw [weak_cap_raw_submatrix_eq_map_betaBoard]
  exact (RingHom.map_det completeIntoCohField (betaBoard B.X B.Y)).symm

private theorem weak_cap_trace_rank {n r : ℕ} (B : WeakCap r)
    (hb : ∀ i, B.X i < ((n + 1 : ℕ) : ℤ)) :
    -Matrix.trace ((physicalCoframeCapOfWeakCap B hb).normalized * physicalRawMatrix (n + 1)) =
      (r : CohField) := by
  let Q := physicalCoframeCapOfWeakCap B hb
  have h := neg_trace_normalized_embedded_inverse Q.rowEmbedding Q.colEmbedding
    (physicalRawMatrix (n + 1)) Q.inverse Q.gauge Q.inverse_mul_raw (gauge_commutes_toeplitz Q _)
  have hc : Fintype.card ↥Q.cols = r := by
    rw [Fintype.card_coe]
    change (Finset.univ.map (weakCapColEmbedding B hb)).card = r
    simp
  simpa only [PhysicalCoframeCap.normalized, PhysicalCoframeCap.negativeInverse, hc] using h

private theorem unit_lightest_removes_rational {f g : CompleteRing} {q : ℚ}
    {a b : ℕ+ →₀ ℕ} (hf : LeadC f a 1) (hg : LeadC g b 1)
    (h : f = MvPolynomial.C q * g) : f = g := by
  have hq : q ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at h
    have e := hf.1
    rw [h, AddMonoidAlgebra.coeff_zero] at e
    exact zero_ne_one e
  have coeff (m : ℕ+ →₀ ℕ) : f.coeff m = q * g.coeff m := by
    rw [h, MvPolynomial.coeff_C_mul]
  have aa : g.coeff a ≠ 0 := by
    intro hz
    have e := coeff a
    rw [hf.1, hz, mul_zero] at e
    exact one_ne_zero e
  have bb : f.coeff b ≠ 0 := by rw [coeff b, hg.1, mul_one]; exact hq
  have e : a = b := by
    by_contra hne
    exact (not_lt_of_ge (hf.2 b bb (Ne.symm hne)).le) (hg.2 a aa hne)
  have hq' : q = 1 := by
    have h' := coeff a
    rw [hf.1, e, hg.1, mul_one] at h'
    exact h'.symm
  rw [h, hq', map_one, one_mul]

/-- The unequal paired observation on four complete weak caps identifies the exact
physical determinant product and full size, including all genuine unit flags. -/
theorem paired_weak_cap_determinant_rank {n a b c d : ℕ}
    (A : WeakCap a) (B : WeakCap b) (C : WeakCap c) (D : WeakCap d)
    (ha : ∀ i, A.X i < ((n + 1 : ℕ) : ℤ)) (hb : ∀ i, B.X i < ((n + 1 : ℕ) : ℤ))
    (hc : ∀ i, C.X i < ((n + 1 : ℕ) : ℤ)) (hd : ∀ i, D.X i < ((n + 1 : ℕ) : ℤ))
    (h : truncatedMul (coframeCoefficients (physicalCoframeCapOfWeakCap A ha).gauge)
            (coframeCoefficients (physicalCoframeCapOfWeakCap B hb).gauge) =
          truncatedMul (coframeCoefficients (physicalCoframeCapOfWeakCap C hc).gauge)
            (coframeCoefficients (physicalCoframeCapOfWeakCap D hd).gauge)) :
    A.detA * B.detA = C.detA * D.detA ∧ a + b = c + d := by
  let e := completeIntoCohField
  let a' := (weakCapRawSubmatrix A ha).det
  let b' := (weakCapRawSubmatrix B hb).det
  let c' := (weakCapRawSubmatrix C hc).det
  let d' := (weakCapRawSubmatrix D hd).det
  have ha' : a' ≠ 0 := weak_cap_raw_submatrix_det_ne_zero A ha
  have hb' : b' ≠ 0 := weak_cap_raw_submatrix_det_ne_zero B hb
  have hc' : c' ≠ 0 := weak_cap_raw_submatrix_det_ne_zero C hc
  have hd' : d' ≠ 0 := weak_cap_raw_submatrix_det_ne_zero D hd
  have hQ := normalized_pair_eq_of_truncated_product _ _ _ _ h
  have hR := congrArg (fun Q => -Matrix.trace (Q * physicalRawMatrix (n + 1))) hQ
  simp only [Matrix.add_mul, Matrix.trace_add, neg_add, weak_cap_trace_rank, ← Nat.cast_add] at hR
  refine ⟨?_, Nat.cast_inj.mp hR⟩
  have log_mul (k : ℕ) (x y : CohField) (hx : x ≠ 0) (hy : y ≠ 0) :
      partialField k (x * y) / (x * y) = partialField k x / x + partialField k y / y := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hfix (k : ℕ) : partialField k ((a' * b') / (c' * d')) = 0 := by
    rw [Derivation.leibniz_div]
    by_cases hk : k = 0 ∨ n < k
    · simp only [a', b', c', d', Derivation.leibniz, partial_cap_det_fixed _ _ hk,
        smul_zero, add_zero, sub_self]
    · have hz : k ≠ 0 := fun h0 => hk (Or.inl h0)
      have he := congrArg (fun Q => -Matrix.trace (Q * physicalShift (n + 1) k)) hQ
      simp only [Matrix.add_mul, Matrix.trace_add, neg_add,
        ← partial_cap_det A ha hz, ← partial_cap_det B hb hz,
        ← partial_cap_det C hc hz, ← partial_cap_det D hd hz] at he
      change partialField k a' / a' + partialField k b' / b' =
        partialField k c' / c' + partialField k d' / d' at he
      rw [← log_mul k a' b' ha' hb', ← log_mul k c' d' hc' hd'] at he
      have hcross : (c' * d') * partialField k (a' * b') =
          (a' * b') * partialField k (c' * d') := by
        field_simp [ha', hb', hc', hd'] at he
        linear_combination he
      simp only [smul_eq_mul]
      rw [hcross, sub_self, mul_zero]
  obtain ⟨q, hq⟩ := exists_rat_of_partialField_eq_zero _ hfix
  have hcoe : e (A.detA * B.detA) = e (MvPolynomial.C q * (C.detA * D.detA)) := by
    rw [map_mul, map_mul, map_mul, ← weak_cap_det_embed A ha, ← weak_cap_det_embed B hb,
      ← weak_cap_det_embed C hc, ← weak_cap_det_embed D hd]
    have hq' : e (MvPolynomial.C q) = (q : CohField) := eq_ratCast (e.comp MvPolynomial.C) q
    rw [hq', ← hq]
    change a' * b' = (a' * b') / (c' * d') * (c' * d')
    exact (div_mul_cancel₀ _ (mul_ne_zero hc' hd')).symm
  have laf := (leadC_betaDet A.X_anti A.Y_anti A.Y_le).mul
    (leadC_betaDet B.X_anti B.Y_anti B.Y_le)
  have lag := (leadC_betaDet C.X_anti C.Y_anti C.Y_le).mul
    (leadC_betaDet D.X_anti D.Y_anti D.Y_le)
  exact unit_lightest_removes_rational (by simpa only [weak_det_eq_betaDet, one_mul] using laf)
    (by simpa only [weak_det_eq_betaDet, one_mul] using lag) (complete_embed_inj hcoe)

section Families

variable {ι κ : Type*} {size : ι → ℕ} {size' : κ → ℕ}

/-- The logarithmic derivative of a finite product of powers, in multiplicative form. -/
private theorem partial_prod_pow [DecidableEq ι] (k : ℕ) (s : Finset ι) (x : ι → CohField)
    (hx : ∀ i, x i ≠ 0) (w : ι → ℕ) :
    partialField k (∏ i ∈ s, x i ^ w i) =
      (∏ i ∈ s, x i ^ w i) * ∑ i ∈ s, (w i : CohField) * (partialField k (x i) / x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Derivation.leibniz, ih,
      Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    have hxi := hx i
    have hP : (∏ j ∈ s, x j ^ w j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hx j)
    rcases Nat.eq_zero_or_pos (w i) with hw | hw
    · simp [hw]
    · have : x i ^ w i = x i ^ (w i - 1) * x i := by
        rw [← pow_succ]; congr 1; omega
      rw [this]
      field_simp
      ring

private theorem leadC_prod_pow [DecidableEq ι] (s : Finset ι) (f : ι → CompleteRing) (w : ι → ℕ)
    (hf : ∀ i, ∃ m, LeadC (f i) m 1) :
    ∃ m, LeadC (∏ i ∈ s, f i ^ w i) m 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa using SkewRibbonPeriod.leadC_one⟩
  | insert i s hi ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨m', hm'⟩ := hf i
    refine ⟨w i • m' + m, ?_⟩
    have := (hm'.pow (w i)).mul hm
    rw [Finset.prod_insert hi]
    simpa using this

/-- **`a25mixed:determinant-rank`** for finite families with multiplicities, from the complete
operator identity `∑ a i • Q_{B i} = ∑ b j • Q_{D j}`: the exact physical determinant identity and
the identity of total sizes, including all genuine unit flags. -/
theorem weak_cap_family_determinant_rank_of_Q [DecidableEq ι] [DecidableEq κ] {n : ℕ}
    (s : Finset ι) (t : Finset κ) (a : ι → ℕ) (b : κ → ℕ)
    (B : ∀ i, WeakCap (size i)) (D : ∀ j, WeakCap (size' j))
    (hB : ∀ i x, (B i).X x < ((n + 1 : ℕ) : ℤ)) (hD : ∀ j x, (D j).X x < ((n + 1 : ℕ) : ℤ))
    (hQ : ∑ i ∈ s, a i • (physicalCoframeCapOfWeakCap (B i) (hB i)).normalized =
      ∑ j ∈ t, b j • (physicalCoframeCapOfWeakCap (D j) (hD j)).normalized) :
    ∏ i ∈ s, (B i).detA ^ a i = ∏ j ∈ t, (D j).detA ^ b j ∧
      ∑ i ∈ s, a i * size i = ∑ j ∈ t, b j * size' j := by
  let e := completeIntoCohField
  let a' : ι → CohField := fun i => (weakCapRawSubmatrix (B i) (hB i)).det
  let b' : κ → CohField := fun j => (weakCapRawSubmatrix (D j) (hD j)).det
  have ha' : ∀ i, a' i ≠ 0 := fun i => weak_cap_raw_submatrix_det_ne_zero (B i) (hB i)
  have hb' : ∀ j, b' j ≠ 0 := fun j => weak_cap_raw_submatrix_det_ne_zero (D j) (hD j)
  have wtr : ∀ i, Matrix.trace ((physicalCoframeCapOfWeakCap (B i) (hB i)).normalized *
      physicalRawMatrix (n + 1)) = -(size i : CohField) := fun i => by
    have := weak_cap_trace_rank (B i) (hB i)
    linear_combination (-1 : CohField) * this
  have wtr' : ∀ j, Matrix.trace ((physicalCoframeCapOfWeakCap (D j) (hD j)).normalized *
      physicalRawMatrix (n + 1)) = -(size' j : CohField) := fun j => by
    have := weak_cap_trace_rank (D j) (hD j)
    linear_combination (-1 : CohField) * this
  have hR := congrArg (fun Q => Matrix.trace (Q * physicalRawMatrix (n + 1))) hQ
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, wtr, wtr',
    smul_neg, Finset.sum_neg_distrib, neg_inj] at hR
  simp only [nsmul_eq_mul] at hR
  refine ⟨?_, ?_⟩
  swap
  · have h2 : ((∑ i ∈ s, a i * size i : ℕ) : CohField) =
        ((∑ j ∈ t, b j * size' j : ℕ) : CohField) := by
      push_cast; exact hR
    exact Nat.cast_inj.mp h2
  have hAne : (∏ i ∈ s, a' i ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ha' i)
  have hCne : (∏ j ∈ t, b' j ^ b j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hb' j)
  have hfix (k : ℕ) : partialField k ((∏ i ∈ s, a' i ^ a i) / ∏ j ∈ t, b' j ^ b j) = 0 := by
    have hA := partial_prod_pow k s a' ha' a
    have hC := partial_prod_pow k t b' hb' b
    rw [Derivation.leibniz_div]
    by_cases hk : k = 0 ∨ n < k
    · have z1 : ∀ i ∈ s, partialField k (a' i) = 0 := fun i _ =>
        partial_cap_det_fixed (B i) (hB i) hk
      have z2 : ∀ j ∈ t, partialField k (b' j) = 0 := fun j _ =>
        partial_cap_det_fixed (D j) (hD j) hk
      rw [Finset.sum_eq_zero fun i hi => by rw [z1 i hi]; simp, mul_zero] at hA
      rw [Finset.sum_eq_zero fun j hj => by rw [z2 j hj]; simp, mul_zero] at hC
      rw [hA, hC]; simp
    · have hz : k ≠ 0 := fun h0 => hk (Or.inl h0)
      have he := congrArg (fun Q => -Matrix.trace (Q * physicalShift (n + 1) k)) hQ
      simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul] at he
      have e1 : (-∑ i ∈ s, a i • Matrix.trace ((physicalCoframeCapOfWeakCap (B i) (hB i)).normalized *
          physicalShift (n + 1) k)) = ∑ i ∈ s, (a i : CohField) * (partialField k (a' i) / a' i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := partial_cap_det (B i) (hB i) hz
        simp only [a', nsmul_eq_mul]
        rw [this]; ring
      have e2 : (-∑ j ∈ t, b j • Matrix.trace ((physicalCoframeCapOfWeakCap (D j) (hD j)).normalized *
          physicalShift (n + 1) k)) = ∑ j ∈ t, (b j : CohField) * (partialField k (b' j) / b' j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have := partial_cap_det (D j) (hD j) hz
        simp only [b', nsmul_eq_mul]
        rw [this]; ring
      have hS : ∑ i ∈ s, (a i : CohField) * (partialField k (a' i) / a' i) =
          ∑ j ∈ t, (b j : CohField) * (partialField k (b' j) / b' j) := by
        rw [← e1, ← e2]; exact he
      simp only [smul_eq_mul]
      rw [hA, hC, hS]
      field_simp
      ring
  obtain ⟨q, hq⟩ := exists_rat_of_partialField_eq_zero _ hfix
  have hea : ∀ i, e (B i).detA = a' i := fun i => (weak_cap_det_embed (B i) (hB i)).symm
  have heb : ∀ j, e (D j).detA = b' j := fun j => (weak_cap_det_embed (D j) (hD j)).symm
  have hcoe : e (∏ i ∈ s, (B i).detA ^ a i) =
      e (MvPolynomial.C q * ∏ j ∈ t, (D j).detA ^ b j) := by
    rw [map_mul, map_prod, map_prod]
    simp only [map_pow, hea, heb]
    have hq' : e (MvPolynomial.C q) = (q : CohField) := eq_ratCast (e.comp MvPolynomial.C) q
    rw [hq', ← hq]
    exact (div_mul_cancel₀ _ hCne).symm
  have lf := leadC_prod_pow s (fun i => (B i).detA) a fun i =>
    ⟨_, by rw [weak_det_eq_betaDet]; exact leadC_betaDet (B i).X_anti (B i).Y_anti (B i).Y_le⟩
  have lg := leadC_prod_pow t (fun j => (D j).detA) b fun j =>
    ⟨_, by rw [weak_det_eq_betaDet]; exact leadC_betaDet (D j).X_anti (D j).Y_anti (D j).Y_le⟩
  obtain ⟨m1, hm1⟩ := lf
  obtain ⟨m2, hm2⟩ := lg
  exact unit_lightest_removes_rational hm1 hm2 (complete_embed_inj hcoe)

/-- **`a25mixed:determinant-rank`** for finite families with multiplicities.  Equal truncated
products of the actual cap multipliers, with multiplicities `a i` and `b j`, give the exact
physical determinant identity and the identity of total sizes, including all genuine unit flags. -/
theorem weak_cap_family_determinant_rank [DecidableEq ι] [DecidableEq κ] {n : ℕ}
    (s : Finset ι) (t : Finset κ) (a : ι → ℕ) (b : κ → ℕ)
    (B : ∀ i, WeakCap (size i)) (D : ∀ j, WeakCap (size' j))
    (hB : ∀ i x, (B i).X x < ((n + 1 : ℕ) : ℤ)) (hD : ∀ j x, (D j).X x < ((n + 1 : ℕ) : ℤ))
    (h : coframeCoefficients (weightedCoframeProduct s a
          (fun i => physicalCoframeCapOfWeakCap (B i) (hB i))) =
        coframeCoefficients (weightedCoframeProduct t b
          (fun j => physicalCoframeCapOfWeakCap (D j) (hD j)))) :
    ∏ i ∈ s, (B i).detA ^ a i = ∏ j ∈ t, (D j).detA ^ b j ∧
      ∑ i ∈ s, a i * size i = ∑ j ∈ t, b j * size' j :=
  weak_cap_family_determinant_rank_of_Q s t a b B D hB hD
    (weighted_normalized_eq_of_two_coframe_products s t a b
      (fun i => physicalCoframeCapOfWeakCap (B i) (hB i))
      (fun j => physicalCoframeCapOfWeakCap (D j) (hD j)) h)

end Families

section TrueBands

variable {r : ℕ}

/-- Keep exactly the indicated original proper slots, in their original decreasing
orders. The same slot set is used on both sides of an actual square cut. -/
noncomputable def weakCapRestrict (B : WeakCap r) (s : Finset (Fin r)) : WeakCap s.card where
  X := B.X ∘ s.orderEmbOfFin rfl
  Y := B.Y ∘ s.orderEmbOfFin rfl
  X_anti := B.X_anti.comp_strictMono (s.orderEmbOfFin rfl).strictMono
  Y_anti := B.Y_anti.comp_strictMono (s.orderEmbOfFin rfl).strictMono
  Y_pos i := B.Y_pos (s.orderEmbOfFin rfl i)
  Y_le i := B.Y_le (s.orderEmbOfFin rfl i)

/-- Half-turn both complete lists at the actual top. A genuine unit stays a unit. -/
def weakCapReflect (B : WeakCap r) (S : ℤ) (hS : ∀ i, B.X i < S) : WeakCap r where
  X i := S - B.Y i.rev
  Y i := S - B.X i.rev
  X_anti := by
    intro i j hij
    have h := B.Y_anti (Fin.rev_lt_rev.mpr hij)
    change S - B.Y j.rev < S - B.Y i.rev
    omega
  Y_anti := by
    intro i j hij
    have h := B.X_anti (Fin.rev_lt_rev.mpr hij)
    change S - B.X j.rev < S - B.X i.rev
    omega
  Y_pos i := sub_pos.mpr (hS i.rev)
  Y_le i := sub_le_sub_left (B.Y_le i.rev) S

private theorem weak_cap_reflect_det (B : WeakCap r) (S : ℤ) (hS : ∀ i, B.X i < S) :
    (weakCapReflect B S hS).detA = B.detA := by
  have hmat : betaBoard (weakCapReflect B S hS).X (weakCapReflect B S hS).Y =
      (betaBoard B.X B.Y).transpose.submatrix Fin.revPerm Fin.revPerm := by
    apply Matrix.ext
    intro i j
    change complete ((S - B.Y i.rev) - (S - B.X j.rev)) = complete (B.X j.rev - B.Y i.rev)
    congr 1
    ring
  rw [WeakCap.detA, hmat, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
  rfl

private noncomputable def retainedSquare (B : WeakCap r) (s : Finset (Fin r)) :
    Matrix (↥s) (↥s) CompleteRing := (betaBoard B.X B.Y).submatrix Subtype.val Subtype.val

private noncomputable def retainedOrder (s : Finset (Fin r)) : Fin s.card ≃ ↥s :=
  Equiv.ofBijective (fun i => ⟨s.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem s rfl i⟩) (by
    constructor
    · intro i j h
      exact (s.orderEmbOfFin rfl).injective (congrArg Subtype.val h)
    · intro x
      have hx : x.val ∈ Set.range (s.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact x.property
      obtain ⟨i, hi⟩ := hx
      exact ⟨i, Subtype.ext hi⟩)

private theorem restricted_cap_det (B : WeakCap r) (s : Finset (Fin r)) :
    (weakCapRestrict B s).detA = (retainedSquare B s).det := by
  exact Matrix.det_submatrix_equiv_self (retainedOrder s) (retainedSquare B s)

private theorem retained_univ_det (B : WeakCap r) :
    (retainedSquare B Finset.univ).det = B.detA := by
  let e : (↥(Finset.univ : Finset (Fin r))) ≃ Fin r :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Matrix.det_submatrix_equiv_self e (betaBoard B.X B.Y)

private noncomputable def bandSplit (B : WeakCap r) (s : Finset (Fin r)) (k : ℤ) :
    (↥(s.filter (fun i => B.X i < k)) ⊕ ↥(s.filter (fun i => ¬ B.X i < k))) ≃ ↥s :=
  let a := s.filter (fun i => B.X i < k)
  let b := s.filter (fun i => ¬ B.X i < k)
  let join : ↥a ⊕ ↥b → ↥s := Sum.elim
    (fun i => ⟨i.val, (Finset.mem_filter.mp i.property).1⟩)
    (fun i => ⟨i.val, (Finset.mem_filter.mp i.property).1⟩)
  let branch : ↥s → ↥a ⊕ ↥b := fun i =>
    if h : B.X i.val < k then
      Sum.inl ⟨i.val, Finset.mem_filter.mpr ⟨i.property, h⟩⟩
    else Sum.inr ⟨i.val, Finset.mem_filter.mpr ⟨i.property, h⟩⟩
  { toFun := join
    invFun := branch
    left_inv := by
      rintro (i | i)
      · have h : B.X i.val < k := (Finset.mem_filter.mp i.property).2
        simp only [branch, join, Sum.elim_inl, dite_eq_left h]
        rfl
      · have h : ¬ B.X i.val < k := (Finset.mem_filter.mp i.property).2
        simp only [branch, join, Sum.elim_inr, dite_eq_right h]
        rfl
    right_inv := by
      intro i
      by_cases hi : B.X i.val < k
      · simp only [branch, dite_eq_left hi, join, Sum.elim_inl]
      · simp only [branch, dite_eq_right hi, join, Sum.elim_inr] }

private theorem retained_det_at_cut (B : WeakCap r) (s : Finset (Fin r)) (k : ℤ)
    (hcut : ∀ i, B.X i < k ↔ B.Y i < k) :
    (retainedSquare B s).det =
      (retainedSquare B (s.filter fun i => B.X i < k)).det *
      (retainedSquare B (s.filter fun i => ¬ B.X i < k)).det := by
  let a := s.filter (fun i => B.X i < k)
  let b := s.filter (fun i => ¬ B.X i < k)
  let e := bandSplit B s k
  let M := retainedSquare B s
  let V := ((betaBoard B.X B.Y).submatrix (Subtype.val : ↥b → Fin r)
    (Subtype.val : ↥a → Fin r))
  have hm : M.submatrix e e = Matrix.fromBlocks (retainedSquare B a) 0 V (retainedSquare B b) := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · have hi : B.X i.val < k := (Finset.mem_filter.mp i.property).2
      have hj : k ≤ B.Y j.val :=
        not_lt.mp (fun h => (Finset.mem_filter.mp j.property).2 ((hcut j.val).mpr h))
      change complete (B.X i.val - B.Y j.val) = 0
      exact SkewCofactorIndependence.complete_of_neg (by omega)
    · rfl
    · rfl
  change M.det = (retainedSquare B a).det * (retainedSquare B b).det
  rw [← Matrix.det_submatrix_equiv_self e M, hm, Matrix.det_fromBlocks_zero₁₂]

/-- The literal middle flags lie on the open band `w < k < p`. -/
def middleSlots (B : WeakCap r) (p w : ℕ) : Finset (Fin r) :=
  (Finset.univ.filter (fun i => (w : ℤ) < B.X i)).filter (fun i => B.X i < (p : ℤ))

/-- The complete middle, including all coincident row and column labels. -/
noncomputable def middleWeakCap (B : WeakCap r) (p w : ℕ) : WeakCap (middleSlots B p w).card :=
  weakCapRestrict B (middleSlots B p w)

def lowerCapSlots (B : WeakCap r) (p : ℕ) : Finset (Fin r) :=
  Finset.univ.filter (fun i => B.X i < (p : ℤ))

def upperCapSlots (B : WeakCap r) (w : ℕ) : Finset (Fin r) :=
  Finset.univ.filter (fun i => (w : ℤ) < B.X i)

/-- The actual lower complete cap before its true terminal cut. -/
noncomputable def lowerWeakCap (B : WeakCap r) (p : ℕ) : WeakCap (lowerCapSlots B p).card :=
  weakCapRestrict B (lowerCapSlots B p)

/-- The actual upper complete cap after reflection in the true top `p+w`. -/
noncomputable def upperWeakCap (B : WeakCap r) (p w : ℕ) (hS : ∀ i, B.X i < ((p + w : ℕ) : ℤ)) :
    WeakCap (upperCapSlots B w).card :=
  weakCapReflect (weakCapRestrict B (upperCapSlots B w)) ((p + w : ℕ) : ℤ)
    (fun i => hS ((upperCapSlots B w).orderEmbOfFin rfl i))

theorem lower_weak_cap_bound (B : WeakCap r) (p : ℕ) (i : Fin (lowerCapSlots B p).card) :
    (lowerWeakCap B p).X i < (p : ℤ) :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (lowerCapSlots B p) rfl i)).2

theorem upper_weak_cap_bound (B : WeakCap r) (p w : ℕ)
    (hS : ∀ i, B.X i < ((p + w : ℕ) : ℤ))
    (hcut : ∀ i, (w : ℤ) < B.X i ↔ (w : ℤ) < B.Y i)
    (i : Fin (upperCapSlots B w).card) : (upperWeakCap B p w hS).X i < (p : ℤ) := by
  let j := (upperCapSlots B w).orderEmbOfFin rfl i.rev
  have hj : j ∈ upperCapSlots B w := Finset.orderEmbOfFin_mem _ rfl _
  have hh : (w : ℤ) < B.Y j := (hcut j).mp (Finset.mem_filter.mp hj).2
  change ((p + w : ℕ) : ℤ) - B.Y j < (p : ℤ)
  omega

/-- The two overlapping true caps count the middle exactly twice and every other
actual slot once. Determinant factorization uses the zero upper block, not a
block-diagonal replacement. The middle may be empty. -/
theorem actual_middle_factorization (B : WeakCap r) {p w : ℕ} (hwp : w < p)
    (hS : ∀ i, B.X i < ((p + w : ℕ) : ℤ))
    (hcut : ∀ i, B.X i < (p : ℤ) ↔ B.Y i < (p : ℤ)) :
    (lowerWeakCap B p).detA * (upperWeakCap B p w hS).detA =
      B.detA * (middleWeakCap B p w).detA ∧
    (lowerCapSlots B p).card + (upperCapSlots B w).card = r + (middleSlots B p w).card := by
  let t : Finset (Fin r) := Finset.univ.filter (fun i => ¬ B.X i < (p : ℤ))
  have ht : (upperCapSlots B w).filter (fun i => ¬ B.X i < (p : ℤ)) = t := by
    ext i
    simp only [upperCapSlots, t, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hF := retained_det_at_cut B Finset.univ p hcut
  have hU := retained_det_at_cut B (upperCapSlots B w) p hcut
  change (retainedSquare B Finset.univ).det =
    (retainedSquare B (lowerCapSlots B p)).det * (retainedSquare B t).det at hF
  change (retainedSquare B (upperCapSlots B w)).det =
    (retainedSquare B (middleSlots B p w)).det *
      (retainedSquare B ((upperCapSlots B w).filter (fun i => ¬ B.X i < (p : ℤ)))).det at hU
  rw [retained_univ_det] at hF
  rw [ht] at hU
  constructor
  · have hreflect : (upperWeakCap B p w hS).detA =
        (weakCapRestrict B (upperCapSlots B w)).detA :=
      weak_cap_reflect_det _ _ _
    rw [hreflect]
    unfold lowerWeakCap middleWeakCap
    rw [restricted_cap_det, restricted_cap_det, restricted_cap_det, hF, hU]
    ac_rfl
  · have hFcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin r))) (fun i => B.X i < (p : ℤ))
    have hUcard := Finset.card_filter_add_card_filter_not
      (s := upperCapSlots B w) (fun i => B.X i < (p : ℤ))
    change (lowerCapSlots B p).card + t.card = Finset.univ.card at hFcard
    change (middleSlots B p w).card +
      ((upperCapSlots B w).filter (fun i => ¬ B.X i < (p : ℤ))).card =
        (upperCapSlots B w).card at hUcard
    rw [ht] at hUcard
    simp only [Finset.card_univ, Fintype.card_fin] at hFcard
    omega

/-- The paired retained input, built from both complete actual cap lists. Its
ambient raw uses the fixed unit and the original positive indices. -/
noncomputable def trueCapProductCoefficients {n w : ℕ} (B : WeakCap r)
    (hS : ∀ i, B.X i < ((n + 1 + w : ℕ) : ℤ))
    (hW : ∀ i, (w : ℤ) < B.X i ↔ (w : ℤ) < B.Y i) : Fin (n + 1) → CohField :=
  truncatedMul
    (coframeCoefficients (physicalCoframeCapOfWeakCap (lowerWeakCap B (n + 1))
      (lower_weak_cap_bound B (n + 1))).gauge)
    (coframeCoefficients (physicalCoframeCapOfWeakCap (upperWeakCap B (n + 1) w hS)
      (upper_weak_cap_bound B (n + 1) w hS hW)).gauge)

end TrueBands

/-- The exact `a25mixed:individual-middle` cancellation. The paired data are on
the original complete selected caps; the coequal proper size and determinant
are read before extracting either middle. -/
theorem individual_middle_of_true_cap_product {r s n w : ℕ} (Y : WeakCap r) (E : WeakCap s)
    (hwp : w < n + 1) (hrs : r = s) (hd : Y.detA = E.detA)
    (hYS : ∀ i, Y.X i < ((n + 1 + w : ℕ) : ℤ))
    (hES : ∀ i, E.X i < ((n + 1 + w : ℕ) : ℤ))
    (hYw : ∀ i, (w : ℤ) < Y.X i ↔ (w : ℤ) < Y.Y i)
    (hEw : ∀ i, (w : ℤ) < E.X i ↔ (w : ℤ) < E.Y i)
    (hYp : ∀ i, Y.X i < (n + 1 : ℕ) ↔ Y.Y i < (n + 1 : ℕ))
    (hEp : ∀ i, E.X i < (n + 1 : ℕ) ↔ E.Y i < (n + 1 : ℕ))
    (hproduct : trueCapProductCoefficients Y hYS hYw = trueCapProductCoefficients E hES hEw) :
    (middleWeakCap Y (n + 1) w).detA = (middleWeakCap E (n + 1) w).detA ∧
      (middleSlots Y (n + 1) w).card = (middleSlots E (n + 1) w).card := by
  obtain ⟨hdet, hrank⟩ := paired_weak_cap_determinant_rank
    (lowerWeakCap Y (n + 1)) (upperWeakCap Y (n + 1) w hYS)
    (lowerWeakCap E (n + 1)) (upperWeakCap E (n + 1) w hES)
    (lower_weak_cap_bound Y (n + 1)) (upper_weak_cap_bound Y (n + 1) w hYS hYw)
    (lower_weak_cap_bound E (n + 1)) (upper_weak_cap_bound E (n + 1) w hES hEw) hproduct
  obtain ⟨hYdet, hYrank⟩ := actual_middle_factorization Y hwp hYS hYp
  obtain ⟨hEdet, hErank⟩ := actual_middle_factorization E hwp hES hEp
  rw [hYdet, hEdet, hd] at hdet
  rw [hYrank, hErank] at hrank
  exact ⟨mul_left_cancel₀ E.detA_ne_zero hdet, by omega⟩

section OriginalProfiles

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast)

/-- All proper flags of an actual connected profile, including its weak diagonal. -/
def profileProperCap {r : ℕ} (P : Profile r) : WeakCap r where
  X := P.xi ∘ Fin.succ
  Y := P.zeta ∘ Fin.castSucc
  X_anti := SkewRibbonPeriod.properI_anti P
  Y_anti := SkewRibbonPeriod.properC_anti P
  Y_pos := SkewRibbonPeriod.proper_zeta_pos P
  Y_le := P.zeta_le_xi_succ

private theorem proper_cap_top {D : Diagram} (hD : IsConnectedSkew D) (i : Fin (cellProfile D).1) :
    (profileProperCap (cellProfile D).2).X i < (span D : ℤ) := by
  rw [SkewRibbonPeriod.span_eq_xi_zero hD]
  exact (cellProfile D).2.xi_strictAnti (Fin.succ_pos i)

private theorem proper_cap_cut {D : Diagram} (hD : IsConnectedSkew D)
    {q : ℕ} (hq : 0 < q) (hqs : q ≤ span D) (hH : hwd D ((q : ℤ) - 1) = 1) :
    ∀ i, (profileProperCap (cellProfile D).2).X i < (q : ℤ) ↔
      (profileProperCap (cellProfile D).2).Y i < (q : ℤ) := by
  let P := (cellProfile D).2
  let B := profileBetaDiagram P
  intro i
  have h := nativeCut_of_hwd_pred hD hq hqs hH i
  have hr := rowPos_cast B i
  have hc := colPos_cast B i
  change (rowPos B i : ℤ) = P.xi i.succ - P.zeta (Fin.last _) at hr
  change (colPos B i : ℤ) = P.zeta i.castSucc - P.zeta (Fin.last _) at hc
  rw [P.zeta_last, sub_zero] at hr hc
  change rowPos B i < q ↔ colPos B i < q at h
  change P.xi i.succ < (q : ℤ) ↔ P.zeta i.castSucc < (q : ℤ)
  omega

private theorem coequal_proper_cap_data {D E : Diagram}
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (h : cellSchur D = cellSchur E) :
    (cellProfile D).1 = (cellProfile E).1 ∧
      (profileProperCap (cellProfile D).2).detA = (profileProperCap (cellProfile E).2).detA := by
  have hr := cellProfile_fst_eq_of_cellSchur_eq hD hE h
  have hsp := span_eq_of_cellSchur_eq hD hE h
  let m : ℕ+ := ⟨span D, by have := span_pos hD; omega⟩
  have htopD : ((m : ℕ) : ℤ) =
      (cellProfile D).2.xi 0 - (cellProfile D).2.zeta (Fin.last _) := by
    rw [(cellProfile D).2.zeta_last, sub_zero, ← SkewRibbonPeriod.span_eq_xi_zero hD]
    rfl
  have htopE : ((m : ℕ) : ℤ) =
      (cellProfile E).2.xi 0 - (cellProfile E).2.zeta (Fin.last _) := by
    rw [(cellProfile E).2.zeta_last, sub_zero, ← SkewRibbonPeriod.span_eq_xi_zero hE, ← hsp]
    rfl
  have hsign : (-1 : Lambda) ^ (cellProfile D).1 = (-1 : Lambda) ^ (cellProfile E).1 :=
    congrArg (fun j : ℕ => (-1 : Lambda) ^ j) hr
  have he := congrArg (MvPolynomial.pderiv m) h
  rw [cellSchur_of_isConnectedSkew hD, cellSchur_of_isConnectedSkew hE,
    SkewRibbonPeriod.pderiv_schur_top _ m htopD, SkewRibbonPeriod.pderiv_schur_top _ m htopE,
    hsign] at he
  refine ⟨hr, ?_⟩
  have eq_det {r : ℕ} (P : Profile r) : (profileProperCap P).detA =
      betaDet (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) := by
    simp only [WeakCap.detA, profileProperCap, betaBoard, betaDet,
      SkewRibbonRecognition.Endpoints.complete_eq_hh]
  rw [eq_det, eq_det]
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he

private theorem proper_cut_after {D : Diagram} (hD : IsConnectedSkew D)
    {n w : ℕ} (hspan : span D = n + 1 + w)
    (hR : hwd (rotate D) ((n + 1 : ℕ) - (1 : ℤ)) = 1) :
    ∀ i, (w : ℤ) < (profileProperCap (cellProfile D).2).X i ↔
      (w : ℤ) < (profileProperCap (cellProfile D).2).Y i := by
  have hs : hwd D w = 1 := by
    have e := hR
    rw [hwd_eq_height (isConnectedSkew_rotate hD) (by omega) (by rw [span_rotate, hspan]; omega),
      SkewRibbonPeriod.height_rotate_at hD,
      show (span D : ℤ) - 1 - ((n + 1 : ℕ) - (1 : ℤ)) = (w : ℤ) by omega,
      ← hwd_eq_height hD (by omega) (by omega)] at e
    exact e
  have h := proper_cap_cut hD (q := w + 1) (by omega) (by omega)
    (by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hs)
  intro i
  have q := h i
  omega

/-- The measured receipt on the actual coequal connected child and native inner.
The supplied cut heights are those of the unchanged diagrams, not of auxiliary
replacements. The product is expressed on the complete selected squares. -/
theorem individual_middle_of_coequal_child {Y E : Diagram} (hY : IsConnectedSkew Y)
    (hE : IsConnectedSkew E) (hwhole : cellSchur Y = cellSchur E) {n w : ℕ} (hw : w < n + 1)
    (hYS : span Y = n + 1 + w) (hES : span E = n + 1 + w)
    (hYL : hwd Y ((n + 1 : ℕ) - (1 : ℤ)) = 1) (hEL : hwd E ((n + 1 : ℕ) - (1 : ℤ)) = 1)
    (hYR : hwd (rotate Y) ((n + 1 : ℕ) - (1 : ℤ)) = 1)
    (hER : hwd (rotate E) ((n + 1 : ℕ) - (1 : ℤ)) = 1)
    (hprod : trueCapProductCoefficients (profileProperCap (cellProfile Y).2)
        (fun i => by simpa only [hYS] using proper_cap_top hY i) (proper_cut_after hY hYS hYR) =
      trueCapProductCoefficients (profileProperCap (cellProfile E).2)
        (fun i => by simpa only [hES] using proper_cap_top hE i) (proper_cut_after hE hES hER)) :
    (middleWeakCap (profileProperCap (cellProfile Y).2) (n + 1) w).detA =
      (middleWeakCap (profileProperCap (cellProfile E).2) (n + 1) w).detA ∧
    (middleSlots (profileProperCap (cellProfile Y).2) (n + 1) w).card =
      (middleSlots (profileProperCap (cellProfile E).2) (n + 1) w).card := by
  obtain ⟨hr, hd⟩ := coequal_proper_cap_data hY hE hwhole
  exact individual_middle_of_true_cap_product _ _ hw hr hd _ _ _ _
    (proper_cap_cut hY (by omega) (by omega) hYL)
    (proper_cap_cut hE (by omega) (by omega) hEL) hprod

end OriginalProfiles

section CoframeReadout

open SkewGluing SkewRibbonPeriod.Response
open SkewRibbonPeriod (TruncEq cutIdx cutIdx_le cutIdx_iff tailIdx tailIdx_strictMono
  winR winR_facts srcL_eq_srcR_rev)

private theorem weak_physical_cap_inverse {n r : ℕ} (B : WeakCap r)
    (hb : ∀ i, B.X i < ((n + 1 : ℕ) : ℤ)) :
    (physicalCoframeCapOfWeakCap B hb).negativeInverse =
      embeddedNegativeInverse (weakCapRowEmbedding B hb) (weakCapColEmbedding B hb)
        (weakCapRawSubmatrix B hb)⁻¹ := by
  have hr : 0 ∉ Set.range (weakCapRowEmbedding B hb) := by
    rintro ⟨i, hi⟩
    have h := weak_cap_row_embedding_int B hb i
    rw [hi] at h
    have hp := (B.Y_pos i).trans_le (B.Y_le i)
    simp at h
    omega
  have hc : 0 ∉ Set.range (weakCapColEmbedding B hb) := by
    rintro ⟨i, hi⟩
    have h := weak_cap_col_embedding_int B hb i
    rw [hi] at h
    have hp := B.Y_pos i
    simp at h
    omega
  exact (physical_coframe_cap_of_embeddings_preserves _ _ _ hr hc
    (weak_cap_raw_mul_inverse B hb) (weak_cap_inverse_mul_raw B hb)).2.2

set_option maxHeartbeats 1000000 in
-- The two complete inverse realizations are compared through their dependent flag indices.
private theorem weak_cap_physical_coefficient {n r : ℕ} (B : WeakCap r)
    (hb : ∀ i, B.X i < ((n + 1 : ℕ) : ℤ)) (k : Fin (n + 1)) :
    coframeCoefficients (physicalCoframeCapOfWeakCap B hb).gauge k =
      ((srcR B.X B.Y).map positiveRawEmbedding).coeff k.val := by
  let p := n + 1
  let K : BoundedWeakCap p r :=
    ⟨B.X, B.Y, B.X_anti, B.Y_anti, hb, B.Y_pos, B.Y_le⟩
  let P := K.profile (Nat.succ_pos n)
  have hx : P.xi = Fin.cases (p : ℤ) B.X := by
    change (Profile.equivBetaPair (K.profile (Nat.succ_pos n))).xi = _
    rw [BoundedWeakCap.profile, Equiv.apply_symm_apply]
  have hy : P.zeta = Fin.lastCases 0 B.Y := by
    change (Profile.equivBetaPair (K.profile (Nat.succ_pos n))).zeta = _
    rw [BoundedWeakCap.profile, Equiv.apply_symm_apply]
  have ht : P.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [hx]
    change Fin.cases (p : ℤ) B.X 0 = (p : ℤ)
    rw [Fin.cases_zero]
  have hRow (i : Fin r) : wholeProperRowFlags P i = B.X i := by
    simp only [wholeProperRowFlags, Function.comp_apply, hx, Fin.cases_succ]
  have hCol (i : Fin r) : wholeProperColFlags P i = B.Y i := by
    simp only [wholeProperColFlags, Function.comp_apply, hy, Fin.lastCases_castSucc]
  have hr : wholeProperRows P ht = weakCapRowEmbedding B hb := by
    ext i
    have hl := (whole_proper_row_int P ht i).trans (hRow i)
    have hh := weak_cap_row_embedding_int B hb i
    omega
  have hc : wholeProperCols P ht = weakCapColEmbedding B hb := by
    ext i
    have hl := (whole_proper_col_int P ht i).trans (hCol i)
    have hh := weak_cap_col_embedding_int B hb i
    omega
  let A := weakCapRawSubmatrix B hb
  have hAB : A * wholeProperInverse P = 1 := by
    have h := (whole_proper_inverse_laws P ht).1
    rw [hr, hc] at h
    exact h
  have hBA : A⁻¹ * A = 1 := weak_cap_inverse_mul_raw B hb
  have hi : wholeProperInverse P = A⁻¹ := by
    calc
      wholeProperInverse P = (A⁻¹ * A) * wholeProperInverse P := by rw [hBA, Matrix.one_mul]
      _ = A⁻¹ := by rw [Matrix.mul_assoc, hAB, Matrix.mul_one]
  have hP := weak_physical_cap_inverse B hb
  have hcf := whole_creation_coefficients_eq P ht k
  rw [profileForwardCoframe, show wholeProperRowFlags P = B.X from funext hRow,
    show wholeProperColFlags P = B.Y from funext hCol] at hcf
  change (Shields.toeplitzLower (physicalCoframeCapOfWeakCap B hb).coefficients (n + 1)
    *ᵥ Pi.single 0 1) k = _
  rw [toeplitz_lower_mulVec_first, ← hcf]
  unfold PhysicalCoframeCap.coefficients wholeCreationCoefficients
  rw [hP, hr, hc, hi]

private theorem restrict_srcR_sorted {r a : ℕ} (B : WeakCap r) (s : Finset (Fin r))
    (f : Fin a → Fin r) (hf : StrictMono f) (hm : ∀ i, f i ∈ s)
    (hs : ∀ j ∈ s, ∃ i, f i = j) :
    srcR (B.X ∘ f) (B.Y ∘ f) = srcR (weakCapRestrict B s).X (weakCapRestrict B s).Y := by
  let e : Fin a ≃ ↥s := Equiv.ofBijective (fun i => ⟨f i, hm i⟩) (by
    constructor
    · intro i j h; exact hf.injective (congrArg Subtype.val h)
    · intro j
      obtain ⟨i, hi⟩ := hs j.val j.property
      exact ⟨i, Subtype.ext hi⟩)
  have hsize : a = s.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e
  subst a
  rw [Finset.orderEmbOfFin_unique rfl hm hf]
  rfl

private theorem lower_srcR_prefix {r : ℕ} (B : WeakCap r) (p : ℕ) (hp : 0 < p)
    (hcut : ∀ i, B.X i < (p : ℤ) ↔ B.Y i < (p : ℤ)) :
    TruncEq p (srcR B.X B.Y) (srcR (lowerWeakCap B p).X (lowerWeakCap B p).Y) := by
  let f := tailIdx r (cutIdx B.Y p) (cutIdx_le B.Y p)
  have ht := (winR_facts B.X_anti B.Y_anti B.Y_le B.Y_pos hp hcut).1
  have hI := cutIdx_iff B.Y_anti p
  have hR : winR B.X B.Y p = srcR (lowerWeakCap B p).X (lowerWeakCap B p).Y := by
    change srcR (B.X ∘ f) (B.Y ∘ f) = _
    apply restrict_srcR_sorted B (lowerCapSlots B p) f (tailIdx_strictMono _)
    · intro i
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcut _).mpr ((hI _).mpr ?_)⟩
      change cutIdx B.Y p ≤ i.val + cutIdx B.Y p
      omega
    · intro j hj
      have he := (hI j).mp ((hcut j).mp (Finset.mem_filter.mp hj).2)
      have hJ := j.isLt
      refine ⟨⟨j.val - cutIdx B.Y p, by omega⟩, Fin.ext ?_⟩
      change j.val - cutIdx B.Y p + cutIdx B.Y p = j.val
      omega
  rwa [hR] at ht

private theorem upper_srcR_prefix {r : ℕ} (B : WeakCap r) (p w : ℕ) (hp : 0 < p)
    (hS : ∀ i, B.X i < ((p + w : ℕ) : ℤ))
    (hW : ∀ i, (w : ℤ) < B.X i ↔ (w : ℤ) < B.Y i) :
    TruncEq p (srcL B.X B.Y ((p + w : ℕ) : ℤ))
      (srcR (upperWeakCap B p w hS).X (upperWeakCap B p w hS).Y) := by
  let R := weakCapReflect B ((p + w : ℕ) : ℤ) hS
  let s := upperCapSlots B w
  let f : Fin s.card → Fin r := fun i => (s.orderEmbOfFin rfl i.rev).rev
  have hcut (i : Fin r) : R.X i < (p : ℤ) ↔ R.Y i < (p : ℤ) := by
    have h := hW i.rev
    change ((p + w : ℕ) : ℤ) - B.Y i.rev < (p : ℤ) ↔
      ((p + w : ℕ) : ℤ) - B.X i.rev < (p : ℤ)
    omega
  have hslots (i : Fin r) : i ∈ lowerCapSlots R p ↔ i.rev ∈ s := by
    simp only [lowerCapSlots, upperCapSlots, s, Finset.mem_filter, Finset.mem_univ, true_and]
    have h := hW i.rev
    change ((p + w : ℕ) : ℤ) - B.Y i.rev < (p : ℤ) ↔ (w : ℤ) < B.X i.rev
    omega
  have he := restrict_srcR_sorted R (lowerCapSlots R p) f
    (fun i j hij => Fin.rev_lt_rev.mpr ((s.orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.mpr hij)))
    (fun j => (hslots _).mpr (by
      simp only [f, Fin.rev_rev]; exact Finset.orderEmbOfFin_mem s rfl j.rev))
    (fun j hj => by
      have hm : j.rev ∈ Set.range (s.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact (hslots j).mp hj
      obtain ⟨i, hi⟩ := hm
      exact ⟨i.rev, by simp [f, hi]⟩)
  have hr : R.X ∘ f = (upperWeakCap B p w hS).X := by
    funext i; simp [R, f, upperWeakCap, weakCapReflect, weakCapRestrict, s]
  have hc : R.Y ∘ f = (upperWeakCap B p w hS).Y := by
    funext i; simp [R, f, upperWeakCap, weakCapReflect, weakCapRestrict, s]
  rw [hr, hc] at he
  rw [srcL_eq_srcR_rev]
  change TruncEq p (srcR R.X R.Y) _
  rw [he]
  exact lower_srcR_prefix R p hp hcut

private theorem true_cap_product_source_coeff {r n w : ℕ} (B : WeakCap r)
    (hS : ∀ i, B.X i < ((n + 1 + w : ℕ) : ℤ))
    (hW : ∀ i, (w : ℤ) < B.X i ↔ (w : ℤ) < B.Y i)
    (hP : ∀ i, B.X i < ((n + 1 : ℕ) : ℤ) ↔ B.Y i < ((n + 1 : ℕ) : ℤ))
    (k : Fin (n + 1)) :
    trueCapProductCoefficients B hS hW k =
      positiveRawEmbedding ((srcR B.X B.Y * srcL B.X B.Y ((n + 1 + w : ℕ) : ℤ)).coeff k.val) := by
  let p := n + 1
  let L := lowerWeakCap B p
  let R := upperWeakCap B p w hS
  have hL := lower_srcR_prefix B p (Nat.succ_pos n) hP
  have hR := upper_srcR_prefix B p w (Nat.succ_pos n) hS hW
  unfold trueCapProductCoefficients
  rw [funext (weak_cap_physical_coefficient L (lower_weak_cap_bound B p)),
    funext (weak_cap_physical_coefficient R (upper_weak_cap_bound B p w hS hW)),
    truncated_mul_polynomial_coeff, ← Polynomial.map_mul, Polynomial.coeff_map]
  exact congrArg positiveRawEmbedding ((TruncEq.mul hL hR k.val k.isLt).symm)

set_option maxHeartbeats 1000000 in
-- The source coframes and both retained matrices have dependent profile indices.
/-- The original whole of the synchronized child gives the two-cap product in
the actual square interface at precisely the retained precision. No identity
of an individual directed native cap is needed. -/
theorem individual_middle_of_original_coequal {Y E : Diagram} (hY : IsConnectedSkew Y)
    (hE : IsConnectedSkew E) (hwhole : cellSchur Y = cellSchur E) {n w : ℕ} (hw : w < n + 1)
    (hYS : span Y = n + 1 + w) (hES : span E = n + 1 + w)
    (hYL : hwd Y ((n + 1 : ℕ) - (1 : ℤ)) = 1) (hEL : hwd E ((n + 1 : ℕ) - (1 : ℤ)) = 1)
    (hYR : hwd (rotate Y) ((n + 1 : ℕ) - (1 : ℤ)) = 1)
    (hER : hwd (rotate E) ((n + 1 : ℕ) - (1 : ℤ)) = 1) :
    (middleWeakCap (profileProperCap (cellProfile Y).2) (n + 1) w).detA =
      (middleWeakCap (profileProperCap (cellProfile E).2) (n + 1) w).detA ∧
    (middleSlots (profileProperCap (cellProfile Y).2) (n + 1) w).card =
      (middleSlots (profileProperCap (cellProfile E).2) (n + 1) w).card := by
  let P := (cellProfile Y).2
  let Q := (cellProfile E).2
  have hpY := proper_cap_cut hY (q := n + 1) (by omega) (by omega) hYL
  have hpE := proper_cap_cut hE (q := n + 1) (by omega) (by omega) hEL
  refine individual_middle_of_coequal_child hY hE hwhole hw hYS hES hYL hEL hYR hER ?_
  funext k
  rw [true_cap_product_source_coeff _ _ _ hpY, true_cap_product_source_coeff _ _ _ hpE]
  apply congrArg positiveRawEmbedding
  let N : ℕ+ := ⟨n + 1 + w, by omega⟩
  have hN₁ : ((N : ℕ) : ℤ) = P.xi 0 := by
    exact (congrArg (fun t : ℕ => (t : ℤ)) hYS).symm.trans (SkewRibbonPeriod.span_eq_xi_zero hY)
  have hN₂ : ((N : ℕ) : ℤ) = Q.xi 0 := by
    exact (congrArg (fun t : ℕ => (t : ℤ)) hES).symm.trans (SkewRibbonPeriod.span_eq_xi_zero hE)
  have hs : P.schur = Q.schur := by
    rw [cellSchur_of_isConnectedSkew hY, cellSchur_of_isConnectedSkew hE] at hwhole
    exact hwhole
  have hNp : n + 1 ≤ (N : ℕ) := by
    change n + 1 ≤ n + 1 + w
    omega
  have e := profile_paired_product_coeff_eq P Q N hN₁ hN₂ hs ⟨k.val, k.isLt.trans_le hNp⟩
  rw [profile_reflected_coframe_eq, profile_reflected_coframe_eq, ← hN₁, ← hN₂] at e
  exact e

end CoframeReadout

section LiteralMiddle

variable {r s : ℕ}

/-- Both flag sets of the middle on their original absolute coordinates. -/
noncomputable def middleFlags (B : WeakCap r) (p w : ℕ) : Finset ℤ × Finset ℤ :=
  ((middleSlots B p w).image B.X, (middleSlots B p w).image B.Y)

private theorem middle_flags_of_full_rank (B : WeakCap r) {p w : ℕ}
    (hW : ∀ i, (w : ℤ) < B.X i ↔ (w : ℤ) < B.Y i)
    (hP : ∀ i, B.X i < (p : ℤ) ↔ B.Y i < (p : ℤ))
    (h : (middleSlots B p w).card = (Finset.Ioo (w : ℤ) p).card) :
    middleFlags B p w = (Finset.Ioo (w : ℤ) p, Finset.Ioo (w : ℤ) p) := by
  classical
  have get (i : Fin r) (hi : i ∈ middleSlots B p w) :
      (w : ℤ) < B.X i ∧ B.X i < (p : ℤ) := by
    simpa only [middleSlots, Finset.mem_filter, Finset.mem_univ, true_and] using hi
  apply Prod.ext
  · apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_Ioo.mpr (get i hi)
    · simpa only [middleFlags, Finset.card_image_of_injective _ B.X_anti.injective] using h.ge
  · apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_Ioo.mpr ⟨(hW i).mp (get i hi).1, (hP i).mp (get i hi).2⟩
    · simpa only [middleFlags, Finset.card_image_of_injective _ B.Y_anti.injective] using h.ge

/-- The empty and completely occupied cases of `a25mixed:middle-return`, with
literal row and column equalities, not merely a common rank. -/
theorem middle_flags_equal_of_extreme_rank (Y : WeakCap r) (E : WeakCap s) {p w : ℕ}
    (hYw : ∀ i, (w : ℤ) < Y.X i ↔ (w : ℤ) < Y.Y i)
    (hEw : ∀ i, (w : ℤ) < E.X i ↔ (w : ℤ) < E.Y i)
    (hYp : ∀ i, Y.X i < (p : ℤ) ↔ Y.Y i < (p : ℤ))
    (hEp : ∀ i, E.X i < (p : ℤ) ↔ E.Y i < (p : ℤ))
    (hs : (middleSlots Y p w).card = (middleSlots E p w).card)
    (he : (middleSlots E p w).card = 0 ∨
      (middleSlots E p w).card = (Finset.Ioo (w : ℤ) p).card) :
    middleFlags Y p w = middleFlags E p w := by
  rcases he with h0 | hfull
  · have hE0 := Finset.card_eq_zero.mp h0
    have hY0 := Finset.card_eq_zero.mp (hs.trans h0)
    simp only [middleFlags, hE0, hY0, Finset.image_empty]
  · rw [middle_flags_of_full_rank Y hYw hYp (hs.trans hfull),
      middle_flags_of_full_rank E hEw hEp hfull]

open SkewGluing in
/-- The two directed readings of the three-cell hook have the same whole and
paired coframe product but do not return the literal middle. With `p=3` and
`w=0`, one genuine unit is at coordinate `1` in the hook and at `2` after the
whole half-turn. Both readings have the two true square cuts. -/
theorem rotated_hook_middle_obstruction :
    let E := hookProfile
    let Y := E.rotate
    let A := profileProperCap E
    let B := profileProperCap Y
    Y.schur = E.schur ∧
    (∀ k < 3,
      (profileForwardCoframe Y * profileReflectedCoframe Y).coeff k =
      (profileForwardCoframe E * profileReflectedCoframe E).coeff k) ∧
    (∀ i, A.X i = A.Y i ∧ B.X i = B.Y i) ∧
    middleFlags A 3 0 = ({1}, {1}) ∧ middleFlags B 3 0 = ({2}, {2}) := by
  intro E Y A B
  have hr : cellProfile (rotate E.cells) = ⟨1, Y⟩ := by
    rw [cellProfile_rotate E.isConnectedSkew_cells, cellProfile_cells]
  have he : Y.schur = E.schur := by
    have h := cellSchur_rotate E.cells
    rwa [cellSchur_of_isConnectedSkew (isConnectedSkew_rotate E.isConnectedSkew_cells),
      hr, cellSchur_cells] at h
  have hE : E.xi 0 = 3 := by decide
  have hY : Y.xi 0 = 3 := (profile_rotate_top E).trans hE
  have hAX (i : Fin 1) : A.X i = 1 := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    decide
  have hAY (i : Fin 1) : A.Y i = 1 := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    decide
  have hBX (i : Fin 1) : B.X i = 2 := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    decide
  have hBY (i : Fin 1) : B.Y i = 2 := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    decide
  have hA : middleSlots A 3 0 = Finset.univ := by
    ext i; simp [middleSlots, hAX i]
  have hB : middleSlots B 3 0 = Finset.univ := by
    ext i; simp [middleSlots, hBX i]
  refine ⟨he, ?_, fun i => ⟨(hAX i).trans (hAY i).symm, (hBX i).trans (hBY i).symm⟩, ?_, ?_⟩
  · intro k hk
    exact profile_paired_product_coeff_eq Y E (3 : ℕ+) hY.symm hE.symm he ⟨k, hk⟩
  · apply Prod.ext
    · ext j; simp [middleFlags, hA, hAX]
    · ext j; simp [middleFlags, hA, hAY]
  · apply Prod.ext
    · ext j; simp [middleFlags, hB, hBX]
    · ext j; simp [middleFlags, hB, hBY]

end LiteralMiddle

section StrictUnits

open SkewGluing

/-- Only coincident flags on the same ordered proper slot count as strict units.
An off-diagonal occurrence of the fixed letter `h₀` is not counted. -/
def strictUnitSlots {r : ℕ} (B : WeakCap r) : Finset (Fin r) :=
  Finset.univ.filter (fun i => B.X i = B.Y i)

/-- A weak diagonal equality is an isolated strict unit: both adjacent cuts
are actual, by strict ordering of the complete lists. -/
theorem strict_unit_slot_isolated {r : ℕ} (B : WeakCap r) {i : Fin r}
    (hi : i ∈ strictUnitSlots B) :
    B.X i = B.Y i ∧ (∀ j < i, B.X i < B.Y j) ∧ (∀ j > i, B.X j < B.Y i) := by
  have he : B.X i = B.Y i := (Finset.mem_filter.mp hi).2
  refine ⟨he, fun j hj => ?_, fun j hj => ?_⟩
  · rw [he]
    exact B.Y_anti hj
  · rw [← he]
    exact B.X_anti hj

private theorem unit_count_add_lightest_degree {r : ℕ} (B : WeakCap r) :
    (strictUnitSlots B).card + factorCount (betaMon B.X B.Y) = r := by
  classical
  rw [strictUnitSlots, Finset.card_filter, betaMon, map_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin r, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : B.X i = B.Y i
      · simp [hi, hExp]
      · have hp : 0 < (B.X i - B.Y i).toNat := by have := B.Y_le i; omega
        rw [ite_eq_right hi, factorCount_hExp_of_pos hp, zero_add]
    _ = r := by simp

/-- Equal complete determinants and total ranks imply equal strict unit counts.
The diagonal extremal monomial counts positive slots, without assigning any
connected prime or imposing its position. -/
theorem strict_unit_count_of_determinant_rank {r s : ℕ} (A : WeakCap r) (B : WeakCap s)
    (hdet : A.detA = B.detA) (hr : r = s) :
    (strictUnitSlots A).card = (strictUnitSlots B).card := by
  have hmap {k : ℕ} (C : WeakCap k) : C.detA = betaDet C.X C.Y := weak_det_eq_betaDet C
  have hm : betaMon A.X A.Y = betaMon B.X B.Y :=
    betaMon_eq_of_betaDet_eq A.X_anti A.Y_anti A.Y_le B.X_anti B.Y_anti B.Y_le
      ((hmap A).symm.trans (hdet.trans (hmap B)))
  have hA := unit_count_add_lightest_degree A
  have hB := unit_count_add_lightest_degree B
  rw [hm] at hA
  omega

end StrictUnits

section OriginalCellEntrance

open SkewGluing

private theorem cell_label_height_eq_hwd {D : Diagram} (hD : IsConnectedSkew D)
    {k : ℤ} (hk₀ : 0 ≤ k) (hk : k < (span D : ℤ)) :
    SkewRibbonPeriod.height (Finset.univ.image (cellProfile D).2.xi)
      (Finset.univ.image (cellProfile D).2.zeta) k = hwd D k := by
  have h := SkewRibbonPeriod.height_eq_labels hD (k := k.toNat) (by omega)
  rw [Int.toNat_of_nonneg hk₀, ← hwd_eq_height hD hk₀ hk] at h
  exact h.symm

/-- Both true child cuts are supplied by the original legal mark and the
connected whole. This is the cell occurrence cut, which allows overlapping
initial and reflected windows; it makes no assertion about a literal mark on `Y`. -/
theorem coequal_cell_private_cut_heights {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {Y : Diagram} (hY : IsConnectedSkew Y)
    (hs : cellSchur Y = cellSchur η.E) :
    (span Y : ℤ) = η.period + η.width ∧ hwd Y (η.period - 1) = 1 ∧
      hwd (rotate Y) (η.period - 1) = 1 := by
  let Z : Diagram := rowCells 0 1
  have hZ : IsConnectedSkew Z := isConnectedSkew_rowCells (by norm_num)
  have hZspan : span Z = 1 := SkewMarkedFactor.span_rowCells'
  have hZE : η.compose Z = η.E := by
    change η.compose (rowCells 0 1) = _
    rw [show rowCells 0 1 = ({(0, 0)} : Diagram) by decide]
    exact SkewAreaInduction.compose_zero_cell η
  have hP : (cellProfile Y).2.schur = cellSchur (η.compose Z) := by
    rw [(cellSchur_of_isConnectedSkew hY).symm, hs, hZE]
  have htop : (span Y : ℤ) = η.period + η.width := by
    rw [span_eq_of_cellSchur_eq hY hη.1.1 hs]
    exact hη.1.span_eq
  have hw : (0 : ℤ) ≤ η.width := Int.natCast_nonneg _
  have hc : SkewRibbonPeriod.CutsOf η Z := (cell_occurrence_data hη hq hZ hZspan).1
  obtain ⟨hl, hr⟩ := hc _ (cellProfile Y).2 hP
  have he : (cellProfile Y).2.xi 0 = (span Y : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hY).symm
  rw [he] at hr
  refine ⟨htop, ?_, ?_⟩
  · exact (cell_label_height_eq_hwd hY (by omega) (by omega)).symm.trans hl
  · rw [hwd_eq_height (isConnectedSkew_rotate hY) (by omega) (by rw [span_rotate]; omega),
      SkewRibbonPeriod.height_rotate_at hY,
      show (span Y : ℤ) - 1 - (η.period - 1) = (span Y : ℤ) - η.period by omega,
      ← hwd_eq_height hY (by omega) (by omega),
      ← cell_label_height_eq_hwd hY (by omega) (by omega)]
    exact hr

/-- All-margin receipt of the original coequal marked inner: both actual square
cuts, individual middle determinant and full size, and the strict scalar-unit
count. The complete connected-whole inventory is a separate factorization. -/
theorem individual_middle_from_legal_cell {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {Y : Diagram} (hY : IsConnectedSkew Y)
    (hs : cellSchur Y = cellSchur η.E) :
    let p := η.period.toNat
    let w := η.width
    let A := profileProperCap (cellProfile Y).2
    let B := profileProperCap (cellProfile η.E).2
    (∀ i, A.X i < (p : ℤ) ↔ A.Y i < (p : ℤ)) ∧
    (∀ i, B.X i < (p : ℤ) ↔ B.Y i < (p : ℤ)) ∧
    (∀ i, (w : ℤ) < A.X i ↔ (w : ℤ) < A.Y i) ∧
    (∀ i, (w : ℤ) < B.X i ↔ (w : ℤ) < B.Y i) ∧
    (middleWeakCap A p w).detA = (middleWeakCap B p w).detA ∧
    (middleSlots A p w).card = (middleSlots B p w).card ∧
    (strictUnitSlots (middleWeakCap A p w)).card =
      (strictUnitSlots (middleWeakCap B p w)).card := by
  dsimp only
  have hpc : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hwpz : (η.width : ℤ) < η.period := hη.2.2.1.2
  obtain ⟨hYtop, hY₁, hY₂⟩ := coequal_cell_private_cut_heights hη hq hY hs
  obtain ⟨hEtop, hE₁, hE₂⟩ := coequal_cell_private_cut_heights hη hq hη.1.1 rfl
  let n := η.period.toNat - 1
  have hpn : n + 1 = η.period.toNat := by
    change η.period.toNat - 1 + 1 = η.period.toNat
    omega
  rw [← hpn]
  have hpz : ((n + 1 : ℕ) : ℤ) = η.period :=
    (congrArg (fun k : ℕ => (k : ℤ)) hpn).trans hpc
  have hw : η.width < n + 1 := by omega
  have hYS : span Y = n + 1 + η.width := by omega
  have hES : span η.E = n + 1 + η.width := by omega
  rw [← hpz] at hY₁ hY₂ hE₁ hE₂
  have hYp := proper_cap_cut hY (q := n + 1) (by omega) (by omega) hY₁
  have hEp := proper_cap_cut hη.1.1 (q := n + 1) (by omega) (by omega) hE₁
  have hYw := proper_cut_after hY hYS hY₂
  have hEw := proper_cut_after hη.1.1 hES hE₂
  obtain ⟨hd, hr⟩ :=
    individual_middle_of_original_coequal hY hη.1.1 hs hw hYS hES hY₁ hE₁ hY₂ hE₂
  exact ⟨hYp, hEp, hYw, hEw, hd, hr, strict_unit_count_of_determinant_rank _ _ hd hr⟩

end OriginalCellEntrance

end SkewRestorationBash
