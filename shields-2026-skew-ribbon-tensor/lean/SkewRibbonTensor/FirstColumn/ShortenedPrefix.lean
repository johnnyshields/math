/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.FirstColumn.StepCoordinates
import SkewRibbonTensor.FirstColumn.Prefix

/-!
# Retained coefficients of the shortened prefix test

Periodic operators commute with shifts on the retained grid. Extracting the first
retained monomial leaves the delayed restricted quotient. After cancellation and
truncation, the free linear part of the step substitution detects leading coefficients.
-/

open scoped Matrix

namespace SkewRibbonTensor.FirstColumn

open SkewRibbonTensor SkewRibbonCoarsenings Finset MvPolynomial

private theorem stepEval_negGrid_of_homogeneous (m : ℕ) (P : Finset ℕ) {a : ℕ} (ha : a < m)
    {p : GridRing} (hp : IsWeightedHomog a p) :
    stepEval m P (negGrid p) = stepSubst m P p := by
  change ((stepEval m P).comp negGrid) p = _
  rw [negGrid, MvPolynomial.comp_eval₂Hom]
  have hC : (stepEval m P).comp C = C := by
    ext q
    simp [stepEval]
  rw [hC]
  simp only [MvPolynomial.coe_eval₂Hom, stepSubst, coordEval]
  apply MvPolynomial.eval₂_congr
  intro j μ hj hμ
  obtain ⟨hwt, hpos⟩ := hp μ (MvPolynomial.mem_support_iff.mpr hμ)
  have hjle : j ≤ a := by
    have hjpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    have hle : j * μ j ≤ ∑ k ∈ μ.support, k * μ k :=
      Finset.single_le_sum (f := fun k => k * μ k) (fun _ _ => Nat.zero_le _) hj
    exact (Nat.le_mul_of_pos_right j hjpos).trans (hwt ▸ hle)
  have hjm := hjle.trans_lt ha
  rw [map_neg, stepEval, MvPolynomial.eval₂Hom_X', dite_eq_left hjm, dite_eq_left hjm]
  simp [stepY, tOne, (hpos j hj).ne']

/-- `eq:step-ratio` in the sign convention of the prefix identity. -/
theorem stepEval_negGrid_sampleR (m : ℕ) (P Q : Finset ℕ) :
    (fun i => stepEval m P (negGrid (sampleR m P Q i))) = stepR m P Q := by
  funext i
  rw [stepEval_negGrid_of_homogeneous m P i.isLt (sampleR_homogeneous m P Q i.isLt),
    congrFun (stepSubst_sampleR m P Q) i]

theorem stepEval_gridSeries (m : ℕ) (P : Finset ℕ) :
    (fun i => stepEval m P (gridSeries m i)) = stepY m P := by
  funext i
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · have hmi : 0 < m := by omega
    have heq : i = ⟨0, hmi⟩ := Fin.ext hi
    subst i
    simp [gridSeries, stepY_zero m P hmi]
  · simp [gridSeries, hi.ne', stepEval, i.isLt]

theorem stepEval_negGrid_sampleU (m : ℕ) (P : Finset ℕ) :
    (fun i => stepEval m P (negGrid (sampleU m P i))) = stepU m P := by
  funext i
  rw [stepEval_negGrid_of_homogeneous m P i.isLt (sampleU_homogeneous m P i.isLt),
    congrFun (stepSubst_sampleU m P) i]

theorem stepEval_negGrid_sampleV (m : ℕ) (P : Finset ℕ) :
    (fun i => stepEval m P (negGrid (sampleV m P i))) = stepV m P := by
  funext i
  have hw : IsWeightedHomog i.val (sampleV m P i) := by
    rw [sampleV_eq_vSeries]
    exact vSeries_X_homogeneous P i.val
  rw [stepEval_negGrid_of_homogeneous m P i.isLt hw, congrFun (stepSubst_sampleV m P) i]

theorem stepEval_negGrid_sampleH (m : ℕ) (P : Finset ℕ) :
    (fun i => stepEval m P (negGrid (sampleH m i))) = tOne - stepY m P := by
  funext i
  have hy := congrFun (stepEval_gridSeries m P) i
  rw [congrFun (negGrid_sampleH m) i, Pi.sub_apply, map_sub, hy, Pi.sub_apply]
  simp only [tOne]
  split_ifs <;> simp

section Truncation

private abbrev StepGridMatrix (m : ℕ) := Matrix (Fin m) (Fin m) GridRing

private theorem mulVec_tOne_apply {m : ℕ} (M : StepGridMatrix m) (i : Fin m) (hm : 0 < m) :
    (M *ᵥ tOne) i = M i ⟨0, hm⟩ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
  · simp [tOne]
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun he => hj (Fin.ext he)
    simp [tOne, hj0]
  · simp

private def takeSeries {n m : ℕ} (hnm : n ≤ m) (f : Trunc m GridRing) :
    Trunc n GridRing := fun i => f (i.castLE hnm)

private def takeMatrix {n m : ℕ} (hnm : n ≤ m) (M : StepGridMatrix m) :
    StepGridMatrix n := fun i j => M (i.castLE hnm) (j.castLE hnm)

private theorem takeMatrix_mul {n m : ℕ} (hnm : n ≤ m) {M : StepGridMatrix m}
    (hM : IsLowerTri M) (N : StepGridMatrix m) :
    takeMatrix hnm (M * N) = takeMatrix hnm M * takeMatrix hnm N := by
  funext i j
  simp only [takeMatrix, Matrix.mul_apply]
  let s := Finset.univ.filter (fun k : Fin m => k.val < n)
  have hsub : s ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun a ha => (⟨a.val, (Finset.mem_filter.mp ha).2⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_univ _
    · intro a ha b hb he
      exact Fin.ext (congrArg (fun k : Fin n => k.val) he)
    · intro b _
      exact ⟨b.castLE hnm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩
    · intro a ha
      rfl
  · intro a _ ha
    have hna : n ≤ a.val := Nat.le_of_not_gt fun ht =>
      ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
    rw [hM _ _ (i.isLt.trans_le hna), zero_mul]

private theorem takeMatrix_one {n m : ℕ} (hnm : n ≤ m) : takeMatrix hnm 1 = 1 := by
  funext i j
  simp [takeMatrix, Matrix.one_apply]

private theorem takeMatrix_diag {n m : ℕ} (hnm : n ≤ m) (A : Fin m → GridRing) :
    takeMatrix hnm (Matrix.diagonal A) = Matrix.diagonal (fun i => A (i.castLE hnm)) := by
  funext i j
  simp [takeMatrix, Matrix.diagonal_apply]

private theorem takeMatrix_mulMat {n m : ℕ} (hnm : n ≤ m) (f : Trunc m GridRing) :
    takeMatrix hnm (mulMat f) = mulMat (takeSeries hnm f) := by
  funext i j
  simp only [takeMatrix, mulMat_apply, takeSeries, Fin.val_castLE]
  split_ifs <;> rfl

private theorem takeMatrix_invUnitri {n m : ℕ} (hnm : n ≤ m) {M : StepGridMatrix m}
    (hM : IsUnitri M) :
    takeMatrix hnm (invUnitri M) = invUnitri (takeMatrix hnm M) := by
  refine invUnitri_unique ⟨fun i j h => hM.1 _ _ h, fun i => hM.2 _⟩ ?_
  rw [← takeMatrix_mul hnm hM.1, mul_invUnitri hM, takeMatrix_one]

private theorem takeSeries_tMul {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (f g : Trunc m GridRing) :
    takeSeries hnm (tMul f g) = tMul (takeSeries hnm f) (takeSeries hnm g) := by
  apply mulMat_injective hn
  rw [← takeMatrix_mulMat, ← mulMat_mul, takeMatrix_mul hnm (isLowerTri_mulMat f),
    takeMatrix_mulMat, takeMatrix_mulMat, mulMat_mul]

private theorem takeSeries_tInv {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {f : Trunc m GridRing} (hf : ∀ hm : 0 < m, f ⟨0, hm⟩ = 1) :
    takeSeries hnm (tInv f 1) = tInv (takeSeries hnm f) 1 := by
  refine tInv_unique _ _ _ (fun h0 => ?_) ?_
  · change 1 * f ⟨0, h0.trans_le hnm⟩ = 1
    rw [hf, mul_one]
  · rw [← takeSeries_tMul hn hnm, tMul_tInv f 1 (fun h0 => by rw [hf h0, mul_one])]
    rfl

private theorem takeSeries_matrix_mulVec {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {M : StepGridMatrix m} (hM : IsLowerTri M) (f : Trunc m GridRing) :
    takeSeries hnm (M *ᵥ f) = takeMatrix hnm M *ᵥ takeSeries hnm f := by
  have heq := takeMatrix_mul hnm hM (mulMat f)
  rw [takeMatrix_mulMat] at heq
  have hf : mulMat f *ᵥ tOne = f := by rw [mulMat_mulVec, tMul_one]
  have hg : mulMat (takeSeries hnm f) *ᵥ tOne = takeSeries hnm f := by
    rw [mulMat_mulVec, tMul_one]
  funext i
  rw [← hg, Matrix.mulVec_mulVec, mulVec_tOne_apply _ i hn, ← heq]
  change (M *ᵥ f) (i.castLE hnm) = (M * mulMat f) (i.castLE hnm) ⟨0, hn.trans_le hnm⟩
  rw [← mulVec_tOne_apply (M * mulMat f) (i.castLE hnm) (hn.trans_le hnm),
    ← Matrix.mulVec_mulVec, hf]

private theorem takeSeries_projected_stepU {m h l : ℕ} (P Q : Finset ℕ) :
    takeSeries (Nat.sub_le m l) (fun i => zeroRetainedHom h (stepU m P i)) =
      fun i => zeroRetainedHom h (stepU (m - l) (shortP m h l P Q) i) := by
  funext i
  by_cases hi : i.val = 0
  · simp [takeSeries, stepU, coordU, hi]
  · by_cases hj : h ∣ i.val
    · by_cases hp : i.val ∈ P <;> by_cases hp' : i.val ∈ shortP m h l P Q <;>
        simp [takeSeries, stepU, coordU, hi, hp, hp', zeroRetainedHom, hj]
    · have he : (i.val ∈ shortP m h l P Q) = (i.val ∈ P) := by
        simp [shortP, hj, Nat.pos_of_ne_zero hi, i.isLt]
      simp [takeSeries, stepU, coordU, hi, he]

private theorem takeSeries_projected_stepY {m h l : ℕ} (hn : 0 < m - l) (P Q : Finset ℕ) :
    takeSeries (Nat.sub_le m l) (fun i => zeroRetainedHom h (stepY m P i)) =
      fun i => zeroRetainedHom h (stepY (m - l) (shortP m h l P Q) i) := by
  let n := m - l
  let Ps := shortP m h l P Q
  let φ := zeroRetainedHom h
  let hnm : n ≤ m := Nat.sub_le m l
  have hU : takeSeries hnm (fun i => φ (stepU m P i)) = fun i => φ (stepU n Ps i) :=
    takeSeries_projected_stepU P Q
  have hV : takeSeries hnm (fun i => φ (stepV m P i)) = fun i => φ (stepV n Ps i) := by
    funext i
    by_cases hi : i.val = 0
    · simp [takeSeries, stepV, coordV, hi]
    · by_cases hj : h ∣ i.val
      · by_cases hp : i.val ∈ P <;> by_cases hp' : i.val ∈ Ps <;>
          simp [takeSeries, stepV, coordV, hi, hp, hp', φ, zeroRetainedHom, hj]
      · have he : (i.val ∈ Ps) = (i.val ∈ P) := by
          have hik : i.val < m - l := i.isLt
          simp [Ps, shortP, hj, Nat.pos_of_ne_zero hi, hik]
        simp [takeSeries, stepV, coordV, hi, he]
  change takeSeries hnm (fun i => φ (stepY m P i)) = fun i => φ (stepY n Ps i)
  rw [map_stepY_formula φ m P, map_stepY_formula φ n Ps]
  change tOne - takeSeries hnm (tMul _ _) = _
  rw [takeSeries_tMul hn hnm, takeSeries_tInv hn hnm, hV, hU]
  intro hm
  rw [stepU_zero, map_one]

end Truncation

section PeriodicOperators

private abbrev GridMatrix (m : ℕ) := Matrix (Fin m) (Fin m) GridRing

private noncomputable def stepDelay (m k : ℕ) : Trunc m GridRing :=
  fun i => if i.val = k then 1 else 0

/-- Translating by a multiple of a cyclic period preserves the mask on every overlap. -/
theorem period_at_multiple {m h : ℕ} {C : Fin m → ℤ}
    (hC : HasCyclicPeriod m C h) (i j : Fin m) (hji : j ≤ i) (hdvd : h ∣ i.val - j.val) :
    C i = C j := by
  obtain ⟨n, hn⟩ := hdvd
  have hji' : j.val ≤ i.val := hji
  have hii : i.val = j.val + n * h := by
    have heq := Nat.add_sub_of_le hji'
    rw [hn, mul_comm] at heq
    omega
  have hwalk : ∀ n, ∀ hi : j.val + n * h < m, C ⟨j.val + n * h, hi⟩ = C j := by
    intro n
    induction n with
    | zero => intro hi; simp
    | succ n ih =>
      intro hi
      have hs : j.val + n * h + h = j.val + (n + 1) * h := by ring
      have hp : j.val + n * h < m := by omega
      have hm : 0 < m := Nat.zero_le j.val |>.trans_lt j.isLt
      have hstep := hC hm ⟨j.val + n * h, hp⟩
      change C ⟨(j.val + n * h + h) % m, _⟩ = C ⟨j.val + n * h, hp⟩ at hstep
      have hmod : (j.val + n * h + h) % m = j.val + (n + 1) * h :=
        (Nat.mod_eq_of_lt (by omega)).trans hs
      exact (congrArg C (Fin.ext hmod.symm)).trans (hstep.trans (ih hp))
  have hh := hwalk n (hii ▸ i.isLt)
  exact (congrArg C (Fin.ext hii)).trans hh

private theorem diagonal_comm_stepDelay {m h k : ℕ} {C : Fin m → ℤ}
    (hC : HasCyclicPeriod m C h) (hk : h ∣ k) :
    Commute (Matrix.diagonal (intMask C)) (mulMat (stepDelay m k)) := by
  change Matrix.diagonal (intMask C) * mulMat (stepDelay m k) =
    mulMat (stepDelay m k) * Matrix.diagonal (intMask C)
  funext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mulMat_apply]
  split_ifs with hij
  · by_cases hdiff : i.val - j.val = k
    · rw [show intMask C i = intMask C j from
        congrArg (fun z : ℤ => (z : GridRing)) (period_at_multiple hC i j hij (hdiff ▸ hk))]
      exact mul_comm _ _
    · simp [stepDelay, hdiff]
  · simp

private theorem commute_invUnitri {m : ℕ} {M T : GridMatrix m}
    (hM : IsUnitri M) (hMT : Commute M T) : Commute (invUnitri M) T := by
  change invUnitri M * T = T * invUnitri M
  calc
    invUnitri M * T = (invUnitri M * T) * (M * invUnitri M) := by
      rw [mul_invUnitri hM, Matrix.mul_one]
    _ = (invUnitri M * (T * M)) * invUnitri M := by simp only [Matrix.mul_assoc]
    _ = (invUnitri M * (M * T)) * invUnitri M := by rw [hMT.eq]
    _ = T * invUnitri M := by rw [← Matrix.mul_assoc, invUnitri_mul hM, Matrix.one_mul]

private theorem opD_comm_stepDelay {m h k : ℕ} {y : Trunc m GridRing} {C : Fin m → ℤ}
    (hy : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0)
    (hC : HasCyclicPeriod m C h) (hk : h ∣ k) :
    Commute (opD y (intMask C)) (mulMat (stepDelay m k)) := by
  have hd := diagonal_comm_stepDelay hC hk
  have hy' : Commute (mulMat y) (mulMat (stepDelay m k)) := mulMat_comm _ _
  have hE : Commute (1 - Matrix.diagonal (intMask C) * mulMat y) (mulMat (stepDelay m k)) :=
    (Commute.one_left _).sub_left (hd.mul_left hy')
  exact (commute_invUnitri (isUnitri_one_sub_diag_mulMat hy _) hE).mul_left hd

private theorem opX_comm_stepDelay {m : ℕ} (k : ℕ) {y : Trunc m GridRing}
    (hy : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0) :
    Commute (opX y) (mulMat (stepDelay m k)) := by
  rw [opX_eq_mulMat_tInv hy]
  exact mulMat_comm _ _

private theorem opPhi_comm_stepDelay {m h k : ℕ} {y : Trunc m GridRing} {A B : Fin m → ℤ}
    (hy : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0)
    (hA : HasCyclicPeriod m A h) (hB : HasCyclicPeriod m B h) (hk : h ∣ k) :
    Commute (opPhi y (intMask A) (intMask B)) (mulMat (stepDelay m k)) :=
  (opD_comm_stepDelay hy hB hk).mul_left
    ((opX_comm_stepDelay k hy).add_left (opD_comm_stepDelay hy hA hk))

private theorem opPsi_comm_stepDelay {m h k : ℕ} {y : Trunc m GridRing} {A B : Fin m → ℤ}
    (hy : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0)
    (hA : HasCyclicPeriod m A h) (hB : HasCyclicPeriod m B h) (hk : h ∣ k) :
    Commute (opPsi y (intMask A) (intMask B)) (mulMat (stepDelay m k)) :=
  ((opX_comm_stepDelay k hy).add_left (opD_comm_stepDelay hy hB hk)).mul_left
    (opD_comm_stepDelay hy hA hk)

private theorem matrixCoeff_map_mulMat (h : ℕ) {m : ℕ} (lam : ℕ →₀ ℕ) (f : Trunc m GridRing) :
    matrixCoeff lam ((mulMat f).map (splitSteps h)) =
      mulMat (fun i => extractRetained h lam (f i)) := by
  funext i j
  simp only [matrixCoeff, Matrix.map_apply, mulMat_apply, extractRetained]
  split_ifs <;> simp

private theorem matrixCoeff_mul_const {m : ℕ} (lam : ℕ →₀ ℕ)
    (M : StepMatrix m) (T : GridMatrix m) :
    matrixCoeff lam (M * T.map MvPolynomial.C) = matrixCoeff lam M * T := by
  funext i j
  simp only [matrixCoeff, Matrix.mul_apply, Matrix.map_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

private theorem matrixCoeff_const_mul {m : ℕ} (lam : ℕ →₀ ℕ)
    (M : StepMatrix m) (T : GridMatrix m) :
    matrixCoeff lam (T.map MvPolynomial.C * M) = T * matrixCoeff lam M := by
  funext i j
  simp only [matrixCoeff, Matrix.mul_apply, Matrix.map_apply, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_C_mul]

private theorem matrixCoeff_comm_stepDelay {m : ℕ} (h k : ℕ) (lam : ℕ →₀ ℕ)
    {M : GridMatrix m} (hc : Commute M (mulMat (stepDelay m k))) :
    Commute (matrixCoeff lam (M.map (splitSteps h))) (mulMat (stepDelay m k)) := by
  let T := mulMat (stepDelay m k)
  have ht : T.map (splitSteps h) = T.map MvPolynomial.C := by
    funext i j
    dsimp only [Matrix.map_apply, T]
    simp only [mulMat_apply, stepDelay]
    split_ifs <;> simp
  have hmap :
      M.map (splitSteps h) * T.map (splitSteps h) =
        T.map (splitSteps h) * M.map (splitSteps h) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hc.eq]
  rw [ht] at hmap
  have hcoef := congrArg (matrixCoeff lam) hmap
  rw [matrixCoeff_mul_const, matrixCoeff_const_mul] at hcoef
  exact hcoef

private theorem stepWeight_lt_of_lt {μ lam : ℕ →₀ ℕ} (hlt : μ < lam)
    (hpos : ∀ j ∈ lam.support, 0 < j) : stepWeight μ < stepWeight lam := by
  have hdiff : lam - μ ≠ 0 := by
    intro hn
    exact hlt.ne ((tsub_eq_zero_iff_le.mp hn).antisymm hlt.le).symm
  have hp : ∀ j ∈ (lam - μ).support, 0 < j := by
    intro j hj
    apply hpos
    rw [Finsupp.mem_support_iff] at hj ⊢
    intro hn
    apply hj
    simp [Finsupp.tsub_apply, hn]
  have hsum := stepWeight_add (lam - μ) μ
  rw [tsub_add_cancel_of_le hlt.le] at hsum
  have := stepWeight_pos hdiff hp
  omega

private theorem matrixCoeff_stepR_low_commute {m h l : ℕ} {P Q : Finset ℕ}
    (hagree : ∀ a < m, ¬ h ∣ a → (a ∈ Q ↔ a ∈ P))
    (hmin : ∀ a < l, ¬ ShorteningWitness m h P Q a)
    {M : GridMatrix m} (hM : ∀ k, h ∣ k → Commute M (mulMat (stepDelay m k)))
    {lam : ℕ →₀ ℕ} (hlam : stepWeight lam = l)
    (hpos : ∀ j ∈ lam.support, 0 < j) (α β : ℕ →₀ ℕ) (hβ : β < lam) :
    comm (matrixCoeff α (M.map (splitSteps h)))
      (matrixCoeff β ((mulMat (stepR m P Q)).map (splitSteps h))) = 0 := by
  have hwt : stepWeight β < l := hlam ▸ stepWeight_lt_of_lt hβ hpos
  rw [matrixCoeff_map_mulMat]
  by_cases hret : retPart h β = β
  · let c : GridRing := C ((stepRRec P Q (stepWeight β)).coeff β)
    have heq : (fun i : Fin m => extractRetained h β (stepR m P Q i)) =
        c • stepDelay m (stepWeight β) := by
      funext i
      change extractRetained h β (stepRRec P Q i.val) = _
      rw [extractRetained_stepRRec_low hagree hmin i.isLt hwt]
      simp only [hret, true_and, stepDelay, Pi.smul_apply, smul_eq_mul]
      by_cases hi : stepWeight β = i.val
      · simp [hi, c]
      · simp [hi, Ne.symm hi]
    rw [heq, mulMat_smul, comm]
    have hshift := matrixCoeff_comm_stepDelay h (stepWeight β) α
      (hM _ (dvd_stepWeight_of_retPart_eq_self hret))
    rw [Matrix.mul_smul, Matrix.smul_mul, hshift.eq, sub_self]
  · have heq : (fun i : Fin m => extractRetained h β (stepR m P Q i)) = 0 := by
      funext i
      change extractRetained h β (stepRRec P Q i.val) = 0
      rw [extractRetained_stepRRec_low hagree hmin i.isLt hwt]
      simp [hret]
    rw [heq, mulMat_zero, comm, Matrix.mul_zero, Matrix.zero_mul, sub_self]

/-- Exact retained coefficient of one side of the prefix test after multiplying by the
quotient. The original prefix is specialized in both outside factors. -/
private theorem extract_retained_prefix_side {m h l : ℕ} {P Q : Finset ℕ}
    (hagree : ∀ a < m, ¬ h ∣ a → (a ∈ Q ↔ a ∈ P))
    (hmin : ∀ a < l, ¬ ShorteningWitness m h P Q a)
    {M : GridMatrix m} (hM : ∀ k, h ∣ k → Commute M (mulMat (stepDelay m k)))
    {lam : ℕ →₀ ℕ} (hlam : stepWeight lam = l)
    (hpos : ∀ j ∈ lam.support, 0 < j) (L U : GridMatrix m) :
    matrixCoeff lam ((L.map (splitSteps h)) *
        comm (M.map (splitSteps h)) ((mulMat (stepR m P Q)).map (splitSteps h)) *
        (U.map (splitSteps h))) =
      L.map (zeroRetainedHom h) *
        comm (M.map (zeroRetainedHom h))
          (mulMat (fun i => extractRetained h lam (stepR m P Q i))) *
        U.map (zeroRetainedHom h) := by
  rw [retained_coeff_prefix_comm _ _ _ _ _
    (matrixCoeff_stepR_low_commute hagree hmin hM hlam hpos), matrixCoeff_map_mulMat]
  have hs (D : GridMatrix m) :
      matrixCoeff 0 (D.map (splitSteps h)) = D.map (zeroRetainedHom h) := by
    funext i j
    exact extractRetained_zero h (D i j)
  rw [hs, hs, hs]

end PeriodicOperators

section PrefixExtraction

private theorem prefixSide_eq_mul_ratio {m : ℕ} (M : GridMatrix m)
    (U V R : Trunc m GridRing)
    (hU : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1)
    (hRU : tMul R U = V) :
    (mulMat (tInv U 1) * comm M (mulMat R) * mulMat U) *ᵥ tOne =
      tMul R (tMul (M *ᵥ V) (tInv V 1) - tMul (M *ᵥ U) (tInv U 1)) := by
  have hinv : tMul R (tInv V 1) = tInv U 1 := by
    refine tInv_unique U _ 1 (fun hm => by rw [hU hm, mul_one]) ?_
    rw [← tMul_assoc, tMul_comm U R, hRU, tMul_tInv V 1 (fun hm => by rw [hV hm, mul_one])]
  have h₁ : (mulMat (tInv U 1) * (M * mulMat R) * mulMat U) *ᵥ tOne =
      tMul R (tMul (M *ᵥ V) (tInv V 1)) := by
    simp only [← Matrix.mulVec_mulVec, mulMat_mulVec, tMul_one, hRU]
    rw [tMul_comm (M *ᵥ V), ← tMul_assoc, hinv]
  have h₂ : (mulMat (tInv U 1) * (mulMat R * M) * mulMat U) *ᵥ tOne =
      tMul R (tMul (M *ᵥ U) (tInv U 1)) := by
    simp only [← Matrix.mulVec_mulVec, mulMat_mulVec, tMul_one]
    rw [tMul_comm (M *ᵥ U), ← tMul_assoc, tMul_comm (tInv U 1) R, tMul_assoc]
  rw [comm, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mulVec, h₁, h₂, tMul_sub]

private theorem map_mulMat_ring {m : ℕ} (φ : GridRing →+* GridRing) (f : Trunc m GridRing) :
    (mulMat f).map φ = mulMat (fun i => φ (f i)) := by
  funext i j
  simp only [Matrix.map_apply, mulMat_apply]
  split_ifs <;> simp

private theorem extractRetained_as_delayed_short {m h l : ℕ} {P Q : Finset ℕ}
    (hagree : ∀ a < m, ¬ h ∣ a → (a ∈ Q ↔ a ∈ P))
    (hmin : ∀ a < l, ¬ ShorteningWitness m h P Q a)
    {lam : ℕ →₀ ℕ} (hret : retPart h lam = lam) (hlam : stepWeight lam = l)
    (k : Fin m) :
    extractRetained h lam (stepR m P Q k) =
      if l ≤ k.val then
        C ((stepRRec P Q l).coeff lam) *
          zeroRetainedHom h (stepRRec (shortP m h l P Q) (shortQ m l Q) (k.val - l))
      else 0 := by
  by_cases hk : l ≤ k.val
  · rw [ite_eq_left hk]
    change extractRetained h lam (stepRRec P Q k.val) = _
    have hi : k.val - l < m - l := by omega
    simpa only [Nat.add_sub_cancel' hk] using
      extractRetained_stepRRec_eq_short hagree hmin hret hlam (k.val - l) hi
  · rw [ite_eq_right hk]
    exact extractRetained_stepRRec_before (hlam ▸ Nat.lt_of_not_ge hk)

private noncomputable def conjugateComm {m : ℕ} (L M R U : GridMatrix m) : GridMatrix m :=
  L * comm M R * U

private theorem extracted_prefix_agree_on_firstColumn {m h l : ℕ} {P Q : Finset ℕ}
    (hm : 0 < m)
    (hagree : ∀ a < m, ¬ h ∣ a → (a ∈ Q ↔ a ∈ P))
    (hmin : ∀ a < l, ¬ ShorteningWitness m h P Q a)
    {lam : ℕ →₀ ℕ} (hlam : stepWeight lam = l) (hpos : ∀ j ∈ lam.support, 0 < j)
    (L M U Lb Mb Ub : GridMatrix m)
    (hM : ∀ k, h ∣ k → Commute M (mulMat (stepDelay m k)))
    (hMb : ∀ k, h ∣ k → Commute Mb (mulMat (stepDelay m k)))
    (hfirst : ∀ i, conjugateComm L M (mulMat (stepR m P Q)) U i ⟨0, hm⟩ =
      conjugateComm Lb Mb (mulMat (stepR m P Q)) Ub i ⟨0, hm⟩) (i : Fin m) :
    let R := mulMat (fun j => extractRetained h lam (stepR m P Q j))
    conjugateComm (L.map (zeroRetainedHom h)) (M.map (zeroRetainedHom h)) R
        (U.map (zeroRetainedHom h)) i ⟨0, hm⟩ =
      conjugateComm (Lb.map (zeroRetainedHom h)) (Mb.map (zeroRetainedHom h)) R
        (Ub.map (zeroRetainedHom h)) i ⟨0, hm⟩ := by
  let R := mulMat (stepR m P Q)
  let R' := mulMat (fun j => extractRetained h lam (stepR m P Q j))
  let φ := zeroRetainedHom h
  let ψ := splitSteps h
  have hside (L M U : GridMatrix m) (hM : ∀ k, h ∣ k → Commute M (mulMat (stepDelay m k))) :
      matrixCoeff lam ((conjugateComm L M R U).map ψ) =
        conjugateComm (L.map φ) (M.map φ) R' (U.map φ) := by
    have he : (comm M R).map ψ = comm (M.map ψ) (R.map ψ) := by
      funext i j
      simp only [comm, Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.mul_apply,
        map_sum, map_mul]
    rw [conjugateComm, Matrix.map_mul, Matrix.map_mul, he, conjugateComm]
    exact extract_retained_prefix_side hagree hmin hM hlam hpos L U
  have heq := congrArg (extractRetained h lam) (hfirst i)
  change (matrixCoeff lam ((conjugateComm L M R U).map ψ)) i ⟨0, hm⟩ =
    (matrixCoeff lam ((conjugateComm Lb Mb R Ub).map ψ)) i ⟨0, hm⟩ at heq
  rw [hside L M U hM, hside Lb Mb Ub hMb] at heq
  exact heq

/-- The retained coefficient of the specialized prefix equation is the same first column
with all outside factors projected to free variables and with the delayed shortened quotient. -/
theorem extract_retained_prefix_test {m h l : ℕ} {P Q : Finset ℕ}
    (hm : 0 < m)
    (hagree : ∀ a < m, ¬ h ∣ a → (a ∈ Q ↔ a ∈ P))
    (hl : ShorteningWitness m h P Q l)
    (hmin : ∀ a < l, ¬ ShorteningWitness m h P Q a)
    {A B : Fin m → ℤ} (hA : HasCyclicPeriod m A h) (hB : HasCyclicPeriod m B h)
    (P₁ Q₁ P₂ Q₂ : Fin m → GridRing)
    (hP₁ : ∀ hm : 0 < m, P₁ ⟨0, hm⟩ = 1) (hQ₁ : ∀ hm : 0 < m, Q₁ ⟨0, hm⟩ = 1)
    (hP₂ : ∀ hm : 0 < m, P₂ ⟨0, hm⟩ = 1) (hQ₂ : ∀ hm : 0 < m, Q₂ ⟨0, hm⟩ = 1)
    (hR₁ : tMul (stepR m P Q) (prefixU (stepY m P) P₁) = prefixU (stepY m P) Q₁)
    (hR₂ : tMul (stepR m P Q) (prefixU (stepY m P) P₂) = prefixU (stepY m P) Q₂)
    (hpre : prefixDiff (stepY m P) P₁ Q₁ P₂ Q₂ (intMask A) (intMask B) = 0) :
    ∃ c : ℚ, c ≠ 0 ∧
      let y := stepY m P
      let U₁ := prefixU y P₁
      let U₂ := prefixU y P₂
      let M₁ := opPhi y (intMask A) (intMask B)
      let M₂ := opPsi y (intMask A) (intMask B)
      let φ := zeroRetainedHom h
      let R := mulMat (fun k : Fin m => if l ≤ k.val then
        C c * φ (stepRRec (shortP m h l P Q) (shortQ m l Q) (k.val - l)) else 0)
      ∀ i, ((mulMat (tInv U₁ 1)).map φ * comm (M₁.map φ) R * (mulMat U₁).map φ)
          i ⟨0, hm⟩ =
        ((mulMat (tInv U₂ 1)).map φ * comm (M₂.map φ) R * (mulMat U₂).map φ) i ⟨0, hm⟩ := by
  obtain ⟨lam, hret, hlam, hpos, hc⟩ := exists_retained_monomial_of_witness hl
  refine ⟨(stepRRec P Q l).coeff lam, hc, ?_⟩
  dsimp only
  let y := stepY m P
  let U₁ := prefixU y P₁
  let V₁ := prefixU y Q₁
  let U₂ := prefixU y P₂
  let V₂ := prefixU y Q₂
  let M₁ := opPhi y (intMask A) (intMask B)
  let M₂ := opPsi y (intMask A) (intMask B)
  let R := stepR m P Q
  let L₁ := mulMat (tInv U₁ 1)
  let L₂ := mulMat (tInv U₂ 1)
  have hy : ∀ hm' : 0 < m, y ⟨0, hm'⟩ = 0 := stepY_zero m P
  have hside₁ := prefixSide_eq_mul_ratio M₁ U₁ V₁ R (fun hm' => prefixU_zero hy _ (hP₁ hm'))
    (fun hm' => prefixU_zero hy _ (hQ₁ hm')) hR₁
  have hside₂ := prefixSide_eq_mul_ratio M₂ U₂ V₂ R (fun hm' => prefixU_zero hy _ (hP₂ hm'))
    (fun hm' => prefixU_zero hy _ (hQ₂ hm')) hR₂
  have heq :
      tMul (M₁ *ᵥ V₁) (tInv V₁ 1) - tMul (M₁ *ᵥ U₁) (tInv U₁ 1) =
        tMul (M₂ *ᵥ V₂) (tInv V₂ 1) - tMul (M₂ *ᵥ U₂) (tInv U₂ 1) :=
    sub_eq_zero.mp hpre
  have hfirst (i : Fin m) :
      (L₁ * comm M₁ (mulMat R) * mulMat U₁) i ⟨0, hm⟩ =
        (L₂ * comm M₂ (mulMat R) * mulMat U₂) i ⟨0, hm⟩ := by
    have e₁ := congrFun hside₁ i
    have e₂ := congrFun hside₂ i
    rw [mulVec_tOne_apply (L₁ * comm M₁ (mulMat R) * mulMat U₁) i hm, heq] at e₁
    rw [mulVec_tOne_apply (L₂ * comm M₂ (mulMat R) * mulMat U₂) i hm] at e₂
    exact e₁.trans e₂.symm
  have hM₁ (k : ℕ) (hk : h ∣ k) : Commute M₁ (mulMat (stepDelay m k)) :=
    opPhi_comm_stepDelay hy hA hB hk
  have hM₂ (k : ℕ) (hk : h ∣ k) : Commute M₂ (mulMat (stepDelay m k)) :=
    opPsi_comm_stepDelay hy hA hB hk
  intro i
  have h := extracted_prefix_agree_on_firstColumn hm hagree hmin hlam hpos L₁ M₁ (mulMat U₁)
    L₂ M₂ (mulMat U₂) hM₁ hM₂ hfirst i
  simpa only [conjugateComm, extractRetained_as_delayed_short hagree hmin hret hlam] using h

end PrefixExtraction

section DelayCancellation

private theorem tMul_stepDelay_apply {m l : ℕ} (hl : l < m) (f : Trunc m GridRing) (i : Fin m) :
    tMul (stepDelay m l) f i = if h : l ≤ i.val then f ⟨i.val - l, by omega⟩ else 0 := by
  rw [tMul_comm, tMul, Finset.sum_eq_single (⟨l, hl⟩ : Fin m)]
  · by_cases hi : l ≤ i.val <;> simp [stepDelay, hi]
  · intro j _ hj
    have hj' : j.val ≠ l := fun he => hj (Fin.ext he)
    by_cases hji : j.val ≤ i.val <;> simp [stepDelay, hj', hji]
  · simp

private theorem comm_delay_mul {m : ℕ} (D T R : GridMatrix m) (hDT : Commute D T) :
    comm D (T * R) = T * comm D R := by
  rw [comm, comm, ← Matrix.mul_assoc D T, hDT.eq, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_sub]

private theorem cancel_delayed_comm {m l : ℕ} (hl : l < m) (c : ℚ) (hc : c ≠ 0)
    (D : GridMatrix m) (hDT : Commute D (mulMat (stepDelay m l)))
    (R U : Trunc m GridRing)
    (heq : comm D (mulMat (fun k : Fin m => if l ≤ k.val then
        C c * R ⟨k.val - l, by omega⟩ else 0)) *ᵥ U = 0) :
    ∀ i : Fin (m - l), (comm D (mulMat R) *ᵥ U) ⟨i.val, by omega⟩ = 0 := by
  have hd : (fun k : Fin m => if l ≤ k.val then C c * R ⟨k.val - l, by omega⟩ else 0) =
      (C c : GridRing) • tMul (stepDelay m l) R := by
    funext k
    rw [Pi.smul_apply, smul_eq_mul, tMul_stepDelay_apply hl]
    split_ifs <;> simp
  rw [hd, mulMat_smul, ← mulMat_mul, comm, Matrix.mul_smul, Matrix.smul_mul,
    ← smul_sub, ← comm, comm_delay_mul _ _ _ hDT, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, mulMat_mulVec] at heq
  intro i
  have hi : l + i.val < m := by omega
  have hz := congrFun heq ⟨l + i.val, hi⟩
  rw [Pi.smul_apply, smul_eq_mul, tMul_stepDelay_apply hl,
    dite_eq_left (Nat.le_add_right l _)] at hz
  have hefin : (⟨(l + i.val) - l, by omega⟩ : Fin m) = ⟨i.val, by omega⟩ :=
    Fin.ext (Nat.add_sub_cancel_left l i.val)
  rw [hefin] at hz
  exact (mul_eq_zero.mp hz).resolve_left (MvPolynomial.C_ne_zero.mpr hc)

private theorem prefixU_unique_boundary {m : ℕ} {y U : Trunc m GridRing} (P : Finset ℕ)
    (hy : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0) (hU : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1)
    (hoff : ∀ i : Fin m, 0 < i.val → i.val ∉ P → U i = 0)
    (hon : ∀ i : Fin m, 0 < i.val → i.val ∈ P → tMul (tOne - y) U i = 0) :
    U = prefixU y (sampleMask m P) := by
  let D := Matrix.diagonal (sampleMask m P)
  let T := 1 - D * mulMat y
  have hrec : T *ᵥ U = D *ᵥ tOne := by
    funext i
    simp only [T, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      D, Matrix.mulVec_diagonal, mulMat_mulVec, Pi.sub_apply]
    rcases Nat.eq_zero_or_pos i.val with hi | hi
    · have hm : 0 < m := Nat.zero_le i.val |>.trans_lt i.isLt
      have heq : i = ⟨0, hm⟩ := Fin.ext hi
      subst i
      rw [tMul_zero_apply hm, hy hm, zero_mul, mul_zero, sub_zero, hU hm, sampleMask_zero P hm,
        one_mul]
      simp [tOne]
    · rw [sampleMask_pos P hi, cutBit]
      by_cases hp : i.val ∈ P
      · simp only [ite_eq_left hp, Int.cast_one, one_mul, tOne, hi.ne', ite_false]
        have hh := hon i hi hp
        rwa [sub_tMul, one_tMul, Pi.sub_apply] at hh
      · simp [hp, hoff i hi hp]
  have hunit := isUnitri_one_sub_diag_mulMat hy (sampleMask m P)
  rw [prefixU, opD, ← Matrix.mulVec_mulVec, ← hrec]
  change U = invUnitri T *ᵥ (T *ᵥ U)
  rw [Matrix.mulVec_mulVec, invUnitri_mul hunit, Matrix.one_mulVec]

private theorem projected_stepU_is_prefix {m h : ℕ} (P P' : Finset ℕ)
    (hoff : ∀ i < m, ¬ h ∣ i → (i ∈ P ↔ i ∈ P')) :
    (fun i => zeroRetainedHom h (stepU m P i)) =
      prefixU (fun i => zeroRetainedHom h (stepY m P i)) (sampleMask m P') := by
  refine prefixU_unique_boundary P' (fun hm => by rw [stepY_zero, map_zero])
    (fun hm => by rw [stepU_zero, map_one]) ?_ ?_
  · intro i hi hn
    by_cases hd : h ∣ i.val
    · by_cases hp : i.val ∈ P <;> simp [stepU, coordU, hi.ne', hp, zeroRetainedHom, hd]
    · have hp : i.val ∉ P := fun hf => hn ((hoff _ i.isLt hd).mp hf)
      simp [stepU, coordU, hi.ne', hp]
  · intro i hi hp'
    have hv :
        tMul (tOne - fun j => zeroRetainedHom h (stepY m P j))
          (fun j => zeroRetainedHom h (stepU m P j)) i =
        zeroRetainedHom h (stepV m P i) := by
      let φ := zeroRetainedHom h
      have hsub : (fun j => φ (((tOne : Trunc m GridRing) - stepY m P) j)) =
          tOne - fun j => φ (stepY m P j) := by
        funext j
        rw [Pi.sub_apply, Pi.sub_apply, map_sub, congrFun (map_tOne_ring φ) j]
      rw [← congrFun (tOne_sub_stepY_mul_stepU m P) i,
        congrFun (map_tMul_ring φ (tOne - stepY m P) (stepU m P)) i, hsub]
    rw [hv]
    by_cases hd : h ∣ i.val
    · by_cases hp : i.val ∈ P <;> simp [stepV, coordV, hi.ne', hp, zeroRetainedHom, hd]
    · have hp := (hoff _ i.isLt hd).mpr hp'
      simp [stepV, coordV, hi.ne', hp]

end DelayCancellation

section ShorterPrefix

private theorem takeMatrix_opX {n m : ℕ} (hnm : n ≤ m) {y : Trunc m GridRing}
    (hy : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0) :
    takeMatrix hnm (opX y) = opX (takeSeries hnm y) := by
  unfold opX
  rw [takeMatrix_invUnitri hnm (isUnitri_one_sub_mulMat hy)]
  congr 1
  change takeMatrix hnm 1 - takeMatrix hnm (mulMat y) = _
  rw [takeMatrix_one, takeMatrix_mulMat]

private theorem takeMatrix_opD {n m : ℕ} (hnm : n ≤ m) {y : Trunc m GridRing}
    (hy : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0) (A : Fin m → GridRing) :
    takeMatrix hnm (opD y A) = opD (takeSeries hnm y) (fun i => A (i.castLE hnm)) := by
  unfold opD
  rw [takeMatrix_mul hnm (isUnitri_invUnitri _).1,
    takeMatrix_invUnitri hnm (isUnitri_one_sub_diag_mulMat hy A), takeMatrix_diag]
  congr 2
  change takeMatrix hnm 1 - takeMatrix hnm (Matrix.diagonal A * mulMat y) = _
  rw [takeMatrix_one, takeMatrix_mul hnm (isLowerTri_diagonal A), takeMatrix_diag,
    takeMatrix_mulMat]

private theorem opD_lower {m : ℕ} (y : Trunc m GridRing) (A : Fin m → GridRing) :
    IsLowerTri (opD y A) := isLowerTri_mul (isUnitri_invUnitri _).1 (isLowerTri_diagonal A)

private theorem opX_lower {m : ℕ} (y : Trunc m GridRing) : IsLowerTri (opX y) :=
  (isUnitri_invUnitri _).1

private theorem takeMatrix_opPhi {n m : ℕ} (hnm : n ≤ m) {y : Trunc m GridRing}
    (hy : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0) (A B : Fin m → GridRing) :
    takeMatrix hnm (opPhi y A B) =
      opPhi (takeSeries hnm y) (fun i => A (i.castLE hnm)) (fun i => B (i.castLE hnm)) := by
  unfold opPhi
  rw [takeMatrix_mul hnm (opD_lower y B), takeMatrix_opD hnm hy]
  congr 1
  change takeMatrix hnm (opX y) + takeMatrix hnm (opD y A) = _
  rw [takeMatrix_opX hnm hy, takeMatrix_opD hnm hy]

private theorem takeMatrix_opPsi {n m : ℕ} (hnm : n ≤ m) {y : Trunc m GridRing}
    (hy : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0) (A B : Fin m → GridRing) :
    takeMatrix hnm (opPsi y A B) =
      opPsi (takeSeries hnm y) (fun i => A (i.castLE hnm)) (fun i => B (i.castLE hnm)) := by
  unfold opPsi
  rw [takeMatrix_mul hnm (isLowerTri_add (opX_lower y) (opD_lower y B)), takeMatrix_opD hnm hy]
  congr 1
  change takeMatrix hnm (opX y) + takeMatrix hnm (opD y B) = _
  rw [takeMatrix_opX hnm hy, takeMatrix_opD hnm hy]

private theorem takeMatrix_comm {n m : ℕ} (hnm : n ≤ m) {M N : GridMatrix m}
    (hM : IsLowerTri M) (hN : IsLowerTri N) :
    takeMatrix hnm (comm M N) = comm (takeMatrix hnm M) (takeMatrix hnm N) := by
  unfold comm
  change takeMatrix hnm (M * N) - takeMatrix hnm (N * M) = _
  rw [takeMatrix_mul hnm hM, takeMatrix_mul hnm hN]

end ShorterPrefix

section ShortenedIdentity

/-- A sample mask is independent of the grid variables. -/
theorem map_sampleMask_fixed {m : ℕ} (φ : GridRing →+* GridRing) (P : Finset ℕ) :
    (fun i => φ (sampleMask m P i)) = sampleMask m P := by
  funext i
  simp only [sampleMask]
  split_ifs <;> simp

/-- A coefficient-ring substitution fixes every integer mask. -/
theorem map_intMask_fixed {m : ℕ} (φ : GridRing →+* GridRing) (A : Fin m → ℤ) :
    (fun i => φ (intMask A i)) = intMask A := by
  funext i
  exact map_intCast φ (A i)

/-- After substitution, the sample quotient carries the source prefix to the target prefix. -/
theorem sampleRatio_mul_mapped_prefixU {m : ℕ} (φ : GridRing →+* GridRing)
    (P Q : Finset ℕ) :
    let y := fun i => φ (gridSeries m i)
    tMul (fun i => φ (negGrid (sampleR m P Q i))) (prefixU y (sampleMask m P)) =
      prefixU y (sampleMask m Q) := by
  intro y
  have hy : ∀ hm : 0 < m, gridSeries m ⟨0, hm⟩ = 0 := fun hm => by simp [gridSeries]
  have hU (S : Finset ℕ) :
      (fun i => φ (negGrid (sampleU m S i))) = prefixU y (sampleMask m S) := by
    change (fun i => φ ((fun j => negGrid (sampleU m S j)) i)) = _
    rw [negGrid_sampleU, map_prefixU φ hy, map_sampleMask_fixed]
  let f := φ.comp negGrid
  have heq := congrArg (fun t : Trunc m GridRing => fun i => f (t i)) (sampleR_mul_sampleU P Q)
  rw [map_tMul_ring] at heq
  change tMul (fun i => φ (negGrid (sampleR m P Q i)))
    (fun i => φ (negGrid (sampleU m P i))) = (fun i => φ (negGrid (sampleU m Q i))) at heq
  rwa [hU P, hU Q] at heq

private theorem map_add_ringMatrix {m : ℕ} (φ : GridRing →+* GridRing) (M N : GridMatrix m) :
    (M + N).map φ = M.map φ + N.map φ := by
  funext i j
  exact map_add φ (M i j) (N i j)

private theorem map_opPhi_intMask {m : ℕ} (φ : GridRing →+* GridRing) {y : Trunc m GridRing}
    (hy : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0) (A B : Fin m → ℤ) :
    (opPhi y (intMask A) (intMask B)).map φ =
      opPhi (fun i => φ (y i)) (intMask A) (intMask B) := by
  simp only [opPhi, Matrix.map_mul, map_add_ringMatrix, map_opD φ hy, map_opX φ hy,
    map_intMask_fixed]

private theorem map_opPsi_intMask {m : ℕ} (φ : GridRing →+* GridRing) {y : Trunc m GridRing}
    (hy : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0) (A B : Fin m → ℤ) :
    (opPsi y (intMask A) (intMask B)).map φ =
      opPsi (fun i => φ (y i)) (intMask A) (intMask B) := by
  simp only [opPsi, Matrix.map_mul, map_add_ringMatrix, map_opD φ hy, map_opX φ hy,
    map_intMask_fixed]

private theorem prefixDiff_same_of_comm_zero {m : ℕ} {y U V R : Trunc m GridRing}
    (A B P Q : Fin m → GridRing)
    (hU : U = prefixU y P) (hV : V = prefixU y Q) (hRU : tMul R U = V)
    (hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV0 : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1)
    (hR0 : ∀ hm : 0 < m, R ⟨0, hm⟩ = 1)
    (hcomm : comm (opPhi y A B - opPsi y A B) (mulMat R) *ᵥ U = 0) :
    prefixDiff y P Q P Q A B = 0 := by
  let M := opPhi y A B
  let N := opPsi y A B
  have heq :
      (mulMat (tInv U 1) * comm M (mulMat R) * mulMat U) *ᵥ tOne =
        (mulMat (tInv U 1) * comm N (mulMat R) * mulMat U) *ᵥ tOne := by
    have hz := congrArg (fun x => mulMat (tInv U 1) *ᵥ x) hcomm
    rw [Matrix.mulVec_zero] at hz
    have hsub : comm (M - N) (mulMat R) = comm M (mulMat R) - comm N (mulMat R) := by
      unfold comm
      rw [Matrix.sub_mul, Matrix.mul_sub]
      abel
    change mulMat (tInv U 1) *ᵥ (comm (M - N) (mulMat R) *ᵥ U) = 0 at hz
    rw [hsub, Matrix.sub_mulVec, Matrix.mulVec_sub, sub_eq_zero] at hz
    simpa only [← Matrix.mulVec_mulVec, mulMat_mulVec, tMul_one] using hz
  rw [prefixSide_eq_mul_ratio M U V R hU0 hV0 hRU,
    prefixSide_eq_mul_ratio N U V R hU0 hV0 hRU, ← sub_eq_zero, ← tMul_sub] at heq
  have hz := congrArg (tMul (tInv R 1)) heq
  rw [← tMul_assoc, tInv_tMul R 1 (fun hm => by rw [hR0 hm, mul_one]), one_tMul] at hz
  have hzero : tMul (tInv R 1) (0 : Trunc m GridRing) = 0 := by
    rw [← mulMat_mulVec, Matrix.mulVec_zero]
  rwa [hzero, hU, hV] at hz

set_option maxHeartbeats 1200000 in
-- The elaborator checks several matrix types before and after coefficient-ring transport.
/-- The prefix identities survive shortening at the independent free step coordinates.
The hypotheses are the original prefix equality, its two common-ratio equations, and
agreement of the source masks off the retained grid. -/
theorem projected_prefixDiff_shortening {m h l : ℕ} {P Q : Finset ℕ}
    (hl : ShorteningWitness m h P Q l) (hmin : ∀ a < l, ¬ ShorteningWitness m h P Q a)
    (hagree : ∀ a < m, ¬ h ∣ a → (a ∈ Q ↔ a ∈ P))
    {A B : Fin m → ℤ} (hA : HasCyclicPeriod m A h) (hB : HasCyclicPeriod m B h)
    (P₁ Q₁ P₂ Q₂ : Finset ℕ)
    (hP₁ : ∀ i < m, ¬ h ∣ i → (i ∈ P ↔ i ∈ P₁))
    (hP₂ : ∀ i < m, ¬ h ∣ i → (i ∈ P ↔ i ∈ P₂))
    (hR₁ : tMul (stepR m P Q) (prefixU (stepY m P) (sampleMask m P₁)) =
      prefixU (stepY m P) (sampleMask m Q₁))
    (hR₂ : tMul (stepR m P Q) (prefixU (stepY m P) (sampleMask m P₂)) =
      prefixU (stepY m P) (sampleMask m Q₂))
    (hpre : prefixDiff (stepY m P) (sampleMask m P₁) (sampleMask m Q₁)
      (sampleMask m P₂) (sampleMask m Q₂) (intMask A) (intMask B) = 0) :
    let n := m - l
    let Ps := shortP m h l P Q
    let Qs := shortQ m l Q
    let y := fun i => zeroRetainedHom h (stepY n Ps i)
    let As := intMask (fun i => A (i.castLE (Nat.sub_le m l)))
    let Bs := intMask (fun i => B (i.castLE (Nat.sub_le m l)))
    prefixDiff y (sampleMask n Ps) (sampleMask n Qs) (sampleMask n Ps)
      (sampleMask n Qs) As Bs = 0 := by
  have hlm : l < m := by obtain ⟨j, hj, hjm, _, _⟩ := hl.2.2; omega
  have hm : 0 < m := hl.1.trans hlm
  have hn : 0 < m - l := by omega
  obtain ⟨lam, hlam, hw, _, _⟩ := exists_retained_monomial_of_witness hl
  have hdl := hw ▸ dvd_stepWeight_of_retPart_eq_self hlam
  let n := m - l
  let hnm : n ≤ m := Nat.sub_le m l
  let Ps := shortP m h l P Q
  let Qs := shortQ m l Q
  let φ := zeroRetainedHom h
  let y := stepY m P
  let yf : Trunc m GridRing := fun i => φ (y i)
  let ys : Trunc n GridRing := fun i => φ (stepY n Ps i)
  let U₁ := prefixU y (sampleMask m P₁)
  let U₂ := prefixU y (sampleMask m P₂)
  let U : Trunc m GridRing := fun i => φ (stepU m P i)
  let R : Trunc m GridRing := fun i => φ (stepRRec Ps Qs i.val)
  let A' := intMask A
  let B' := intMask B
  let Φ := opPhi yf A' B'
  let Ψ := opPsi yf A' B'
  have hy := stepY_zero m P
  have hyf : ∀ hm : 0 < m, yf ⟨0, hm⟩ = 0 := fun hm => by
    change φ (stepY m P ⟨0, hm⟩) = 0
    rw [hy hm, map_zero]
  have hsource (S : Finset ℕ) (hS : ∀ i < m, ¬ h ∣ i → (i ∈ P ↔ i ∈ S)) :
      (fun i => φ (prefixU y (sampleMask m S) i)) = U := by
    rw [map_prefixU φ hy, map_sampleMask_fixed]
    exact (projected_stepU_is_prefix P S hS).symm
  have hU (S : Finset ℕ) (hS : ∀ i < m, ¬ h ∣ i → (i ∈ P ↔ i ∈ S)) :
      (mulMat (prefixU y (sampleMask m S))).map φ = mulMat U := by
    rw [map_mulMat_ring, hsource S hS]
  have hL (S : Finset ℕ) (hS : ∀ i < m, ¬ h ∣ i → (i ∈ P ↔ i ∈ S)) :
      (mulMat (tInv (prefixU y (sampleMask m S)) 1)).map φ = mulMat (tInv U 1) := by
    rw [map_mulMat_ring, map_tInv_ring φ (fun hm => prefixU_zero hy _ (sampleMask_zero S hm)),
      hsource S hS]
  obtain ⟨c, hc, hfirst⟩ := extract_retained_prefix_test hm hagree hl hmin hA hB
    (sampleMask m P₁) (sampleMask m Q₁) (sampleMask m P₂) (sampleMask m Q₂)
    (sampleMask_zero P₁) (sampleMask_zero Q₁) (sampleMask_zero P₂) (sampleMask_zero Q₂) hR₁ hR₂ hpre
  let D := Φ - Ψ
  let T : GridMatrix m := mulMat (fun k : Fin m => if l ≤ k.val then
    C c * R ⟨k.val - l, by omega⟩ else 0)
  have hcol (i : Fin m) :
      (mulMat (tInv U 1) * comm Φ T * mulMat U) i ⟨0, hm⟩ =
        (mulMat (tInv U 1) * comm Ψ T * mulMat U) i ⟨0, hm⟩ := by
    have heq := hfirst i
    rw [hL P₁ hP₁, hL P₂ hP₂, hU P₁ hP₁, hU P₂ hP₂,
      map_opPhi_intMask φ hy, map_opPsi_intMask φ hy] at heq
    exact heq
  have hdiff : comm D T = comm Φ T - comm Ψ T := by
    unfold D comm
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hz : (mulMat (tInv U 1) * comm D T * mulMat U) *ᵥ tOne = 0 := by
    funext i
    rw [mulVec_tOne_apply _ i hm, hdiff, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply,
      hcol i, sub_self, Pi.zero_apply]
  have hLinv : mulMat U * mulMat (tInv U 1) = 1 := by
    refine mulMat_mul_tInv U 1 fun hm' => ?_
    change 1 * φ (stepU m P ⟨0, hm'⟩) = 1
    rw [stepU_zero, map_one, mul_one]
  have hcancel : comm D T *ᵥ U = 0 := by
    have hz' := congrArg (fun v => mulMat U *ᵥ v) hz
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hLinv, Matrix.one_mul, ← Matrix.mulVec_mulVec, mulMat_mulVec, tMul_one] at hz'
    exact hz'
  have hD : Commute D (mulMat (stepDelay m l)) :=
    (opPhi_comm_stepDelay hyf hA hB hdl).sub_left (opPsi_comm_stepDelay hyf hA hB hdl)
  have hshort : takeSeries hnm (comm D (mulMat R) *ᵥ U) = 0 :=
    funext (cancel_delayed_comm hlm c hc D hD R U hcancel)
  have hDlow : IsLowerTri D :=
    isLowerTri_sub (isLowerTri_mul (opD_lower yf B') (isLowerTri_add (opX_lower yf)
      (opD_lower yf A'))) (isLowerTri_mul (isLowerTri_add (opX_lower yf)
      (opD_lower yf B')) (opD_lower yf A'))
  have hys : takeSeries hnm yf = ys := takeSeries_projected_stepY hn P Q
  have hUs : takeSeries hnm U = prefixU ys (sampleMask n Ps) := by
    change takeSeries hnm (fun i => φ (stepU m P i)) = _
    rw [takeSeries_projected_stepU P Q]
    exact projected_stepU_is_prefix Ps Ps (fun _ _ _ => Iff.rfl)
  have htakeD : takeMatrix hnm D =
      opPhi ys (fun i => A' (i.castLE hnm)) (fun i => B' (i.castLE hnm)) -
        opPsi ys (fun i => A' (i.castLE hnm)) (fun i => B' (i.castLE hnm)) := by
    change takeMatrix hnm Φ - takeMatrix hnm Ψ = _
    rw [takeMatrix_opPhi hnm hyf, takeMatrix_opPsi hnm hyf, hys]
  have hcommLow : IsLowerTri (comm D (mulMat R)) :=
    isLowerTri_sub (isLowerTri_mul hDlow (isLowerTri_mulMat R))
      (isLowerTri_mul (isLowerTri_mulMat R) hDlow)
  rw [takeSeries_matrix_mulVec hn hnm hcommLow U, takeMatrix_comm hnm hDlow (isLowerTri_mulMat R),
    htakeD, takeMatrix_mulMat, hUs] at hshort
  have hyr : (fun i => (φ.comp (stepEval n Ps)) (gridSeries n i)) = ys := by
    change (fun i => φ ((fun j => stepEval n Ps (gridSeries n j)) i)) = _
    rw [stepEval_gridSeries]
  have hratio := sampleRatio_mul_mapped_prefixU (m := n) (φ.comp (stepEval n Ps)) Ps Qs
  dsimp only at hratio
  rw [hyr] at hratio
  change tMul (fun i => φ ((fun j => stepEval n Ps
    (negGrid (sampleR n Ps Qs j))) i)) (prefixU ys (sampleMask n Ps)) =
      prefixU ys (sampleMask n Qs) at hratio
  rw [stepEval_negGrid_sampleR] at hratio
  have hRs : takeSeries hnm R = fun i : Fin n => φ (stepR n Ps Qs i) := rfl
  rw [hRs] at hshort
  change prefixDiff ys (sampleMask n Ps) (sampleMask n Qs) (sampleMask n Ps) (sampleMask n Qs)
    (fun i => A' (i.castLE hnm)) (fun i => B' (i.castLE hnm)) = 0
  have hy0 : ∀ hm : 0 < n, ys ⟨0, hm⟩ = 0 := fun hm => by
    change φ (stepY n Ps ⟨0, hm⟩) = 0
    rw [stepY_zero, map_zero]
  exact prefixDiff_same_of_comm_zero _ _ _ _ rfl rfl hratio
    (fun hm => prefixU_zero hy0 _ (sampleMask_zero Ps hm))
    (fun hm => prefixU_zero hy0 _ (sampleMask_zero Qs hm))
    (fun hm => by rw [stepR_zero n Ps Qs hm, map_one]) hshort

end ShortenedIdentity

section RecoveringCoefficients

private theorem map_gridSeries_freeStepSubst (m h : ℕ) (P : Finset ℕ) :
    (fun i => MvPolynomial.eval₂Hom C (freeStepSubst m h P) (gridSeries m i)) =
      fun i => zeroRetainedHom h (stepY m P i) := by
  funext i
  by_cases hi : i.val = 0
  · have hm : 0 < m := Nat.zero_le i.val |>.trans_lt i.isLt
    have he : i = ⟨0, hm⟩ := Fin.ext hi
    subst i
    simp [gridSeries, stepY_zero m P hm]
  · simp [gridSeries, hi, freeStepSubst, i.isLt]

private theorem prefixDiff_zero_series {m : ℕ} (P Q : Finset ℕ) (A B : Fin m → GridRing) :
    prefixDiff 0 (sampleMask m P) (sampleMask m Q) (sampleMask m P) (sampleMask m Q) A B = 0 := by
  have hU (S : Finset ℕ) : prefixU 0 (sampleMask m S) = tOne := by
    symm
    refine prefixU_unique_boundary S (fun _ => rfl) (fun hm => by simp [tOne]) ?_ ?_
    · intro i hi _
      simp [tOne, hi.ne']
    · intro i hi _
      simp [sub_zero, one_tMul, tOne, hi.ne']
  simp [prefixDiff, hU]

/-- The two prefix comparisons agree in degree zero for identical sample masks. -/
theorem constantCoeff_prefixDiff_same {m : ℕ} (P Q : Finset ℕ) (A B : Fin m → ℤ)
    (r : Fin m) :
    MvPolynomial.constantCoeff
      (prefixDiff (gridSeries m) (sampleMask m P) (sampleMask m Q)
        (sampleMask m P) (sampleMask m Q) (intMask A) (intMask B) r) = 0 := by
  let φ : GridRing →+* GridRing := C.comp MvPolynomial.constantCoeff
  have hgrid : (fun i => φ (gridSeries m i)) = 0 := by
    funext i
    simp only [gridSeries]
    split_ifs <;> simp [φ]
  have he := map_prefixDiff φ (y := gridSeries m) (fun hm => by simp [gridSeries])
    (sampleMask_zero P) (sampleMask_zero Q) (sampleMask_zero P) (sampleMask_zero Q)
    (A := intMask A) (B := intMask B)
  rw [hgrid, map_intMask_fixed, map_intMask_fixed, map_sampleMask_fixed, map_sampleMask_fixed,
    prefixDiff_zero_series] at he
  exact MvPolynomial.C_eq_zero.mp (congrFun he r)

/-- Having proved vanishing below degree `d`, the specialized short prefix test detects
degree-`d` coefficients involving only free indices, including repeated indices. -/
theorem short_prefix_free_coeff {m h d : ℕ} (P Q : Finset ℕ) (A B : Fin m → ℤ)
    (hpre : prefixDiff (fun i => zeroRetainedHom h (stepY m P i)) (sampleMask m P)
      (sampleMask m Q) (sampleMask m P) (sampleMask m Q) (intMask A) (intMask B) = 0)
    (r : Fin m) (μ : ℕ →₀ ℕ) (hdeg : μ.degree = d) (hfree : ∀ j ∈ μ.support, ¬ h ∣ j)
    (hlower : DegreeAtLeast d (prefixDiff (gridSeries m) (sampleMask m P) (sampleMask m Q)
      (sampleMask m P) (sampleMask m Q) (intMask A) (intMask B) r)) :
    (prefixDiff (gridSeries m) (sampleMask m P) (sampleMask m Q)
      (sampleMask m P) (sampleMask m Q) (intMask A) (intMask B) r).coeff μ = 0 := by
  let φ : GridRing →+* GridRing := MvPolynomial.eval₂Hom C (freeStepSubst m h P)
  have he := map_prefixDiff φ (y := gridSeries m) (fun hm => by simp [gridSeries])
    (sampleMask_zero P) (sampleMask_zero Q) (sampleMask_zero P) (sampleMask_zero Q)
    (A := intMask A) (B := intMask B)
  rw [show (fun i => φ (gridSeries m i)) = _ from map_gridSeries_freeStepSubst m h P,
    map_intMask_fixed, map_intMask_fixed, map_sampleMask_fixed, map_sampleMask_fixed, hpre] at he
  refine coeff_zero_of_eval₂Hom_step (freeStepSubst_linear m h P) hlower (congrFun he r)
    hdeg fun j hj => ?_
  by_cases hjm : j < m <;> by_cases hp : j ∈ P <;> simp [stepSign, hjm, hp, hfree j hj]

end RecoveringCoefficients

end SkewRibbonTensor.FirstColumn
