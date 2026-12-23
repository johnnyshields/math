/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TailHorizon
import SkewRestorationBash.Exit.CutForestSets

/-!
# Recognition of the flags of a weak proper forest from its lower coframe

For a weak proper forest `(I, C)` (strictly decreasing lists, `C_i ≤ I_i`, positive columns) the
lower coframe `G = srcR I C` satisfies the exact tests

  `[z^u] G ≠ 0  ⇔  u ∈ C`   (`srcR_coeff_ne_zero_iff`),
  `[z^u] 𝓗 G = 0  ⇔  u ∈ I`, `u > 0`   (`rowCoeff_srcR_eq_zero_iff`),

so the whole weak coframe recovers both positioned lists, including disconnected components and
units.  The coefficient at a column is minus the solve `u_j = (A⁻¹ b)_j`, which by Cramer's rule is
the determinant of the forest with column `C_j` replaced by `0` over `det A`; that determinant is
nonzero because the replaced forest is still weakly feasible.  The coefficient of `𝓗 G` at `u` is
the bordered Schur complement, nonzero when the bordered forest, with the new row `u` and a new
column `0`, is weakly feasible.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewRibbonPeriod SkewRibbonPeriod.Response SkewGluing Polynomial

/-- Two injective lists with the same set of values differ by a permutation of the indices. -/
theorem exists_perm_of_image_eq {m : ℕ} {f g : Fin m → ℤ} (hf : Function.Injective f)
    (h : Finset.univ.image f = Finset.univ.image g) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, f i = g (σ i) := by
  classical
  have hmem : ∀ i, ∃ k, g k = f i := fun i => by
    have : f i ∈ Finset.univ.image g := h ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp this
    exact ⟨k, hk⟩
  choose σ' hσ' using hmem
  have hinj : Function.Injective σ' := fun i i' e => hf (by rw [← hσ' i, ← hσ' i', e])
  exact ⟨Equiv.ofBijective σ' (Finite.injective_iff_bijective.mp hinj), fun i => (hσ' i).symm⟩

/-- **A Jacobi–Trudi determinant with injective lists and nonnegative Hall height is nonzero.**
The lists need not be sorted: the sorted forest with the same sets is nonzero, and the two
determinants differ by the signs of the sorting permutations. -/
theorem jt_det_ne_zero_of_height {m : ℕ} (ρ γ : Fin m → ℤ) (hρ : Function.Injective ρ)
    (hγ : Function.Injective γ) (hγ0 : ∀ j, 0 ≤ γ j)
    (hh : ∀ x : ℤ, (Finset.univ.filter fun i => ρ i ≤ x).card ≤
      (Finset.univ.filter fun j => γ j ≤ x).card) :
    (jtMatrix ρ γ).det ≠ 0 := by
  classical
  have hρ1 : Function.Injective fun i => ρ i + 1 := fun a b e => hρ (by simpa using e)
  have hγ1 : Function.Injective fun j => γ j + 1 := fun a b e => hγ (by simpa using e)
  have hfilt (f : Fin m → ℤ) (hf : Function.Injective f) (x : ℤ) :
      ((Finset.univ.image f).filter (· ≤ x)).card = (Finset.univ.filter fun i => f i ≤ x).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hf]
  obtain ⟨G, hGR, hGC⟩ := exists_properForest_of_sets (R := Finset.univ.image fun i => ρ i + 1)
    (C := Finset.univ.image fun j => γ j + 1) (n := m)
    (by rw [Finset.card_image_of_injective _ hρ1]; simp)
    (by rw [Finset.card_image_of_injective _ hγ1]; simp)
    (fun c hc => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc
      have := hγ0 j
      omega)
    (fun x => by
      unfold forestHeight
      rw [hfilt _ hρ1, hfilt _ hγ1]
      have := hh (x - 1)
      have e1 : (Finset.univ.filter fun i => ρ i + 1 ≤ x) =
          Finset.univ.filter fun i => ρ i ≤ x - 1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor <;> intro h <;> omega
      have e2 : (Finset.univ.filter fun j => γ j + 1 ≤ x) =
          Finset.univ.filter fun j => γ j ≤ x - 1 := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor <;> intro h <;> omega
      rw [e1, e2]
      omega)
  have hGdet : (jtMatrix G.I G.C).det ≠ 0 := jt_det_ne_zero G.hI G.hC G.hle
  obtain ⟨σR, hσR⟩ := exists_perm_of_image_eq (g := G.I) hρ1
    (by rw [← hGR]; rfl)
  obtain ⟨σC, hσC⟩ := exists_perm_of_image_eq (g := G.C) hγ1
    (by rw [← hGC]; rfl)
  have e : jtMatrix ρ γ = ((jtMatrix G.I G.C).submatrix σR id).submatrix id σC := by
    ext i j
    simp only [jtMatrix, Matrix.of_apply, Matrix.submatrix_apply, id]
    have h1 : ρ i + 1 = G.I (σR i) := hσR i
    have h2 : γ j + 1 = G.C (σC j) := hσC j
    rw [show ρ i - γ j = G.I (σR i) - G.C (σC j) by omega]
  rw [e, Matrix.det_permute', Matrix.det_permute]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ hGdet)
  · exact Int.cast_ne_zero.mpr (Units.ne_zero _)
  · exact Int.cast_ne_zero.mpr (Units.ne_zero _)


section Weak

variable {n : ℕ} {I C : Fin n → ℤ}

/-- Cramer's rule for the solve `u = A⁻¹ b`. -/
theorem srcU_mul_det (hκ : (jtMatrix I C).det ≠ 0) (j : Fin n) :
    (srcMat I C).det * srcU I C j = ((srcMat I C).updateCol j (srcB I)).det := by
  have hM := srcMat_unit I C hκ
  have hAu : srcMat I C *ᵥ srcU I C = srcB I := by
    unfold srcU
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  rw [← Matrix.cramer_apply, ← hAu, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp

theorem updateCol_srcMat (j : Fin n) :
    (srcMat I C).updateCol j (srcB I) = (jtMatrix I (Function.update C j 0)).map iota := by
  ext i c
  by_cases hc : c = j
  · subst hc
    simp [srcB, jtMatrix, Matrix.updateCol_self]
  · simp [Matrix.updateCol_ne hc, srcMat, jtMatrix, Function.update_of_ne hc]

/-- **Every solve entry of a weak proper forest is nonzero**: replacing a column by `0` leaves a
weakly feasible forest. -/
theorem srcU_ne_zero (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) (j : Fin n) : srcU I C j ≠ 0 := by
  classical
  have hκ := jt_det_ne_zero hI hC hle
  have hjt : (jtMatrix I (Function.update C j 0)).det ≠ 0 := by
    refine jt_det_ne_zero_of_height I (Function.update C j 0) hI.injective ?_ ?_ ?_
    · intro a b hab
      by_cases ha : a = j <;> by_cases hb : b = j
      · rw [ha, hb]
      · simp only [ha, hb, Function.update_self, ne_eq, not_false_eq_true,
          Function.update_of_ne] at hab
        exact absurd hab.symm (hpos b).ne'
      · simp only [ha, hb, Function.update_self, ne_eq, not_false_eq_true,
          Function.update_of_ne] at hab
        exact absurd hab (hpos a).ne'
      · simp only [ha, hb, ne_eq, not_false_eq_true, Function.update_of_ne] at hab
        exact hC.injective hab
    · intro k
      by_cases hk : k = j
      · subst hk; simp
      · simp [Function.update_of_ne hk, (hpos k).le]
    · intro x
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases hij : i = j
      · subst hij; simp only [Function.update_self]
        have := hle i
        have := hpos i
        omega
      · rw [Function.update_of_ne hij]
        exact (hle i).trans hi
  have h1 := srcU_mul_det (I := I) (C := C) hκ j
  rw [updateCol_srcMat] at h1
  have h2 : ((jtMatrix I (Function.update C j 0)).map iota).det ≠ 0 := by
    change (iota.mapMatrix (jtMatrix I (Function.update C j 0))).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr hjt
  rw [← h1] at h2
  exact right_ne_zero_of_mul h2

/-- **`hi:recognition`, columns.**  For `u > 0`, the coefficient of the lower coframe of a weak
proper forest at `z^u` is nonzero exactly when `u` is a column. -/
theorem srcR_coeff_ne_zero_iff (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) {u : ℕ} (hu : 0 < u) :
    (srcR I C).coeff u ≠ 0 ↔ ∃ j, C j = u := by
  constructor
  · intro h
    by_contra hno
    push_neg at hno
    apply h
    unfold srcR
    rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_one, if_neg hu.ne',
      Finset.sum_eq_zero, sub_zero]
    intro j _
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg, mul_zero]
    intro hje
    apply hno j
    have := hpos j
    omega
  · rintro ⟨j, hj⟩
    have e := srcR_coeff_col I C hC.injective hpos j
    have hu' : (C j).toNat = u := by omega
    rw [hu'] at e
    rw [e]
    exact neg_ne_zero.mpr (srcU_ne_zero hI hC hle hpos j)


/-- The coefficient of `𝓗(z) G(z)` at `z^u`, where `𝓗(z) = ∑ h_k z^k`. -/
noncomputable def rowCoeff (G : Polynomial LamK) (u : ℕ) : LamK :=
  ∑ k ∈ Finset.range (u + 1), iota (hh ((u : ℤ) - k)) * G.coeff k

/-- The row test of a lower coframe is the bordered Schur complement. -/
theorem rowCoeff_srcR (hpos : ∀ j, 0 < C j) (u : ℕ) :
    rowCoeff (srcR I C) u =
      iota (hh (u : ℤ)) - ∑ j, srcU I C j * iota (hh ((u : ℤ) - C j)) := by
  classical
  unfold rowCoeff srcR
  have hco : ∀ k : ℕ, (1 - ∑ j, Polynomial.C (srcU I C j) * Polynomial.X ^ (C j).toNat :
      Polynomial LamK).coeff k =
      (if k = 0 then 1 else 0) - ∑ j, srcU I C j * (if k = (C j).toNat then 1 else 0) := by
    intro k
    rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_one]
    congr 1
    simp [eq_comm]
  simp only [hco, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 : (0 : ℤ) ≤ C j := (hpos j).le
    by_cases hj : (C j).toNat < u + 1
    · rw [Finset.sum_eq_single (C j).toNat]
      · simp only [ite_true, mul_one]
        rw [show ((u : ℤ) - ((C j).toNat : ℕ)) = (u : ℤ) - C j by omega]
        ring
      · intro b _ hb
        simp [hb]
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    · rw [Finset.sum_eq_zero]
      · rw [hh_of_neg (by omega)]
        simp
      · intro b hb
        have := Finset.mem_range.mp hb
        have : b ≠ (C j).toNat := by omega
        simp [this]

/-- **`hi:recognition`, rows, one direction:** at a row of the forest the test vanishes. -/
theorem rowCoeff_srcR_eq_zero_of_mem (hle : ∀ i, C i ≤ I i) (hκ : (jtMatrix I C).det ≠ 0)
    (hpos : ∀ j, 0 < C j) (i : Fin n) : rowCoeff (srcR I C) (I i).toNat = 0 := by
  have hM := srcMat_unit I C hκ
  have hAu : srcMat I C *ᵥ srcU I C = srcB I := by
    unfold srcU
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  rw [rowCoeff_srcR hpos]
  have h1 := congrFun hAu i
  simp only [Matrix.mulVec, dotProduct, srcMat, jtMatrix, Matrix.map_apply, Matrix.of_apply,
    srcB] at h1
  have hI0 : (((I i).toNat : ℕ) : ℤ) = I i := by
    have := hle i
    have := hpos i
    omega
  rw [hI0]
  have : ∑ j, srcU I C j * iota (hh (I i - C j)) = iota (hh (I i)) := by
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [this, sub_self]


/-- Bordering a forest by a row `u` and a column `0` keeps its Hall height nonnegative. -/
theorem card_filter_snoc {n : ℕ} (f : Fin n → ℤ) (a x : ℤ) :
    (Finset.univ.filter fun y : Fin (n + 1) => (Fin.snoc (α := fun _ => ℤ) f a) y ≤ x).card =
      (Finset.univ.filter fun i => f i ≤ x).card + (if a ≤ x then 1 else 0) := by
  simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- **`hi:recognition`, rows, other direction.**  For `u > 0` that is not a row of the forest the
test does not vanish: the bordered forest, with the new row `u` and the new column `0`, is weakly
feasible, so its determinant is nonzero, and it vanishes when the test does. -/
theorem rowCoeff_srcR_ne_zero_of_not_mem (hI : StrictAnti I) (hC : StrictAnti C)
    (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j) {u : ℕ} (hu : 0 < u) (hnot : ∀ i, I i ≠ u) :
    rowCoeff (srcR I C) u ≠ 0 := by
  classical
  rw [rowCoeff_srcR hpos]
  intro h0
  have hκ := jt_det_ne_zero hI hC hle
  have hM := srcMat_unit I C hκ
  have hAu : srcMat I C *ᵥ srcU I C = srcB I := by
    unfold srcU
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  let ρ : Fin (n + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) I (u : ℤ)
  let γ : Fin (n + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) C 0
  have hρ : Function.Injective ρ := by
    intro a b hab
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    · rfl
    · simp only [ρ, Fin.snoc_castSucc, Fin.snoc_last] at hab
      exact absurd hab.symm (hnot _)
    · simp only [ρ, Fin.snoc_castSucc, Fin.snoc_last] at hab
      exact absurd hab (hnot _)
    · simp only [ρ, Fin.snoc_castSucc] at hab
      rw [hI.injective hab]
  have hγ : Function.Injective γ := by
    intro a b hab
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    · rfl
    · simp only [γ, Fin.snoc_castSucc, Fin.snoc_last] at hab
      exact absurd hab.symm (hpos _).ne'
    · simp only [γ, Fin.snoc_castSucc, Fin.snoc_last] at hab
      exact absurd hab (hpos _).ne'
    · simp only [γ, Fin.snoc_castSucc] at hab
      rw [hC.injective hab]
  have hγ0 : ∀ y, 0 ≤ γ y := by
    intro y
    induction y using Fin.lastCases
    · simp [γ]
    · simp only [γ, Fin.snoc_castSucc]; exact (hpos _).le
  have hjt : (jtMatrix ρ γ).det ≠ 0 := by
    refine jt_det_ne_zero_of_height ρ γ hρ hγ hγ0 fun x => ?_
    have hmain : (Finset.univ.filter fun i => I i ≤ x).card ≤
        (Finset.univ.filter fun j => C j ≤ x).card :=
      Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (hle i).trans hi
    simp only [ρ, γ]
    rw [card_filter_snoc, card_filter_snoc]
    split_ifs <;> omega
  have hdet : ((jtMatrix ρ γ).map iota).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨Fin.snoc (α := fun _ => LamK) (srcU I C) (-1), ?_, ?_⟩
    · intro hv
      have := congrFun hv (Fin.last n)
      simp at this
    · funext x
      induction x using Fin.lastCases with
      | last =>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.map_apply, jtMatrix,
          Matrix.of_apply, ρ, γ, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply]
        have : ∑ j, iota (hh ((u : ℤ) - C j)) * srcU I C j =
            ∑ j, srcU I C j * iota (hh ((u : ℤ) - C j)) :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [this, sub_zero]
        linear_combination (-1 : LamK) * h0
      | cast i =>
        have h1 := congrFun hAu i
        simp only [Matrix.mulVec, dotProduct, srcMat, jtMatrix, Matrix.map_apply,
          Matrix.of_apply, srcB] at h1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.map_apply, jtMatrix,
          Matrix.of_apply, ρ, γ, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, sub_zero]
        linear_combination h1
  have : iota (jtMatrix ρ γ).det = 0 := by
    rw [← hdet]
    exact (RingHom.map_det iota (jtMatrix ρ γ))
  exact hjt ((map_eq_zero_iff _ (IsFractionRing.injective Lambda LamK)).mp this)

/-- **`hi:recognition`, rows.**  For `u > 0`, the test `[z^u] 𝓗 G = 0` holds exactly when `u` is a
row of the forest. -/
theorem rowCoeff_srcR_eq_zero_iff (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) {u : ℕ} (hu : 0 < u) :
    rowCoeff (srcR I C) u = 0 ↔ ∃ i, I i = u := by
  constructor
  · intro h
    by_contra hno
    push_neg at hno
    exact rowCoeff_srcR_ne_zero_of_not_mem hI hC hle hpos hu hno h
  · rintro ⟨i, hi⟩
    have := rowCoeff_srcR_eq_zero_of_mem hle (jt_det_ne_zero hI hC hle) hpos i
    rwa [show (I i).toNat = u by omega] at this

end Weak

end SkewRestorationBash
