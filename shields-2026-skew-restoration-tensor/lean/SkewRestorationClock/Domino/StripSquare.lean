/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/StripSquare.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.PivotAlgebra
import SkewRestorationClock.Domino.StripFamily

/-!
# The strip projection at `t = 0`: image, kernel and pivots

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "These last spaces are `M_{1/u} 𝕂^{C₁}` and `M_{1/v} 𝕂^{Ī₁}` in
positive coordinates."

`constM M` is the `t = 0` matrix of a matrix over `K⟦t⟧`.  For a strip with padded inverse `L` for
the selections `(C, I)`, the matrix `A = constM (cycProj L H û)` is `Tu * L₀ * V`, with `Tu`, `V`
lower triangular Toeplitz matrices with nonzero diagonal.  `pivots_range_strip`,
`pivots_ker_strip`: the pivot set of the image of `A` is `C` and that of its kernel is the
complement of `I`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix

variable {p : ℕ}

/-- The `t = 0` matrix. -/
noncomputable def constM {K : Type*} [Field K] (M : Matrix (Fin p) (Fin p) (PowerSeries K)) :
    Matrix (Fin p) (Fin p) K :=
  M.map (PowerSeries.constantCoeff (R := K))

theorem constM_mul {K : Type*} [Field K] (M N : Matrix (Fin p) (Fin p) (PowerSeries K)) :
    constM (M * N) = constM M * constM N :=
  map_mul (RingHom.mapMatrix (PowerSeries.constantCoeff (R := K))) M N

theorem constM_phaseMat {K : Type*} [Field K] (g : PowerSeries K) (j i : Fin p) :
    constM (phaseMat p g) j i = if (i : ℕ) ≤ (j : ℕ) then coeff ((j : ℕ) - i) g else 0 := by
  have := coeff_phaseMat (p := p) g j i 0
  simp only [constM, Matrix.map_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, this]
  simp

theorem isLower_constM_phaseMat {K : Type*} [Field K] (g : PowerSeries K) :
    IsLower (constM (phaseMat p g)) := fun i j hij => by
  rw [constM_phaseMat, if_neg (by have := Fin.lt_def.mp hij; omega)]

theorem constM_phaseMat_diag {K : Type*} [Field K] (g : PowerSeries K) (i : Fin p) :
    constM (phaseMat p g) i i = constantCoeff g := by
  rw [constM_phaseMat, if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]

/-- The padded inverse property passes to the `t = 0` matrices. -/
theorem IsPaddedInverse.constM {K : Type*} [Field K] {M L : Matrix (Fin p) (Fin p) (PowerSeries K)}
    {C I : Finset (Fin p)} (h : IsPaddedInverse M L C I) :
    IsPaddedInverse (SkewRestorationClock.Domino.constM M) (SkewRestorationClock.Domino.constM L)
      C I := by
  refine ⟨fun c hc i => ?_, fun c i hi => ?_, fun c hc c' hc' => ?_, fun i hi i' hi' => ?_⟩
  · simp [SkewRestorationClock.Domino.constM, h.row_eq_zero c hc i]
  · simp [SkewRestorationClock.Domino.constM, h.col_eq_zero c i hi]
  · have := congrArg (PowerSeries.constantCoeff (R := K)) (h.left c hc c' hc')
    simp only [map_sum, map_mul] at this
    simpa [SkewRestorationClock.Domino.constM, apply_ite] using this
  · have := congrArg (PowerSeries.constantCoeff (R := K)) (h.right i hi i' hi')
    simp only [map_sum, map_mul] at this
    simpa [SkewRestorationClock.Domino.constM, apply_ite] using this

variable {K : Type*} [Field K]

theorem isLower_mul {A B : Matrix (Fin p) (Fin p) K} (hA : IsLower A) (hB : IsLower B) :
    IsLower (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : i < k
  · rw [hA i k hk, zero_mul]
  · have : k < j := lt_of_le_of_lt (not_lt.mp hk) hij
    rw [hB k j this, mul_zero]

theorem mul_diag_lower {A B : Matrix (Fin p) (Fin p) K} (hA : IsLower A) (hB : IsLower B)
    (i : Fin p) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hB k i h, mul_zero]
    · rw [hA i k h, zero_mul]
  · simp

theorem isUnit_of_lower {V : Matrix (Fin p) (Fin p) K} (hV : IsLower V) (hd : ∀ i, V i i ≠ 0) :
    IsUnit V := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have : V.BlockTriangular OrderDual.toDual := fun i j hij => hV i j hij
  rw [Matrix.det_of_lowerTriangular V this]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)

theorem mulVec_ne_zero_of_lower {V : Matrix (Fin p) (Fin p) K} (hV : IsLower V)
    (hd : ∀ i, V i i ≠ 0) {x : Fin p → K} (hx : x ≠ 0) : V *ᵥ x ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_pivot hx
  intro h
  have := (hj.lower_mulVec hV hd).2
  exact this (by simp [h])

theorem LM_mulVec {M0 L0 : Matrix (Fin p) (Fin p) K} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse M0 L0 C I) {w : Fin p → K} (hw : ∀ c, c ∉ C → w c = 0) :
    L0 *ᵥ (M0 *ᵥ w) = w := by
  classical
  funext c'
  rw [Matrix.mulVec_mulVec]
  simp only [mulVec, dotProduct]
  by_cases hc' : c' ∈ C
  · rw [Finset.sum_eq_single c']
    · rw [hL.mul_apply_left, hL.left c' hc' c' hc', if_pos rfl, one_mul]
    · intro c _ hc
      by_cases hcC : c ∈ C
      · rw [hL.mul_apply_left, hL.left c' hc' c hcC, if_neg (fun h => hc h.symm), zero_mul]
      · rw [hw c hcC, mul_zero]
    · simp
  · rw [hw c' hc']
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hL.mul_apply_left]
    rw [Finset.sum_eq_zero fun i _ => by rw [hL.row_eq_zero c' hc' i, zero_mul], zero_mul]

theorem ML_kernel {M0 L0 : Matrix (Fin p) (Fin p) K} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse M0 L0 C I) {x : Fin p → K} (hx : L0 *ᵥ x = 0) :
    ∀ i ∈ I, x i = 0 := by
  classical
  intro i hi
  have h1 : M0 *ᵥ (L0 *ᵥ x) = 0 := by rw [hx, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec] at h1
  have h2 := congrFun h1 i
  simp only [mulVec, dotProduct, Pi.zero_apply] at h2
  rw [Finset.sum_eq_single i] at h2
  · rw [hL.mul_apply_right, hL.right i hi i hi, if_pos rfl, one_mul] at h2
    exact h2
  · intro i' _ hi'
    by_cases hI : i' ∈ I
    · rw [hL.mul_apply_right, hL.right i hi i' hI, if_neg (Ne.symm hi'), zero_mul]
    · rw [hL.mul_apply_right, Finset.sum_eq_zero fun c _ => by
        rw [hL.col_eq_zero c i' hI, mul_zero], zero_mul]
  · simp

/-- **The pivots of the image and kernel of a strip projection at `t = 0`.** -/
theorem pivots_proj {Tu V M0 L0 : Matrix (Fin p) (Fin p) K} {C I : Finset (Fin p)}
    (hTu : IsLower Tu) (hdTu : ∀ i, Tu i i ≠ 0) (hV : IsLower V) (hdV : ∀ i, V i i ≠ 0)
    (hL : IsPaddedInverse M0 L0 C I) :
    pivots (LinearMap.range (Matrix.toLin' (Tu * L0 * V))) = (↑C : Set (Fin p)) ∧
      pivots (LinearMap.ker (Matrix.toLin' (Tu * L0 * V))) = (↑I : Set (Fin p))ᶜ := by
  classical
  obtain ⟨V', hV1, hV2⟩ := exists_inv_of_isUnit (isUnit_of_lower hV hdV)
  constructor
  · have hr : LinearMap.range (Matrix.toLin' (Tu * L0 * V)) =
        imageOf Tu (coordSpace (K := K) (↑C : Set (Fin p))) := by
      ext y
      simp only [imageOf, Submodule.mem_map, LinearMap.mem_range, toLin'_apply]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨L0 *ᵥ (V *ᵥ x), fun c hc => ?_, ?_⟩
        · simp only [mulVec, dotProduct]
          exact Finset.sum_eq_zero fun i _ => by
            rw [hL.row_eq_zero c (by simpa using hc) i, zero_mul]
        · simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      · rintro ⟨w, hw, rfl⟩
        refine ⟨V' *ᵥ (M0 *ᵥ w), ?_⟩
        have h1 : L0 *ᵥ (M0 *ᵥ w) = w := LM_mulVec hL (fun c hc => hw c (by simpa using hc))
        have h2 : V *ᵥ (V' *ᵥ (M0 *ᵥ w)) = M0 *ᵥ w := by
          rw [Matrix.mulVec_mulVec, hV1, Matrix.one_mulVec]
        calc (Tu * L0 * V) *ᵥ (V' *ᵥ (M0 *ᵥ w))
            = Tu *ᵥ (L0 *ᵥ (V *ᵥ (V' *ᵥ (M0 *ᵥ w)))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = Tu *ᵥ w := by rw [h2, h1]
    rw [hr, pivots_imageOf_lower hTu hdTu, pivots_coord]
  · ext j
    simp only [pivots, Set.mem_setOf_eq, LinearMap.mem_ker, toLin'_apply, Set.mem_compl_iff,
      Finset.mem_coe]
    constructor
    · rintro ⟨x, hx, hp⟩ hjI
      have hx0 : x ≠ 0 := by
        rintro rfl; exact hp.2 rfl
      have h1 : Tu *ᵥ (L0 *ᵥ (V *ᵥ x)) = 0 := by
        simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hx
      have h2 : L0 *ᵥ (V *ᵥ x) = 0 := by
        by_contra hne
        exact mulVec_ne_zero_of_lower hTu hdTu hne h1
      have h3 := ML_kernel hL h2 j hjI
      exact (hp.lower_mulVec hV hdV).2 h3
    · intro hjI
      refine ⟨V' *ᵥ Pi.single j 1, ?_, ?_⟩
      · have : L0 *ᵥ Pi.single j (1 : K) = 0 := by
          funext c
          simp only [mulVec, dotProduct, Pi.zero_apply]
          rw [Finset.sum_eq_zero fun i _ => ?_]
          by_cases hij : i = j
          · subst hij; rw [hL.col_eq_zero c i hjI, zero_mul]
          · simp [Pi.single_apply, hij]
        calc (Tu * L0 * V) *ᵥ (V' *ᵥ Pi.single j 1)
            = Tu *ᵥ (L0 *ᵥ (V *ᵥ (V' *ᵥ Pi.single j 1))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by
              have hVV : V *ᵥ (V' *ᵥ (Pi.single j (1 : K) : Fin p → K)) = Pi.single j 1 := by
                rw [Matrix.mulVec_mulVec, hV1, Matrix.one_mulVec]
              rw [hVV, this, Matrix.mulVec_zero]
      · have hp : HasPivot (Pi.single j (1 : K) : Fin p → K) j := by
          refine ⟨fun i hi => by simp [Pi.single_apply, ne_of_lt hi], ?_⟩
          rw [Pi.single_eq_same]; exact one_ne_zero
        have hx0 : V' *ᵥ (Pi.single j (1 : K)) ≠ 0 := by
          intro h
          have : V *ᵥ (V' *ᵥ Pi.single j (1 : K)) = 0 := by rw [h, Matrix.mulVec_zero]
          rw [Matrix.mulVec_mulVec, hV1, Matrix.one_mulVec] at this
          exact hp.2 (by rw [this]; rfl)
        obtain ⟨j', hj'⟩ := exists_pivot hx0
        have hv := hj'.lower_mulVec hV hdV
        rw [Matrix.mulVec_mulVec, hV1, Matrix.one_mulVec] at hv
        exact (hv.unique hp) ▸ hj'

end SkewRestorationClock.Domino
