/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TerminalAdmissionCore
import SkewRestorationBash.Exit.ReflectionKit
import SkewRestorationBash.Exit.TerminalConverse

/-!
# The native weighted-skew identity and the algebra of native propagation

**The skew identity** (`a19initial:native-skew`).  The reflection `ψ = refl (G C)` of the two
native caps sends `G⁻¹ P G` to `C⁻¹ P^† C` (`refl_conj`).  If the two native minor boards are
literal reflections, `Pp = Pm^†`, then `ψ(L₀) = R₀` and `ψ(R₀) = L₀`, so `ψ(D₀) = -D₀`, which is
`D₀^† H = -H D₀` (`native_skew_of_reflection`).  The half-turn of a board inverse is the board
inverse of the half-turned board, for every raw matrix fixed by the reversed transpose, and in
particular the Toeplitz raw matrix (`isBoardInverse_halfTurn`), so the literal reflection of the two
native boards is a property of the boards, not an extra hypothesis, once their lists are
half-turns of each other.

**Native propagation** (`a19allocation:native-propagation`).  From the remainder identity
`2 X R_a = -δ K ρ_a E` the three cases are algebraic: `e' + f' ≠ 0` fixes `X = -K E/(2 q)`;
`e' + f' = 0` forces `K = 0` and `X = u ρ`; `e' = f' = 0` with `e = f = 0` leaves the balanced
observer.  The recognition of the target boards (the affine pencil, the terminal spectrum) and the
bit law are not part of this module.
-/

open scoped Matrix

namespace SkewRestorationBash

open Finset
open SkewCoframeRigidity.Coframe (CohField)

section Skew

variable {w : ℕ} {K : Type*} [Field K]

/-- **The half-turn of a board inverse is the board inverse of the half-turned board**, for a raw
matrix fixed by the reversed transpose. -/
theorem isBoardInverse_halfTurn {H P : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {I C : Finset (Fin (w + 1))} (hH : revConj H = H) (h : IsBoardInverse H P I C) :
    IsBoardInverse H (revConj P) (C.image Fin.rev) (I.image Fin.rev) := by
  classical
  have hHe : ∀ i c, H i c = H c.rev i.rev := fun i c => by
    have := congrFun (congrFun hH i) c
    simpa [revConj_apply] using this.symm
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    rw [revConj_apply] at hxy
    obtain ⟨h1, h2⟩ := h.supp _ _ hxy
    exact ⟨Finset.mem_image.mpr ⟨x.rev, h2, Fin.rev_rev x⟩,
      Finset.mem_image.mpr ⟨y.rev, h1, Fin.rev_rev y⟩⟩
  · intro i hi y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have e : ∑ c, H a.rev c * revConj P c b.rev = ∑ c', P b c' * H c' a := by
      rw [← Equiv.sum_comp Fin.revPerm (fun c' => P b c' * H c' a)]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [revConj_apply, Fin.revPerm_apply, Fin.rev_rev]
      rw [hHe a.rev c]
      simp only [Fin.rev_rev]
      ring
    rw [e, h.ph b hb a ha]
    by_cases hab : a = b
    · simp [hab]
    · have : ¬ a.rev = b.rev := fun h' => hab (Fin.rev_injective h')
      simp [hab, this, Ne.symm hab]
  · intro c hc c' hc'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc'
    have e : ∑ y, revConj P a.rev y * H y b.rev = ∑ y', H b y' * P y' a := by
      rw [← Equiv.sum_comp Fin.revPerm (fun y' => H b y' * P y' a)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [revConj_apply, Fin.revPerm_apply, Fin.rev_rev]
      rw [hHe y b.rev]
      simp only [Fin.rev_rev]
      ring
    rw [e, h.hp b hb a ha]
    by_cases hab : a = b
    · simp [hab]
    · have : ¬ a.rev = b.rev := fun h' => hab (Fin.rev_injective h')
      simp [hab, this, Ne.symm hab]

end Skew

section Algebra

variable {d : ℕ} {K : Type*} [CommRing K]

/-- **The native weighted-skew identity** `ψ(D₀) = -D₀` for two native minor boards that are
literal reflections, `Pp = Pm^†`, with commuting caps fixed by the reversed transpose. -/
theorem native_skew_of_reflection (G C Pm Pp : Matrix (Fin d) (Fin d) K)
    (hG : IsUnit G.det) (hC : IsUnit C.det) (hGr : revConj G = G) (hCr : revConj C = C)
    (hGC : Commute G C) (hP : Pp = revConj Pm) :
    refl (G * C) (G⁻¹ * Pm * G - C⁻¹ * Pp * C) = -(G⁻¹ * Pm * G - C⁻¹ * Pp * C) := by
  rw [refl_sub, refl_conj G C hG hC hGr, hGC.eq, refl_conj C G hC hG hCr, hP, revConj_revConj]
  abel

end Algebra

section Propagation

variable {w : ℕ}

/-- `R_a = T_a (D₀ + f' E) + M_{(D₀ + e' E) e_a}`: the remainder operator is the right operator of
the count return with `d_t = f'`, `d_s = e'`. -/
theorem allocRemainderOp_eq (a : Fin (w + 1))
    (D0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (ρ : Fin (w + 1) → CohField)
    (δ e' f' : CohField) :
    allocRemainderOp a D0 ρ δ e' f' =
      ordinaryStrideShift CohField (w + 1) a.val * (D0 + f' • allocGap δ ρ) +
        connMat (fun k => (D0 + e' • allocGap δ ρ) k a) := by
  rw [connMat_gap_column a D0 δ ρ e', Matrix.mul_add, Matrix.mul_smul, allocGap_shift,
    allocRemainderOp, smul_smul, mul_assoc]
  abel

theorem allocGap_mul_vec (a : Fin (w + 1)) (δ : CohField) (ρ : Fin (w + 1) → CohField) :
    allocGap δ ρ * Matrix.vecMulVec (Pi.single a 1) ρ = ρ a • allocGap δ ρ := by
  rw [allocGap, Matrix.smul_mul, Matrix.vecMulVec_mul_vecMulVec]
  simp only [dotProduct_single_one, Matrix.vecMulVec_smul]
  exact smul_comm _ _ _

/-- `E R_a = δ (e' + f') ρ_a E`, given the native skew identity `ρ (T_a D₀ + M_{D₀ e_a}) = 0`. -/
theorem allocGap_mul_remainderOp (a : Fin (w + 1))
    (D0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (ρ : Fin (w + 1) → CohField)
    (δ e' f' : CohField)
    (hskew : Matrix.vecMul ρ (ordinaryStrideShift CohField (w + 1) a.val * D0 +
      connMat (fun k => D0 k a)) = 0) :
    allocGap δ ρ * allocRemainderOp a D0 ρ δ e' f' = (δ * (e' + f') * ρ a) • allocGap δ ρ := by
  have h0 : allocGap δ ρ * (ordinaryStrideShift CohField (w + 1) a.val * D0 +
      connMat (fun k => D0 k a)) = 0 := by
    rw [allocGap, Matrix.smul_mul, Matrix.vecMulVec_mul, hskew]
    simp
  unfold allocRemainderOp
  rw [Matrix.mul_add, Matrix.mul_add, h0, zero_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one, allocGap_mul_vec, smul_smul, ← add_smul]
  congr 1
  ring

/-- The last column of `R_w` is `(e' + f') δ e_w`. -/
theorem remainderOp_last_column (D0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ρ : Fin (w + 1) → CohField) (δ e' f' : CohField) (hρ : ρ (Fin.last w) = 1)
    (hD0 : D0 0 (Fin.last w) = 0) (k : Fin (w + 1)) :
    allocRemainderOp (Fin.last w) D0 ρ δ e' f' k (Fin.last w) =
      (e' + f') * δ * (if k = Fin.last w then 1 else 0) := by
  have hk := k.isLt
  have hT : (ordinaryStrideShift CohField (w + 1) (Fin.last w).val * D0) k (Fin.last w) = 0 := by
    rw [strideShift_mul_apply]
    split_ifs with h
    · have : (⟨k.val - (Fin.last w).val, by omega⟩ : Fin (w + 1)) = 0 := Fin.ext (by
        simp only [Fin.val_last, Fin.val_zero] at h ⊢; omega)
      rw [this, hD0]
    · rfl
  have hM : connMat (fun j => D0 j (Fin.last w)) k (Fin.last w) = 0 := by
    rw [connMat_apply']
    split_ifs with h
    · have : (⟨k.val - (Fin.last w).val, by omega⟩ : Fin (w + 1)) = 0 := Fin.ext (by
        simp only [Fin.val_last, Fin.val_zero] at h ⊢; omega)
      simp only [this, hD0]
    · rfl
  unfold allocRemainderOp
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, hT, hM, zero_add, zero_add]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, Pi.single_apply, hρ,
    smul_eq_mul]
  by_cases h : k = Fin.last w
  · subst h; simp; ring
  · simp [h]

theorem two_nsmul_mat (M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    (2 : ℕ) • M = (2 : CohField) • M := by
  ext i j
  simp only [Matrix.smul_apply, two_nsmul, smul_eq_mul, two_mul]

/-- **The algebra of native propagation** (`a19allocation:native-propagation`).  From the
remainder identity `2 X R_a = -δ K ρ_a E` and the native skew identity: (1) if `e' + f' ≠ 0` then
`X = -K E / (2 (e' + f'))`; (2) if `e' + f' = 0` and `f' ≠ 0` then `K = 0` and `X = u ρ`;
(3) if `e' = f' = e = f = 0` the balanced right operator annihilates `X`. -/
theorem native_propagation_algebra (D0 X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ρ : Fin (w + 1) → CohField) (δ e f d e' f' : CohField) (hρ : ρ (Fin.last w) = 1)
    (hD0 : D0 0 (Fin.last w) = 0) (hδ : δ ≠ 0)
    (hskew : ∀ a : Fin (w + 1), Matrix.vecMul ρ (ordinaryStrideShift CohField (w + 1) a.val * D0 +
      connMat (fun k => D0 k a)) = 0)
    (hrem : ∀ a : Fin (w + 1), (2 : ℕ) • (X * allocRemainderOp a D0 ρ δ e' f') =
      -((δ * allocK d e f e' f' * ρ a) • allocGap δ ρ)) :
    (e' + f' ≠ 0 → X = (-(allocK d e f e' f' / (2 * (e' + f')))) • allocGap δ ρ) ∧
    (e' + f' = 0 → f' ≠ 0 → allocK d e f e' f' = 0 ∧ ∃ u, X = Matrix.vecMulVec u ρ) ∧
    (e' = 0 → f' = 0 → e = 0 → f = 0 → ∀ a : Fin (w + 1),
      X * (ordinaryStrideShift CohField (w + 1) a.val * D0 + connMat (fun k => D0 k a)) = 0) := by
  have h2 : (2 : CohField) ≠ 0 := two_ne_zero
  have hcancel : ∀ (M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField), (2 : ℕ) • M = 0 → M = 0 := by
    intro M hM
    rw [two_nsmul_mat] at hM
    exact (smul_eq_zero.mp hM).resolve_left h2
  refine ⟨?_, ?_, ?_⟩
  · intro hq
    set c0 : CohField := -(allocK d e f e' f' / (2 * (e' + f'))) with hc0
    have hY : ∀ a : Fin (w + 1), (X - c0 • allocGap δ ρ) * allocRemainderOp a D0 ρ δ e' f' = 0 := by
      intro a
      apply hcancel
      have hr2 := hrem a
      rw [two_nsmul_mat] at hr2
      rw [two_nsmul_mat, Matrix.sub_mul, Matrix.smul_mul,
        allocGap_mul_remainderOp a D0 ρ δ e' f' (hskew a), smul_sub, hr2, smul_smul, smul_smul,
        ← neg_smul, ← sub_smul]
      have hs : -(δ * allocK d e f e' f' * ρ a) - 2 * c0 * (δ * (e' + f') * ρ a) = 0 := by
        rw [hc0]
        field_simp
        ring
      rw [hs, zero_smul]
    have := count_return_core D0 (X - c0 • allocGap δ ρ) ρ δ e' f' hρ hD0 hδ hq (by
      intro a; rw [← allocRemainderOp_eq]; exact hY a)
    exact sub_eq_zero.mp this
  · intro hq hf
    have hKz : allocK d e f e' f' = 0 := by
      have h1 := congrFun (congrFun (hrem (Fin.last w)) 0) (Fin.last w)
      have hcol : (X * allocRemainderOp (Fin.last w) D0 ρ δ e' f') 0 (Fin.last w) = 0 := by
        simp only [Matrix.mul_apply, remainderOp_last_column D0 ρ δ e' f' hρ hD0, hq, zero_mul,
          Finset.sum_const_zero, mul_zero]
      have hE : allocGap δ ρ 0 (Fin.last w) = δ := by
        simp [allocGap, Matrix.vecMulVec_apply, hρ]
      rw [Matrix.smul_apply, hcol] at h1
      simp only [Matrix.neg_apply, Matrix.smul_apply, hE, hρ, smul_eq_mul, nsmul_zero] at h1
      have : δ * allocK d e f e' f' * δ = 0 := by linear_combination h1
      have h' : δ * δ ≠ 0 := mul_ne_zero hδ hδ
      have : (δ * δ) * allocK d e f e' f' = 0 := by linear_combination this
      exact (mul_eq_zero.mp this).resolve_left h'
    refine ⟨hKz, ?_⟩
    have hX : ∀ a : Fin (w + 1), X * (ordinaryStrideShift CohField (w + 1) a.val *
        (D0 + f' • allocGap δ ρ) + connMat (fun k => (D0 + e' • allocGap δ ρ) k a)) = 0 := by
      intro a
      rw [← allocRemainderOp_eq]
      apply hcancel
      rw [hrem a, hKz]
      simp
    refine terminal_admission_core D0 X ρ δ e' f' hρ hδ ?_ hX
    have : f' - e' = 2 * f' := by linear_combination -(hq)
    rw [this]
    exact mul_ne_zero h2 hf
  · intro he hf he2 hf2 a
    have hKz : allocK d e f e' f' = 0 := by simp [allocK, he, hf, he2, hf2]
    have h1 := hrem a
    rw [hKz] at h1
    have : (2 : ℕ) • (X * allocRemainderOp a D0 ρ δ e' f') = 0 := by rw [h1]; simp
    have h3 := hcancel _ this
    rw [allocRemainderOp_eq, he, hf] at h3
    simpa using h3

end Propagation

end SkewRestorationBash
