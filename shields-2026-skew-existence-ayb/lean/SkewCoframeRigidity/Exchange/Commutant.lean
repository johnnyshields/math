/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Commutant.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Scaling
import SkewCoframeRigidity.Exchange.Shift

/-!
# The finite causal commutant

Formalizes `shields-2026-skew-coframe-rigidity.tex`, `thm:finite-exchange`, the commutant
assertion: the causal matrices with constant rational entries that commute with `β(S)` over `E`
are exactly those commuting with every shift power `S^j`, `j ∈ Σ`, i.e. the evaluations of the
generic causal matrix with one variable per component of the gap-`k` join graph.  The proof
compares the powers of the scaling parameter `t` in `h_i ↦ t^i h_i`.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {n : ℕ}

section Algebra

variable {K : Type*} [Field K] [CharZero K]

/-- A polynomial identity at infinitely many rational points. -/
theorem vanish_of_rescale (N : ℕ) (c : ℕ → K)
    (h : ∀ t : ℚ, t ≠ 0 → ∑ j ∈ Finset.range N, (t : K) ^ j * c j = 0) :
    ∀ j < N, c j = 0 := by
  let P : K[X] := ∑ j ∈ Finset.range N, Polynomial.C (c j) * Polynomial.X ^ j
  have hroot : ∀ t : ℚ, t ≠ 0 → P.IsRoot (t : K) := by
    intro t ht
    simp only [Polynomial.IsRoot, P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h t ht]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hinf : {x : K | P.IsRoot x}.Infinite := by
    have h0 : {t : ℚ | t ≠ 0}.Infinite := by
      have := (Set.infinite_univ (α := ℚ)).sdiff (Set.finite_singleton (0 : ℚ))
      convert this using 1
      ext; simp
    have : Set.Infinite ((fun t : ℚ => (t : K)) '' {t : ℚ | t ≠ 0}) :=
      Set.Infinite.image (fun a _ b _ hab => Rat.cast_injective hab) h0
    exact this.mono (by rintro _ ⟨t, ht, rfl⟩; exact hroot t ht)
  have hP : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hinf
  intro j hj
  have := congrArg (fun q => q.coeff j) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single j] at this
  · simpa using this
  · intro b _ hb; simp [Ne.symm hb]
  · intro hj'; exact absurd (Finset.mem_range.mpr hj) hj'

end Algebra

section Entries

variable {M : ℕ} {K : Type*} [Field K] [CharZero K]

theorem shiftMat_eq_map : shiftMat M K = (algebraMap ℚ K).mapMatrix (shiftMat M ℚ) := by
  ext x y
  simp only [shiftMat, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem entry_sum_of_comm (β : ℕ → K) (L : Matrix (Fin (M + 1)) (Fin (M + 1)) ℚ)
    (h : L.map (algebraMap ℚ K) * (∑ j : Fin (M + 1), β j • shiftMat M K ^ j.val) =
      (∑ j : Fin (M + 1), β j • shiftMat M K ^ j.val) * L.map (algebraMap ℚ K))
    (a b : Fin (M + 1)) :
    ∑ j : Fin (M + 1), β j * algebraMap ℚ K
      ((L * shiftMat M ℚ ^ j.val - shiftMat M ℚ ^ j.val * L) a b) = 0 := by
  have h1 := congrFun (congrFun h a) b
  have hS : ∀ j : ℕ, shiftMat M K ^ j = (algebraMap ℚ K).mapMatrix (shiftMat M ℚ ^ j) := by
    intro j; rw [shiftMat_eq_map, map_pow]
  have hL : L.map (algebraMap ℚ K) = (algebraMap ℚ K).mapMatrix L := rfl
  simp only [hS, hL, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← map_mul] at h1
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h1
  rw [← sub_eq_zero] at h1
  rw [← h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, map_sub, mul_sub]

end Entries

section Main

variable {S : Setting n} {E : Type*} [Field E] [CharZero E]

theorem commutator_eq_zero (p : Point S E) (L : Matrix (Fin (S.M + 1)) (Fin (S.M + 1)) ℚ)
    (h : ∀ a b : Fin (S.M + 1), ∑ j : Fin (S.M + 1), PowerSeries.coeff j.val p.beta *
      algebraMap ℚ E ((L * shiftMat S.M ℚ ^ j.val - shiftMat S.M ℚ ^ j.val * L) a b) = 0) :
    ∀ j ∈ p.sigma, L * shiftMat S.M ℚ ^ j = shiftMat S.M ℚ ^ j * L := by
  set G := GenField S
  set β : PowerSeries G := (genericPoint S).beta with hβ
  set ι := p.embed
  set cm : ℕ → Fin (S.M + 1) → Fin (S.M + 1) → ℚ := fun j a b =>
    (L * shiftMat S.M ℚ ^ j - shiftMat S.M ℚ ^ j * L) a b with hcm
  -- Step A: transfer to the generic field.
  have hA : ∀ a b : Fin (S.M + 1), ∑ j : Fin (S.M + 1),
      PowerSeries.coeff j.val β * algebraMap ℚ G (cm j.val a b) = 0 := by
    intro a b
    apply ι.injective
    rw [map_zero, map_sum]
    have := h a b
    rw [p.beta_eq_generic] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, PowerSeries.coeff_map]
    congr 1
    rw [eq_ratCast, eq_ratCast, map_ratCast]
  -- Step B: rescale.
  have hB : ∀ a b : Fin (S.M + 1), ∀ j : Fin (S.M + 1), j.val ∈ p.sigma → cm j.val a b = 0 := by
    intro a b j hj
    have hC : ∀ t : ℚ, t ≠ 0 → ∑ k ∈ Finset.range (S.M + 1), (t : G) ^ k *
        (if hk : k < S.M + 1 then PowerSeries.coeff k β * algebraMap ℚ G (cm k a b) else 0) =
          0 := by
      intro t ht
      have := congrArg (scaleField S t ht) (hA a b)
      rw [map_sum, map_zero] at this
      rw [← this, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hφ : ∀ q : ℚ, scaleField S t ht (algebraMap ℚ G q) = algebraMap ℚ G q := fun q => by
        rw [eq_ratCast (algebraMap ℚ G) q, map_ratCast]
      rw [dite_eq_left k.2, map_mul, scaleField_beta, hφ]
      ring
    have hD := vanish_of_rescale (S.M + 1) _ hC j.val j.2
    rw [dite_eq_left j.2] at hD
    have hne : PowerSeries.coeff j.val β ≠ 0 := by
      have hj' := hj
      rw [p.sigma_eq_generic] at hj'
      simp only [Point.sigma, Finset.mem_filter] at hj'
      exact hj'.2
    have := (mul_eq_zero.mp hD).resolve_left hne
    exact_mod_cast (map_eq_zero_iff (algebraMap ℚ G) (algebraMap ℚ G).injective).mp this
  intro j hj
  have hjM : j ≤ S.M := by
    have := hj
    simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc] at this
    exact this.1.2
  ext a b
  have := hB a b ⟨j, by omega⟩ hj
  simpa [hcm, sub_eq_zero] using this

theorem extendNat_eq_eval (Sg : Finset ℕ) (M : ℕ) (L : Matrix (Fin (M + 1)) (Fin (M + 1)) ℚ)
    (a : CompVar Sg M → ℚ)
    (hLa : ∀ x y : Fin (M + 1), L x y = MvPolynomial.eval a (genericL Sg M x y)) (x y : ℕ)
    (hx : x ≤ M) (hy : y ≤ M) :
    extendNat L x y = MvPolynomial.eval a (genericL Sg M x y) := by
  unfold extendNat
  rw [dite_eq_left ⟨by omega, by omega⟩]
  exact hLa ⟨x, by omega⟩ ⟨y, by omega⟩

theorem genericL_shift (Sg : Finset ℕ) (M : ℕ) {j : ℕ} (hj : j ∈ Sg) (x y : ℕ)
    (hx : x + j ≤ M) : genericL Sg M (x + j) (y + j) = genericL Sg M x y := by
  unfold genericL
  by_cases hxy : y ≤ x
  · rw [ite_eq_left ⟨by omega, hx⟩, ite_eq_left ⟨hxy, by omega⟩]
    have e : x + j - (y + j) = x - y := by omega
    have key : ∀ (k k' : ℕ) (e : k = k') (a b : ℕ), joinRel Sg M k' b a →
        (⟨k, Quot.mk _ a⟩ : CompVar Sg M) = ⟨k', Quot.mk _ b⟩ := by
      intro k k' e a b hab
      subst e
      exact congrArg (Sigma.mk k) (Quot.sound hab).symm
    rw [key _ _ e (y + j) y ⟨by omega, by omega, j, hj, rfl⟩]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem commutes_of_eval (p : Point S E) (L : Matrix (Fin (S.M + 1)) (Fin (S.M + 1)) ℚ)
    (hL : ∀ x y : Fin (S.M + 1), x < y → L x y = 0) (a : CompVar p.sigma S.M → ℚ)
    (hLa : ∀ x y : Fin (S.M + 1), L x y = MvPolynomial.eval a (genericL p.sigma S.M x y)) :
    L.map (algebraMap ℚ E) * betaOp p = betaOp p * L.map (algebraMap ℚ E) := by
  have hcomm : ∀ j ∈ p.sigma, L * shiftMat S.M ℚ ^ j = shiftMat S.M ℚ ^ j * L := by
    intro j hj
    rw [comm_shift_iff L hL]
    intro x y hx hy
    rw [extendNat_eq_eval _ _ L a hLa (x + j) (y + j) (by omega) (by omega),
      extendNat_eq_eval _ _ L a hLa x y (by omega) (by omega), genericL_shift _ _ hj x y hx]
  have hS : ∀ j : ℕ, shiftMat S.M E ^ j = (algebraMap ℚ E).mapMatrix (shiftMat S.M ℚ ^ j) := by
    intro j; rw [shiftMat_eq_map, map_pow]
  have hL' : L.map (algebraMap ℚ E) = (algebraMap ℚ E).mapMatrix L := rfl
  unfold betaOp
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  by_cases hj : j.val ∈ p.sigma
  · congr 1
    rw [hS, hL', ← map_mul, ← map_mul, hcomm _ hj]
  · by_cases h0 : j.val = 0
    · congr 1
      rw [h0]; simp
    · have : PowerSeries.coeff j.val p.beta = 0 := by
        by_contra hne
        apply hj
        simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by have := j.2; omega⟩, hne⟩
      rw [this]; simp

theorem eval_of_commutes (p : Point S E) (L : Matrix (Fin (S.M + 1)) (Fin (S.M + 1)) ℚ)
    (hL : ∀ x y : Fin (S.M + 1), x < y → L x y = 0)
    (h : L.map (algebraMap ℚ E) * betaOp p = betaOp p * L.map (algebraMap ℚ E)) :
    ∃ a : CompVar p.sigma S.M → ℚ, ∀ x y : Fin (S.M + 1),
      L x y = MvPolynomial.eval a (genericL p.sigma S.M x y) := by
  have hentry := entry_sum_of_comm (fun j => PowerSeries.coeff j p.beta) L h
  have hzero := commutator_eq_zero p L hentry
  have hshift : ∀ j ∈ p.sigma, ∀ x y : ℕ, x + j ≤ S.M → y + j ≤ S.M →
      extendNat L (x + j) (y + j) = extendNat L x y := fun j hj =>
    (comm_shift_iff L hL j).mp (hzero j hj)
  let a : CompVar p.sigma S.M → ℚ := fun v =>
    Quot.lift (fun y : ℕ => extendNat L (y + v.1) y) (by
      rintro y y' ⟨hy, hy', j, hj, rfl⟩
      have hj1 : 1 ≤ j := by
        have := hj; simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc] at this
        exact this.1.1
      have := hshift j hj (y + v.1) y (by omega) (by omega)
      rw [show y + j + v.1 = y + v.1 + j by omega]
      exact this.symm) v.2
  refine ⟨a, fun x y => ?_⟩
  by_cases hxy : y.val ≤ x.val
  · have hx := x.2
    have : MvPolynomial.eval a (genericL p.sigma S.M x y) = a ⟨x.val - y.val, Quot.mk _ y.val⟩ := by
      unfold genericL
      rw [ite_eq_left ⟨hxy, by omega⟩]
      exact MvPolynomial.eval_X _
    rw [this]
    change L x y = extendNat L (y.val + (x.val - y.val)) y.val
    rw [show y.val + (x.val - y.val) = x.val by omega]
    unfold extendNat
    rw [dite_eq_left ⟨x.2, y.2⟩]
  · have h0 : L x y = 0 := hL x y (by omega)
    rw [h0]
    unfold genericL
    rw [ite_eq_right (by omega)]
    simp

/-- The commutant assertion of `thm:finite-exchange` for rational constants.  Superseded by
`commutant_iff_K` (constants in a field algebraic over `ℚ`), of which this is the case `K = ℚ`; kept
because the proof of the general case reuses its pieces. -/
theorem commutant_iff (p : Point S E) (L : Matrix (Fin (S.M + 1)) (Fin (S.M + 1)) ℚ)
    (hL : ∀ x y : Fin (S.M + 1), x < y → L x y = 0) :
    L.map (algebraMap ℚ E) * betaOp p = betaOp p * L.map (algebraMap ℚ E) ↔
      ∃ a : CompVar p.sigma S.M → ℚ, ∀ x y : Fin (S.M + 1),
        L x y = MvPolynomial.eval a (genericL p.sigma S.M x y) :=
  ⟨eval_of_commutes p L hL, fun ⟨a, ha⟩ => commutes_of_eval p L hL a ha⟩

end Main

end SkewCoframeRigidity.Exchange