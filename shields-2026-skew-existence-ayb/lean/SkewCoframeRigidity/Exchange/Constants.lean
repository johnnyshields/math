/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Constants.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Commutant
import SkewCoframeRigidity.Exchange.BetaAction

/-!
# Algebraic constants in the finite causal commutant

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The finite causal commutant»
(`thm:finite-exchange`), the commutant assertion for matrices with constant entries in a field `K`
that is algebraic over `ℚ` and embedded in `E`.  Since `K` is algebraic over `ℚ`, the letters
`h₁, …, h_{M-1}` stay algebraically independent over `K`, so the function field of the graph over
`K` embeds in `E`; the rational rescalings `h_i ↦ t^i h_i` fix `K` and give the `K`-linear
independence of the coefficients `[β]_j`, `j ∈ Σ`.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {n : ℕ} {S : Setting n} {E : Type*} [Field E] [CharZero E]
  (K : Type*) [Field K] [Algebra K E] [Algebra ℚ K] [IsScalarTower ℚ K E]

/-- The function field of the graph over `K`. -/
abbrev GenFieldK (S : Setting n) : Type _ := FractionRing (MvPolynomial (Set.Ioo 0 S.M) K)

/-- The rescaling `h_k ↦ t^k h_k` of the polynomial ring over `K`. -/
noncomputable def scaleRingK (S : Setting n) (t : ℚ) :
    MvPolynomial (Set.Ioo 0 S.M) K →ₐ[K] MvPolynomial (Set.Ioo 0 S.M) K :=
  MvPolynomial.aeval fun k => MvPolynomial.C (algebraMap ℚ K t ^ (k : ℕ)) * MvPolynomial.X k

theorem scaleRingK_comp_inv (S : Setting n) {t : ℚ} (ht : t ≠ 0) :
    (scaleRingK K S t).comp (scaleRingK K S t⁻¹) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, scaleRingK, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
    AlgHom.id_apply]
  rw [MvPolynomial.algebraMap_eq, ← mul_assoc, ← MvPolynomial.C_mul, map_inv₀, ← mul_pow,
    inv_mul_cancel₀ ((map_ne_zero_iff _ (algebraMap ℚ K).injective).2 ht)]
  simp

theorem scaleRingK_injective (S : Setting n) {t : ℚ} (ht : t ≠ 0) :
    Function.Injective (scaleRingK K S t) := by
  have h1 := scaleRingK_comp_inv K S ht
  have h2 := scaleRingK_comp_inv K S (inv_ne_zero ht)
  rw [inv_inv] at h2
  intro a b hab
  have := congrArg (scaleRingK K S t⁻¹) hab
  have e1 : ∀ x, scaleRingK K S t⁻¹ (scaleRingK K S t x) = x := fun x => by
    have := congrArg (fun f : MvPolynomial (Set.Ioo 0 S.M) K →ₐ[K] _ => f x) h2
    simpa using this
  rwa [e1, e1] at this

theorem scaleFieldK_inj (S : Setting n) {t : ℚ} (ht : t ≠ 0) :
    Function.Injective ((algebraMap (MvPolynomial (Set.Ioo 0 S.M) K) (GenFieldK K S)).comp
      (scaleRingK K S t : MvPolynomial (Set.Ioo 0 S.M) K →+* _)) :=
  (IsFractionRing.injective _ _).comp (scaleRingK_injective K S ht)

/-- The rescaling of the function field over `K`. -/
noncomputable def scaleFieldK (S : Setting n) (t : ℚ) (ht : t ≠ 0) : GenFieldK K S →+* GenFieldK K S :=
  IsFractionRing.lift (A := MvPolynomial (Set.Ioo 0 S.M) K) (K := GenFieldK K S)
    (g := (algebraMap (MvPolynomial (Set.Ioo 0 S.M) K) (GenFieldK K S)).comp
      (scaleRingK K S t : MvPolynomial (Set.Ioo 0 S.M) K →+* _))
    (scaleFieldK_inj K S ht)

theorem scaleFieldK_algebraMap (S : Setting n) (t : ℚ) (ht : t ≠ 0)
    (x : MvPolynomial (Set.Ioo 0 S.M) K) :
    scaleFieldK K S t ht (algebraMap _ (GenFieldK K S) x) =
      algebraMap _ (GenFieldK K S) (scaleRingK K S t x) := by
  unfold scaleFieldK
  rw [IsFractionRing.lift_algebraMap]
  rfl

/-- The base change from `ℚ(h₁, …, h_{M-1})` to the function field over `K`. -/
noncomputable def baseChangeK (S : Setting n) : GenField S →+* GenFieldK K S :=
  IsFractionRing.lift (A := GenRing S) (K := GenField S)
    (g := (algebraMap (MvPolynomial (Set.Ioo 0 S.M) K) (GenFieldK K S)).comp
      (MvPolynomial.map (algebraMap ℚ K)))
    ((IsFractionRing.injective _ _).comp (MvPolynomial.map_injective _ (algebraMap ℚ K).injective))

theorem baseChangeK_algebraMap (S : Setting n) (x : GenRing S) :
    baseChangeK K S (algebraMap (GenRing S) (GenField S) x) =
      algebraMap _ (GenFieldK K S) (MvPolynomial.map (algebraMap ℚ K) x) := by
  unfold baseChangeK
  rw [IsFractionRing.lift_algebraMap]
  rfl

theorem scaleRingK_map (S : Setting n) (t : ℚ) (x : GenRing S) :
    scaleRingK K S t (MvPolynomial.map (algebraMap ℚ K) x) =
      MvPolynomial.map (algebraMap ℚ K) (scaleRing S t x) := by
  have : ((scaleRingK K S t : MvPolynomial (Set.Ioo 0 S.M) K →+* _).comp
      (MvPolynomial.map (algebraMap ℚ K) : GenRing S →+* _)) =
      (MvPolynomial.map (algebraMap ℚ K)).comp (scaleRing S t : GenRing S →+* GenRing S) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [scaleRing]
    · intro k
      simp [scaleRingK, scaleRing]
  exact congrFun (congrArg DFunLike.coe this) x

/-- The rescalings commute with the base change. -/
theorem scaleFieldK_baseChangeK (S : Setting n) (t : ℚ) (ht : t ≠ 0) (x : GenField S) :
    scaleFieldK K S t ht (baseChangeK K S x) = baseChangeK K S (scaleField S t ht x) := by
  have : (scaleFieldK K S t ht).comp (baseChangeK K S) =
      (baseChangeK K S).comp (scaleField S t ht) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (GenRing S))
    refine RingHom.ext fun y => ?_
    simp only [RingHom.comp_apply, baseChangeK_algebraMap, scaleFieldK_algebraMap,
      scaleField_algebraMap, scaleRingK_map]
  exact congrFun (congrArg DFunLike.coe this) x

section Independence

variable [Algebra.IsAlgebraic ℚ K] (p : Point S E)

theorem indepK : AlgebraicIndependent K (fun k : Set.Ioo 0 S.M => p.h k) :=
  p.indep.extendScalars K

/-- The embedding of the function field over `K` into `E`. -/
noncomputable def psiK : GenFieldK K S →+* E :=
  IsFractionRing.lift (A := MvPolynomial (Set.Ioo 0 S.M) K) (K := GenFieldK K S)
    (g := (MvPolynomial.aeval (R := K) (fun k : Set.Ioo 0 S.M => p.h k) :
      MvPolynomial (Set.Ioo 0 S.M) K →ₐ[K] E).toRingHom)
    (algebraicIndependent_iff_injective_aeval.mp (indepK K p))

theorem psiK_algebraMap (x : MvPolynomial (Set.Ioo 0 S.M) K) :
    psiK K p (algebraMap _ (GenFieldK K S) x) =
      MvPolynomial.aeval (R := K) (fun k : Set.Ioo 0 S.M => p.h k) x := by
  unfold psiK
  rw [IsFractionRing.lift_algebraMap]
  rfl

theorem psiK_baseChangeK (x : GenField S) : psiK K p (baseChangeK K S x) = p.embed x := by
  have : (psiK K p).comp (baseChangeK K S) = p.embed := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (GenRing S))
    refine RingHom.ext fun y => ?_
    simp only [RingHom.comp_apply, baseChangeK_algebraMap, psiK_algebraMap]
    unfold Point.embed
    rw [IsFractionRing.lift_algebraMap]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact MvPolynomial.aeval_map_algebraMap K _ y
  exact congrFun (congrArg DFunLike.coe this) x

theorem psiK_algebraMap_const (c : K) :
    psiK K p (algebraMap K (GenFieldK K S) c) = algebraMap K E c := by
  have : algebraMap K (GenFieldK K S) c = algebraMap (MvPolynomial (Set.Ioo 0 S.M) K)
      (GenFieldK K S) (MvPolynomial.C c) := by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  rw [this, psiK_algebraMap, MvPolynomial.aeval_C]

theorem scaleFieldK_const (t : ℚ) (ht : t ≠ 0) (c : K) :
    scaleFieldK K S t ht (algebraMap K (GenFieldK K S) c) = algebraMap K (GenFieldK K S) c := by
  have : algebraMap K (GenFieldK K S) c = algebraMap (MvPolynomial (Set.Ioo 0 S.M) K)
      (GenFieldK K S) (MvPolynomial.C c) := by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  rw [this, scaleFieldK_algebraMap]
  congr 1
  simp [scaleRingK]

/-- `K`-linear independence of the nonzero coefficients `[β]_j`: a `K`-linear relation among
the `[β]_j` has `c_j = 0` wherever `[β]_j ≠ 0`. -/
theorem beta_linear_independent (N : ℕ) (c : ℕ → K)
    (h : ∑ j ∈ Finset.range N, PowerSeries.coeff j p.beta * algebraMap K E (c j) = 0) :
    ∀ j < N, PowerSeries.coeff j p.beta ≠ 0 → c j = 0 := by
  haveI : CharZero K := (RingHom.charZero_iff (algebraMap ℚ K).injective).mp inferInstance
  haveI : CharZero (GenFieldK K S) :=
    (RingHom.charZero_iff (algebraMap K (GenFieldK K S)).injective).mp inferInstance
  set β0 := (genericPoint S).beta with hβ0
  have hcoeff : ∀ j, PowerSeries.coeff j p.beta =
      psiK K p (baseChangeK K S (PowerSeries.coeff j β0)) := fun j => by
    rw [psiK_baseChangeK, p.beta_eq_generic, PowerSeries.coeff_map]
  have h1 : ∑ j ∈ Finset.range N, baseChangeK K S (PowerSeries.coeff j β0) *
      algebraMap K (GenFieldK K S) (c j) = 0 := by
    apply (psiK K p).injective
    rw [map_sum, map_zero, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, psiK_algebraMap_const, hcoeff]
  have h2 : ∀ t : ℚ, t ≠ 0 → ∑ j ∈ Finset.range N, (t : GenFieldK K S) ^ j *
      (baseChangeK K S (PowerSeries.coeff j β0) * algebraMap K (GenFieldK K S) (c j)) = 0 := by
    intro t ht
    have := congrArg (scaleFieldK K S t ht) h1
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, scaleFieldK_baseChangeK, scaleField_beta, scaleFieldK_const, map_mul, map_pow,
      map_ratCast]
    ring
  have h3 := vanish_of_rescale N _ h2
  intro j hj hne
  have hb : baseChangeK K S (PowerSeries.coeff j β0) ≠ 0 := by
    intro h0
    apply hne
    rw [hcoeff, h0, map_zero]
  have := (mul_eq_zero.mp (h3 j hj)).resolve_left hb
  exact (map_eq_zero_iff _ (algebraMap K (GenFieldK K S)).injective).mp this

end Independence

section Commutant

variable {M : ℕ}

theorem shiftMat_eq_mapK : shiftMat M E = (algebraMap K E).mapMatrix (shiftMat M K) := by
  ext x y
  simp only [shiftMat, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem entry_sum_of_comm_K (β : ℕ → E) (L : Matrix (Fin (M + 1)) (Fin (M + 1)) K)
    (h : L.map (algebraMap K E) * (∑ j : Fin (M + 1), β j • shiftMat M E ^ j.val) =
      (∑ j : Fin (M + 1), β j • shiftMat M E ^ j.val) * L.map (algebraMap K E))
    (a b : Fin (M + 1)) :
    ∑ j : Fin (M + 1), β j * algebraMap K E
      ((L * shiftMat M K ^ j.val - shiftMat M K ^ j.val * L) a b) = 0 := by
  have h1 := congrFun (congrFun h a) b
  have hS : ∀ j : ℕ, shiftMat M E ^ j = (algebraMap K E).mapMatrix (shiftMat M K ^ j) := by
    intro j; rw [shiftMat_eq_mapK K, map_pow]
  have hL : L.map (algebraMap K E) = (algebraMap K E).mapMatrix L := rfl
  simp only [hS, hL, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← map_mul] at h1
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h1
  rw [← sub_eq_zero] at h1
  rw [← h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, map_sub, mul_sub]

variable [Algebra.IsAlgebraic ℚ K] (p : Point S E)

theorem commutator_eq_zero_K (L : Matrix (Fin (S.M + 1)) (Fin (S.M + 1)) K)
    (h : ∀ a b : Fin (S.M + 1), ∑ j : Fin (S.M + 1), PowerSeries.coeff j.val p.beta *
      algebraMap K E ((L * shiftMat S.M K ^ j.val - shiftMat S.M K ^ j.val * L) a b) = 0) :
    ∀ j ∈ p.sigma, L * shiftMat S.M K ^ j = shiftMat S.M K ^ j * L := by
  intro j hj
  have hjM : j ≤ S.M := by
    have := hj
    simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc] at this
    exact this.1.2
  have hne : PowerSeries.coeff j p.beta ≠ 0 := by
    have := hj
    simp only [Point.sigma, Finset.mem_filter] at this
    exact this.2
  ext a b
  let c : ℕ → K := fun k => if hk : k < S.M + 1 then
    (L * shiftMat S.M K ^ k - shiftMat S.M K ^ k * L) a b else 0
  have h1 : ∑ k ∈ Finset.range (S.M + 1), PowerSeries.coeff k p.beta *
      algebraMap K E (c k) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => PowerSeries.coeff k p.beta *
      algebraMap K E (c k)) (S.M + 1)]
    rw [← h a b]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c, dite_eq_left k.2]
  have := beta_linear_independent K p (S.M + 1) c h1 j (by omega) hne
  simpa [c, hjM, sub_eq_zero, show j < S.M + 1 by omega] using this

theorem extendNat_eq_aeval (Sg : Finset ℕ) (L : Matrix (Fin (M + 1)) (Fin (M + 1)) K)
    (a : CompVar Sg M → K)
    (hLa : ∀ x y : Fin (M + 1), L x y = MvPolynomial.aeval a (genericL Sg M x y)) (x y : ℕ)
    (hx : x ≤ M) (hy : y ≤ M) :
    extendNat L x y = MvPolynomial.aeval a (genericL Sg M x y) := by
  unfold extendNat
  rw [dite_eq_left ⟨by omega, by omega⟩]
  exact hLa ⟨x, by omega⟩ ⟨y, by omega⟩

theorem commutes_of_aeval (L : Matrix (Fin (S.M + 1)) (Fin (S.M + 1)) K)
    (hL : ∀ x y : Fin (S.M + 1), x < y → L x y = 0) (a : CompVar p.sigma S.M → K)
    (hLa : ∀ x y : Fin (S.M + 1), L x y = MvPolynomial.aeval a (genericL p.sigma S.M x y)) :
    L.map (algebraMap K E) * betaOp p = betaOp p * L.map (algebraMap K E) := by
  have hcomm : ∀ j ∈ p.sigma, L * shiftMat S.M K ^ j = shiftMat S.M K ^ j * L := by
    intro j hj
    rw [comm_shift_iff L hL]
    intro x y hx hy
    rw [extendNat_eq_aeval K _ L a hLa (x + j) (y + j) (by omega) (by omega),
      extendNat_eq_aeval K _ L a hLa x y (by omega) (by omega), genericL_shift _ _ hj x y hx]
  have hS : ∀ j : ℕ, shiftMat S.M E ^ j = (algebraMap K E).mapMatrix (shiftMat S.M K ^ j) := by
    intro j; rw [shiftMat_eq_mapK K, map_pow]
  have hL' : L.map (algebraMap K E) = (algebraMap K E).mapMatrix L := rfl
  unfold betaOp
  apply commutes_betaOpOf p.sigma _ p.beta
  · intro j hj
    rw [hS, hL', ← map_mul, ← map_mul, hcomm j hj]
  · intro j hj1 hjM hne
    have : j ∈ p.sigma := by
      simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hj1, hjM⟩, hne⟩
    exact this

theorem aeval_of_commutes (L : Matrix (Fin (S.M + 1)) (Fin (S.M + 1)) K)
    (hL : ∀ x y : Fin (S.M + 1), x < y → L x y = 0)
    (h : L.map (algebraMap K E) * betaOp p = betaOp p * L.map (algebraMap K E)) :
    ∃ a : CompVar p.sigma S.M → K, ∀ x y : Fin (S.M + 1),
      L x y = MvPolynomial.aeval a (genericL p.sigma S.M x y) := by
  have hentry := entry_sum_of_comm_K K (fun j => PowerSeries.coeff j p.beta) L h
  have hzero := commutator_eq_zero_K K p L hentry
  have hshift : ∀ j ∈ p.sigma, ∀ x y : ℕ, x + j ≤ S.M → y + j ≤ S.M →
      extendNat L (x + j) (y + j) = extendNat L x y := fun j hj =>
    (comm_shift_iff L hL j).mp (hzero j hj)
  let a : CompVar p.sigma S.M → K := fun v =>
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
    have : MvPolynomial.aeval a (genericL p.sigma S.M x y) =
        a ⟨x.val - y.val, Quot.mk _ y.val⟩ := by
      unfold genericL
      rw [ite_eq_left ⟨hxy, by omega⟩]
      exact MvPolynomial.aeval_X _ _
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

/-- The commutant assertion of `thm:finite-exchange` for constants in a field `K` that is algebraic
over `ℚ`. -/
theorem commutant_iff_K (L : Matrix (Fin (S.M + 1)) (Fin (S.M + 1)) K)
    (hL : ∀ x y : Fin (S.M + 1), x < y → L x y = 0) :
    L.map (algebraMap K E) * betaOp p = betaOp p * L.map (algebraMap K E) ↔
      ∃ a : CompVar p.sigma S.M → K, ∀ x y : Fin (S.M + 1),
        L x y = MvPolynomial.aeval a (genericL p.sigma S.M x y) :=
  ⟨aeval_of_commutes K p L hL, fun ⟨a, ha⟩ => commutes_of_aeval K p L hL a ha⟩

end Commutant

end SkewCoframeRigidity.Exchange
