/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Finite affine response systems

Eliminate an invertible response matrix over the field of unselected generators.
This is the finite change of coordinates used in `sec:distinct`, `sec:caps`, and
`sec:reflection`.
-/

namespace SkewRibbonThickening.BoundaryResponse

open scoped Matrix

open Matrix

section Affine

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- Solve a finite affine response with a nonsingular coefficient matrix. -/
theorem affine_response_bijective (A : Matrix ι ι K) (b : ι → K)
    (hA : A.det ≠ 0) : Function.Bijective (fun x => b + A *ᵥ x) := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  refine ⟨?_, ?_⟩
  · intro x y h
    have hxy : A *ᵥ x = A *ᵥ y := add_left_cancel h
    have hback := congrArg (fun v => A⁻¹ *ᵥ v) hxy
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hback
  · intro y
    refine ⟨A⁻¹ *ᵥ (y - b), ?_⟩
    change b + A *ᵥ (A⁻¹ *ᵥ (y - b)) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    abel

variable {S : Type*} [CommRing S] [Algebra K S]

/-- An invertible finite affine response preserves algebraic independence. -/
theorem algebraicIndependent_affine (A : Matrix ι ι K) (b : ι → K)
    (hA : A.det ≠ 0) {x : ι → S} (hx : AlgebraicIndependent K x) :
    AlgebraicIndependent K
      (fun i => algebraMap K S (b i) + (A.map (algebraMap K S) *ᵥ x) i) := by
  classical
  let R := MvPolynomial ι K
  let e : ι → R := fun i => MvPolynomial.C (b i) + (A.map MvPolynomial.C *ᵥ MvPolynomial.X) i
  let f : ι → R := (A⁻¹).map MvPolynomial.C *ᵥ (MvPolynomial.X - fun i => MvPolynomial.C (b i))
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hmap : A.map MvPolynomial.C * (A⁻¹).map MvPolynomial.C = (1 : Matrix ι ι R) := by
    apply Matrix.ext
    intro i j
    rw [← RingHom.map_matrix_mul, Matrix.mul_nonsing_inv _ hu]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have he : (MvPolynomial.aeval f).comp (MvPolynomial.aeval e) = AlgHom.id K R := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    have hf : A.map MvPolynomial.C *ᵥ f = MvPolynomial.X - fun i => MvPolynomial.C (b i) := by
      dsimp only [f]
      rw [Matrix.mulVec_mulVec, hmap, Matrix.one_mulVec]
    have hfi := congrFun hf i
    have hm : MvPolynomial.aeval f ((A.map MvPolynomial.C *ᵥ MvPolynomial.X) i) =
        (A.map MvPolynomial.C *ᵥ f) i := by
      simp [Matrix.mulVec, dotProduct, Matrix.map_apply]
      change (∑ j, algebraMap K (MvPolynomial ι K) (A i j) * f j) =
        ∑ j, MvPolynomial.C (A i j) * f j
      simp only [MvPolynomial.algebraMap_eq]
    change MvPolynomial.aeval f (e i) = MvPolynomial.X i
    have hc : MvPolynomial.aeval f (MvPolynomial.C (b i)) = MvPolynomial.C (b i) := by
      rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    simp only [e, map_add, hm, hc]
    rw [hfi]
    change MvPolynomial.C (b i) + (MvPolynomial.X i - MvPolynomial.C (b i)) = _
    abel
  have heinj : Function.Injective (MvPolynomial.aeval e : R →ₐ[K] R) := by
    intro p q hpq
    have hh : ((MvPolynomial.aeval f).comp (MvPolynomial.aeval e)) p =
        ((MvPolynomial.aeval f).comp (MvPolynomial.aeval e)) q :=
      congrArg (MvPolynomial.aeval f : R →ₐ[K] R) hpq
    rw [he] at hh
    exact hh
  have hcomp : (MvPolynomial.aeval x).comp (MvPolynomial.aeval e) =
      MvPolynomial.aeval (fun i => algebraMap K S (b i) + (A.map (algebraMap K S) *ᵥ x) i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    simp [e, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [algebraicIndependent_iff_injective_aeval, ← hcomp]
  exact (algebraicIndependent_iff_injective_aeval.mp hx).comp heinj

end Affine

section TwoRows

variable {ι : Type*} {K : Type*} [Field K]

/-- A constant gradient with a nonzero coordinate cannot be collinear with an affine
response whose linear part has a nonzero two-by-two minor.  The variables range over
all coordinate assignments, so this form does not require analytic differentiation. -/
theorem exists_nonzero_minor_of_affine_gradient
    (g b : ι → K) (H : ι → ι → K) (p k l i j : ι) (hp : g p ≠ 0)
    (hH : H i k * H j l - H i l * H j k ≠ 0) :
    ∃ (x : ι → K) (s : ι),
      g p * (b s + H s k * x k + H s l * x l) -
      g s * (b p + H p k * x k + H p l * x l) ≠ 0 := by
  classical
  have hkl : k ≠ l := by rintro rfl; exact hH (sub_self _)
  by_contra! h
  have hc (s : ι) : g p * b s - g s * b p = 0 := by
    simpa using h (fun _ => 0) s
  have hk (s : ι) : g p * H s k = g s * H p k := by
    have he := h (fun q => if q = k then 1 else 0) s
    simp [Ne.symm hkl] at he
    linear_combination he - hc s
  have hl (s : ι) : g p * H s l = g s * H p l := by
    have he := h (fun q => if q = l then 1 else 0) s
    simp [hkl] at he
    linear_combination he - hc s
  apply hH
  refine (mul_right_inj' (pow_ne_zero 2 hp)).mp ?_
  calc
    g p ^ 2 * (H i k * H j l - H i l * H j k) =
        (g p * H i k) * (g p * H j l) - (g p * H i l) * (g p * H j k) := by ring
    _ = 0 := by rw [hk i, hk j, hl i, hl j]; ring
    _ = g p ^ 2 * 0 := (mul_zero _).symm

end TwoRows

section Periods

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {m : ℕ}

/-- Successively solve all the finite periods. The nonlinear part of a response
may depend on every earlier period, but its new variables occur affinely. -/
theorem surjective_of_period_responses (F : (Fin m → ι → K) → Fin m → ι → K)
    (A : (Fin m → ι → K) → Fin m → Matrix ι ι K)
    (hA : ∀ x n, (A x n).det ≠ 0)
    (hF : ∀ x y n, (∀ j < n, y j = x j) →
      F y n - F x n = A x n *ᵥ (y n - x n)) :
    Function.Surjective F := by
  classical
  intro z
  have hs (k : ℕ) (hk : k ≤ m) :
      ∃ x, ∀ n : Fin m, n.val < k → F x n = z n := by
    induction k with
    | zero => exact ⟨0, fun n hn => (Nat.not_lt_zero n.val hn).elim⟩
    | succ k ih =>
      obtain ⟨x, hx⟩ := ih (by omega)
      let n : Fin m := ⟨k, by omega⟩
      obtain ⟨d, hd⟩ := (affine_response_bijective (A x n) (F x n) (hA x n)).2 (z n)
      let y := Function.update x n (x n + d)
      have hprev (j : Fin m) (h : j < n) : y j = x j :=
        Function.update_of_ne h.ne _ _
      have hnew : y n - x n = d := by
        simp only [y, Function.update_self]
        abel
      refine ⟨y, fun j hj => ?_⟩
      by_cases e : j = n
      · subst j
        have he := hF x y n hprev
        rw [hnew] at he
        exact (sub_eq_iff_eq_add.mp he).trans ((add_comm _ _).trans hd)
      · have hlt : j < n := by
          change j.val < k
          have hh : j.val ≠ k := fun h => e (Fin.ext h)
          omega
        have hsame := hF x y j (fun t ht => hprev t (ht.trans hlt))
        rw [hprev j hlt, sub_self, Matrix.mulVec_zero] at hsame
        exact (sub_eq_zero.mp hsame).trans (hx j hlt)
  obtain ⟨x, hx⟩ := hs m le_rfl
  exact ⟨x, funext fun n => hx n n.isLt⟩

/-- Scalar version of successive elimination, in strictly increasing physical
coordinate order; the coefficients of later coordinates may change with the past. -/
theorem surjective_of_ordered_responses (F : (Fin m → K) → Fin m → K)
    (slope : (Fin m → K) → Fin m → K) (hslope : ∀ x i, slope x i ≠ 0)
    (hF : ∀ x y i, (∀ j < i, y j = x j) →
      F y i - F x i = slope x i * (y i - x i)) :
    Function.Surjective F := by
  classical
  intro z
  have hs (k : ℕ) (hk : k ≤ m) :
      ∃ x, ∀ n : Fin m, n.val < k → F x n = z n := by
    induction k with
    | zero => exact ⟨0, fun n hn => (Nat.not_lt_zero n.val hn).elim⟩
    | succ k ih =>
      obtain ⟨x, hx⟩ := ih (by omega)
      let n : Fin m := ⟨k, by omega⟩
      let y := Function.update x n (x n + (z n - F x n) / slope x n)
      have hprev (j : Fin m) (h : j < n) : y j = x j :=
        Function.update_of_ne h.ne _ _
      refine ⟨y, fun j hj => ?_⟩
      by_cases e : j = n
      · subst j
        have he := hF x y n hprev
        have hy : y n - x n = (z n - F x n) / slope x n := by
          simp only [y, Function.update_self]
          abel
        rw [hy, mul_comm, div_mul_cancel₀ _ (hslope x n)] at he
        exact sub_left_inj.mp he
      · have hlt : j < n := by
          change j.val < k
          have hh : j.val ≠ k := fun h => e (Fin.ext h)
          omega
        have hsame := hF x y j (fun t ht => hprev t (ht.trans hlt))
        rw [hprev j hlt, sub_self, mul_zero] at hsame
        exact (sub_eq_zero.mp hsame).trans (hx j hlt)
  obtain ⟨x, hx⟩ := hs m le_rfl
  exact ⟨x, funext fun n => hx n n.isLt⟩

/-- Elimination applies to any finite label set by ordering it by its actual
distinct generator indices. -/
theorem surjective_of_distinct_indices {τ : Type*} [Fintype τ]
    (raw : τ → ℤ) (hr : Function.Injective raw) (F : (τ → K) → τ → K)
    (slope : (τ → K) → τ → K) (hslope : ∀ x i, slope x i ≠ 0)
    (hF : ∀ x y i, (∀ j, raw j < raw i → y j = x j) →
      F y i - F x i = slope x i * (y i - x i)) :
    Function.Surjective F := by
  classical
  let I := Finset.univ.image raw
  let e₀ : τ ≃ ↥I := Equiv.ofBijective (fun i => ⟨raw i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => hr (congrArg Subtype.val h), by
      rintro ⟨i, hi⟩
      obtain ⟨j, _, h⟩ := Finset.mem_image.mp hi
      exact ⟨j, Subtype.ext h⟩⟩
  let e : Fin I.card ≃ τ := (I.orderIsoOfFin rfl).toEquiv.trans e₀.symm
  have he (i : Fin I.card) : raw (e i) = (I.orderIsoOfFin rfl i).val := by
    have hh := congrArg Subtype.val (e₀.apply_symm_apply (I.orderIsoOfFin rfl i))
    exact hh
  have hm : StrictMono (raw ∘ e) := by
    intro i j hij
    change raw (e i) < raw (e j)
    rw [he, he]
    exact (I.orderIsoOfFin rfl).strictMono hij
  let F' (x : Fin I.card → K) (i : Fin I.card) := F (x ∘ e.symm) (e i)
  have hp : Function.Surjective F' := by
    apply surjective_of_ordered_responses F' (fun x i => slope (x ∘ e.symm) (e i))
    · exact fun x i => hslope _ _
    · intro x y i hxy
      have hh := hF (x ∘ e.symm) (y ∘ e.symm) (e i) (fun j hj => by
        have hj' : raw (e (e.symm j)) < raw (e i) := by simpa only [Equiv.apply_symm_apply] using hj
        exact hxy _ (hm.lt_iff_lt.mp hj'))
      simpa only [F', Function.comp_apply, Equiv.symm_apply_apply] using hh
  intro y
  obtain ⟨x, hx⟩ := hp (y ∘ e)
  refine ⟨x ∘ e.symm, ?_⟩
  funext i
  have h := congrFun hx (e.symm i)
  dsimp only [F', Function.comp_apply] at h
  simpa only [Equiv.apply_symm_apply] using h

/-- A surjective polynomial readout has no polynomial relation over its coefficient field. -/
theorem algebraicIndependent_of_surjective_eval {σ τ : Type*} [Infinite K]
    (p : τ → MvPolynomial σ K)
    (hp : Function.Surjective (fun x : σ → K => fun j => MvPolynomial.eval x (p j))) :
    AlgebraicIndependent K p := by
  apply algebraicIndependent_iff.mpr
  intro f hf
  apply MvPolynomial.funext
  intro y
  obtain ⟨x, rfl⟩ := hp y
  have h := congrArg (MvPolynomial.eval x) hf
  let e : MvPolynomial σ K →ₐ[K] K := MvPolynomial.aeval x
  change e (MvPolynomial.aeval p f) = e 0 at h
  rw [MvPolynomial.comp_aeval_apply, map_zero] at h
  change MvPolynomial.eval (fun j => MvPolynomial.eval x (p j)) f = 0 at h
  simpa only [map_zero] using h

end Periods

end SkewRibbonThickening.BoundaryResponse
