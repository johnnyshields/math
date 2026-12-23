/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/LetterFreeSolve.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Grid.CoarseSquare
import SkewRestorationClock.Grid.FieldCondition

/-!
# Solutions of linear systems stay in the field of the letters free of `h_S`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof): "All ratio coefficients through `m` belong to `ℚ(h_1, …, h_{S-1})`",
for the coarse input of the trial, which is a solution of the coarse system of `lem:extension`.

The quotients of polynomials free of `h_S` form a subfield `letterFreeField S` of `Frac Λ`
(`LetterFree.inv` supplies inverses).  If a matrix with entries in it has trivial kernel over
`Frac Λ`, it has a left inverse over the subfield; hence every solution `x` of `M x = b` with `b`
in the subfield lies in it (`LetterFree.solution`).  No squareness is needed: only the columns
have to be independent.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators PowerSeries MvPolynomial

namespace LetterFree

variable {S : ℕ+}

theorem inv {x : LambdaField} (hx : LetterFree S x) : LetterFree S x⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero]; exact LetterFree.zero
  obtain ⟨a, b, ha, hb, hb0, e⟩ := hx
  have ha0 : algebraMap Lambda LambdaField a ≠ 0 := by
    rw [← e]; exact mul_ne_zero h0 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hb0)
  have ha0' : a ≠ 0 := fun h => ha0 (by rw [h, map_zero])
  refine ⟨b, a, hb, ha, ha0', ?_⟩
  rw [← e]
  field_simp

end LetterFree

/-- The quotients of polynomials free of `h_S`, as a subfield of `Frac Λ`. -/
def letterFreeField (S : ℕ+) : Subfield LambdaField where
  carrier := {x | LetterFree S x}
  zero_mem' := LetterFree.zero
  one_mem' := LetterFree.one
  add_mem' := fun hx hy => hx.add hy
  neg_mem' := fun hx => hx.neg
  mul_mem' := fun hx hy => hx.mul hy
  inv_mem' := fun _ hx => hx.inv


namespace LetterFree

variable {S : ℕ+} {ι E : Type*} [Fintype ι] [Fintype E]

/-- **A solution of a system with coefficients free of `h_S` and independent columns is free of
`h_S`.**  If every entry of `M` and of `b` is a quotient free of `h_S` and `M` has trivial kernel
over `Frac Λ`, every solution `x` of `M x = b` has entries free of `h_S`. -/
theorem solution (M : Matrix E ι LambdaField) (hM : ∀ e i, LetterFree S (M e i))
    (hinj : Function.Injective M.mulVec) {b : E → LambdaField} (hb : ∀ e, LetterFree S (b e))
    {x : ι → LambdaField} (hx : M.mulVec x = b) (i : ι) : LetterFree S (x i) := by
  classical
  let Q := letterFreeField S
  let MQ : Matrix E ι Q := Matrix.of fun e i => ⟨M e i, hM e i⟩
  let bQ : E → Q := fun e => ⟨b e, hb e⟩
  have hval : ∀ v : ι → Q, ∀ e, ((MQ.mulVec v) e : LambdaField) =
      M.mulVec (fun i => (v i : LambdaField)) e := by
    intro v e
    simp [Matrix.mulVec, dotProduct, MQ]
  have hker : LinearMap.ker (Matrix.mulVecLin MQ) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro v w hvw
    have h1 : M.mulVec (fun i => (v i : LambdaField)) =
        M.mulVec (fun i => (w i : LambdaField)) := by
      funext e
      rw [← hval, ← hval]
      exact congrArg (fun y : E → Q => (y e : LambdaField)) hvw
    have h2 := hinj h1
    funext i
    exact Subtype.ext (congrFun h2 i)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin MQ) hker
  set N : Matrix ι E Q := LinearMap.toMatrix' g with hN
  have hgN : ∀ v, g v = N.mulVec v := fun v => by
    rw [hN, LinearMap.toMatrix'_mulVec]
  have hleft : ∀ v : ι → Q, N.mulVec (MQ.mulVec v) = v := by
    intro v
    rw [← hgN]
    exact LinearMap.congr_fun hg v
  have hNM : N * MQ = 1 := by
    ext a c
    have := congrFun (hleft (Pi.single c 1)) a
    rw [Matrix.mulVec_mulVec] at this
    rw [Matrix.mulVec_single_one] at this
    simpa [Matrix.col_apply, Pi.single_apply, Matrix.one_apply, eq_comm] using this
  have hxi : (N.mulVec bQ i : LambdaField) = x i := by
    have hb' : ∀ e, b e = ∑ j, M e j * x j := fun e => by
      rw [← hx]; rfl
    have e1 : (N.mulVec bQ i : LambdaField) = ∑ e, (N i e : LambdaField) * b e := by
      simp [Matrix.mulVec, dotProduct, bQ]
    rw [e1]
    simp_rw [hb', Finset.mul_sum]
    rw [Finset.sum_comm]
    have e2 : ∀ j, ∑ e, (N i e : LambdaField) * (M e j * x j) =
        ((N * MQ) i j : LambdaField) * x j := fun j => by
      rw [Matrix.mul_apply]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [MQ, Matrix.of_apply]
      ring
    simp_rw [e2, hNM, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [← hxi]
  exact (N.mulVec bQ i).2

end LetterFree


/-- **The coarse input has low coefficients.**  Let `l` be a coarse input with `l(0) = 1`, supported
on the flags `Y` below `q`, with `H_c l` vanishing at the flags `X`.  If the coefficients of `H_c`
through `q` are free of `h_S` and the truncated coarse square (rows `X`, columns `Y`) has trivial
kernel, the coefficients of `l` through `q` are free of `h_S`. -/
theorem lowCoeffs_coarse_input {S : ℕ+} {q : ℕ} {Y X : Finset ℕ} {Hc l : LambdaField⟦X⟧}
    (hY : ∀ y ∈ Y, 1 ≤ y ∧ y ≤ q) (hX : ∀ e ∈ X, e ≤ q) (hHc : LowCoeffs S q Hc)
    (hl0 : coeff 0 l = 1) (hlY : ∀ j, 1 ≤ j → j ≤ q → j ∉ Y → coeff j l = 0)
    (hlX : ∀ e ∈ X, coeff e (Hc * l) = 0) (hns : CoarseNonsingular Hc Y X) :
    LowCoeffs S q l := by
  classical
  have hsol : ∀ y : Y, LetterFree S (coeff (y : ℕ) l) := by
    refine LetterFree.solution (S := S) (coarseSquare Hc Y X) ?_ hns
      (b := fun e => -coeff (e : ℕ) Hc) ?_ (x := fun y => coeff (y : ℕ) l) ?_
    · intro e y
      simp only [coarseSquare, Matrix.of_apply]
      split_ifs with h
      · exact hHc _ (by have := hX e e.2; omega)
      · exact LetterFree.zero
    · intro e
      exact (hHc _ (hX e e.2)).neg
    · funext e
      have h1 := hlX e e.2
      rw [mul_comm, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
      have h2 : ∑ k ∈ Finset.range ((e : ℕ) + 1), coeff k l * coeff ((e : ℕ) - k) Hc =
          coeff 0 l * coeff ((e : ℕ) - 0) Hc +
            ∑ k ∈ Y.filter (· ≤ (e : ℕ)), coeff k l * coeff ((e : ℕ) - k) Hc := by
        have hnot : 0 ∉ Y.filter (· ≤ (e : ℕ)) := fun h => by
          have := hY 0 (Finset.mem_filter.1 h).1; omega
        rw [← Finset.sum_insert hnot (f := fun k => coeff k l * coeff ((e : ℕ) - k) Hc)]
        symm
        refine Finset.sum_subset ?_ ?_
        · intro k hk
          rcases Finset.mem_insert.1 hk with rfl | hk
          · simp
          · have := Finset.mem_filter.1 hk
            exact Finset.mem_range.2 (by omega)
        · intro k hk hk'
          have hke : k ≤ (e : ℕ) := by have := Finset.mem_range.1 hk; omega
          have hk1 : 1 ≤ k := by
            by_contra h
            have : k = 0 := by omega
            exact hk' (by rw [this]; exact Finset.mem_insert_self _ _)
          have hkY : k ∉ Y := fun h => hk' (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h, hke⟩))
          have := hlY k hk1 (by have := hX e e.2; omega) hkY
          simp [this]
      rw [h2, hl0, one_mul, Nat.sub_zero] at h1
      have h3 : (coarseSquare Hc Y X).mulVec (fun y : Y => coeff (y : ℕ) l) e =
          ∑ k ∈ Y.filter (· ≤ (e : ℕ)), coeff k l * coeff ((e : ℕ) - k) Hc := by
        simp only [Matrix.mulVec, dotProduct, coarseSquare, Matrix.of_apply]
        rw [Finset.sum_filter, ← Finset.sum_coe_sort Y]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp [mul_comm]
      rw [h3]
      linear_combination h1
  intro j hj
  by_cases h0 : j = 0
  · rw [h0, hl0]; exact LetterFree.one
  by_cases hjY : j ∈ Y
  · exact hsol ⟨j, hjY⟩
  · rw [hlY j (by omega) hj hjY]; exact LetterFree.zero

end SkewRestorationClock.Grid
