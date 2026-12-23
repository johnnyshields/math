/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# A zero block of a matrix with square diagonal blocks forces a zero block of its inverse

If \(M\) has an inverse \(N\), rows are split by a predicate \(p\) and columns by \(q\), the block
of \(M\) on rows satisfying \(p\) and columns failing \(q\) is zero, and the two diagonal blocks
are square, then \(N\) has zero block on rows failing \(p\) and columns satisfying \(q\).  This is
the block lower triangular shape of a cap at a square component.
-/

namespace SkewRestorationBash

open Matrix

namespace BlockInverse

variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Field K]

omit [DecidableEq κ] in
/-- A row vector supported on the \(p\)-rows whose product with \(M\) vanishes on the
\(q\)-columns is zero. -/
theorem left_inj (M : Matrix ι κ K) (N : Matrix κ ι K) (h1 : M * N = 1)
    (p : ι → Prop) (q : κ → Prop) (hz : ∀ i j, p i → ¬ q j → M i j = 0)
    (u : ι → K) (hu : ∀ r, ¬ p r → u r = 0) (hq : ∀ j, q j → (u ᵥ* M) j = 0) : u = 0 := by
  classical
  have hM : u ᵥ* M = 0 := by
    funext j
    by_cases h : q j
    · exact hq j h
    · simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hp : p i
      · rw [hz i j hp h, mul_zero]
      · rw [hu i hp, zero_mul]
  have := congrArg (fun v => v ᵥ* N) hM
  simp only [Matrix.vecMul_vecMul, h1, Matrix.vecMul_one, Matrix.zero_vecMul] at this
  exact this

omit [DecidableEq κ] in
/-- With square diagonal blocks, every prescription on the \(q\)-columns is the product of a
vector supported on the \(p\)-rows with \(M\). -/
theorem exists_supported (M : Matrix ι κ K) (N : Matrix κ ι K) (h1 : M * N = 1)
    (p : ι → Prop) (q : κ → Prop) [DecidablePred p] [DecidablePred q] (hz : ∀ i j, p i → ¬ q j → M i j = 0)
    (hcard : Fintype.card {i // p i} = Fintype.card {j // q j}) (w : {j // q j} → K) :
    ∃ u : ι → K, (∀ r, ¬ p r → u r = 0) ∧ ∀ j : {j // q j}, (u ᵥ* M) j.val = w j := by
  classical
  let M' : Matrix {i // p i} {j // q j} K := M.submatrix Subtype.val Subtype.val
  let ext (v : {i // p i} → K) : ι → K := fun r => if h : p r then v ⟨r, h⟩ else 0
  have hext : ∀ (v : {i // p i} → K) (j : κ) (hj : q j),
      (ext v ᵥ* M) j = (v ᵥ* M') ⟨j, hj⟩ := by
    intro v j hj
    simp only [Matrix.vecMul, dotProduct, ext, M', Matrix.submatrix_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype p]
    have h0 : ∑ x : {x // ¬ p x}, (if h : p x.val then v ⟨x.val, h⟩ else 0) * M x.val j = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [x.property]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun x _ => by simp [x.property]
  have hinj : Function.Injective (Matrix.vecMulLinear M') := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : v ᵥ* M' = 0 := hv
    have := left_inj M N h1 p q hz (ext v) (fun r hr => by simp [ext, hr])
      (fun j hj => by rw [hext v j hj, hv']; rfl)
    funext i
    have := congrFun this i.val
    simpa [ext, i.property] using this
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := Matrix.vecMulLinear M') (by simp [Module.finrank_fintype_fun_eq_card, hcard])).mp hinj
  obtain ⟨v, hv⟩ := hsurj w
  refine ⟨ext v, fun r hr => by simp [ext, hr], fun j => ?_⟩
  rw [hext v j.val j.property]
  exact congrFun hv j

/-- The zero block of the inverse. -/
theorem inverse_zero_block (M : Matrix ι κ K) (N : Matrix κ ι K) (h1 : M * N = 1)
    (h2 : N * M = 1) (p : ι → Prop) (q : κ → Prop) [DecidablePred p] [DecidablePred q] (hz : ∀ i j, p i → ¬ q j → M i j = 0)
    (hcard : Fintype.card {i // p i} = Fintype.card {j // q j}) :
    ∀ a r, q a → ¬ p r → N a r = 0 := by
  classical
  intro a r ha hr
  -- the row `a` of `N`, restricted to the rows failing `p`
  let v : ι → K := fun i => if p i then 0 else N a i
  have hv : ∀ i, ¬ p i → v i = N a i := fun i hi => by simp [v, hi]
  -- the product of `v` with `M` on the columns failing `q`
  have hprod : ∀ j, ¬ q j → (v ᵥ* M) j = 0 := by
    intro j hj
    have hfull : (N a ᵥ* M) j = 0 := by
      have : (N a ᵥ* M) j = (N * M) a j := by
        simp [Matrix.vecMul, dotProduct, Matrix.mul_apply]
      rw [this, h2, Matrix.one_apply_ne (fun e => hj (by rw [← e]; exact ha))]
    rw [← hfull]
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hp : p i
    · simp [v, hp, hz i j hp hj]
    · simp [v, hp]
  -- cancel against a supported vector matching the product on the `q` columns
  obtain ⟨u, hu, hmatch⟩ := exists_supported M N h1 p q hz hcard
    (fun j => -(v ᵥ* M) j.val)
  have hsum : (u + v) = 0 := by
    refine left_inj M N h1 (fun _ => True) (fun _ => True) (fun _ _ _ h => absurd trivial h)
      (u + v) (fun _ h => absurd trivial h) (fun j _ => ?_)
    rw [Matrix.add_vecMul]
    by_cases hj : q j
    · have := hmatch ⟨j, hj⟩
      simp only at this
      simp [this]
    · have hu0 : (u ᵥ* M) j = 0 := by
        simp only [Matrix.vecMul, dotProduct]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hp : p i
        · rw [hz i j hp hj, mul_zero]
        · rw [hu i hp, zero_mul]
      simp [hu0, hprod j hj]
  have := congrFun hsum r
  simp only [Pi.add_apply, Pi.zero_apply, hu r hr, zero_add] at this
  rw [← hv r hr]
  exact this


/-- The diagonal block of the inverse on the complementary predicates is the inverse of the
diagonal block: the block from \(c\) of \(M\) multiplies the block from \(c\) of \(N\) to the
identity, on both sides. -/
theorem lower_block_inverse (M : Matrix ι κ K) (N : Matrix κ ι K) (h1 : M * N = 1)
    (h2 : N * M = 1) (p : ι → Prop) (q : κ → Prop) [DecidablePred p] [DecidablePred q]
    (hz : ∀ i j, p i → ¬ q j → M i j = 0)
    (hcard : Fintype.card {i // p i} = Fintype.card {j // q j}) :
    M.submatrix (fun i : {i // ¬ p i} => i.val) (fun j : {j // ¬ q j} => j.val) *
        N.submatrix (fun j : {j // ¬ q j} => j.val) (fun i : {i // ¬ p i} => i.val) = 1 ∧
      N.submatrix (fun j : {j // ¬ q j} => j.val) (fun i : {i // ¬ p i} => i.val) *
        M.submatrix (fun i : {i // ¬ p i} => i.val) (fun j : {j // ¬ q j} => j.val) = 1 := by
  have hN0 := inverse_zero_block M N h1 h2 p q hz hcard
  constructor
  · ext r r'
    have h := congrFun (congrFun h1 r.val) r'.val
    simp only [Matrix.mul_apply, Matrix.submatrix_apply] at h ⊢
    rw [← Fintype.sum_subtype_add_sum_subtype q] at h
    have h0 : ∑ j : {j // q j}, M r.val j.val * N j.val r'.val = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hN0 j.val r'.val j.property r'.property, mul_zero]
    rw [h0, zero_add] at h
    rw [h]
    simp only [Matrix.one_apply, Subtype.ext_iff]
  · ext j j'
    have h := congrFun (congrFun h2 j.val) j'.val
    simp only [Matrix.mul_apply, Matrix.submatrix_apply] at h ⊢
    rw [← Fintype.sum_subtype_add_sum_subtype p] at h
    have h0 : ∑ i : {i // p i}, N j.val i.val * M i.val j'.val = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hz i.val j'.val i.property j'.property, mul_zero]
    rw [h0, zero_add] at h
    rw [h]
    simp only [Matrix.one_apply, Subtype.ext_iff]

end BlockInverse

end SkewRestorationBash
