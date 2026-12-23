-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/SchurCurrent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/SchurCurrent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/SchurCurrent.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LiveCrossing
import SkewRibbonRecognition.Comparison.Defs

/-!
# The effective current between sources with different coarse flags

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:effective-current`, `ph:source-chart`).

Two sources `[[A₁, B₁], [C₁, D]]` and `[[A₂, B₂], [C₂, D]]` share the fixed block `D` and the
fixed raised block `K₂₂`, but their coarse rows and columns, hence `A`, `B`, `C`, may differ.
Equal whole determinants (a unit) and equal raised traces give equal coarse currents
`tr (adj S₁ · W₁ K₁ U₁) = tr (adj S₂ · W₂ K₂ U₂)`, `S = A - B D⁻¹ C` (`trace_adjugate_schur_eq`).
The common fixed trace `tr (D⁻¹ K₂₂)` cancels as a whole, and so does `det D`.

On a source of a quotient series `H = P / G` whose shifted records `z^{k r} G` sit on the source
columns and whose numerator vanishes at the fixed rows the records meet, the Schur complement is
read off the numerator: `S_{j k} = [c_k ≤ x_j] P_{x_j - c_k}` (`schur_record`).  This is the
coarse Toeplitz determinant of `ph:source-chart`.

* `trace_adjugate_schur_eq`: the coarse current from the raised current.
* `trace_inv_fromBlocks`, `trace_inv_schur_eq`, `trace_inv_submatrix`: the same in normalized
  form `tr (M⁻¹ K)`, which a common reindexing of rows and columns leaves unchanged, so no sorting
  sign enters.
* `trace_inv_map`, `trace_inv_map_eq`, `trace_inv_smul`: `ph:current` carried through any ring map
  `φ : Λ → F` to a field, and invariance under a common unit scaling (a chart whose constant letter
  is not `1`).
* `trace_keyed`: a trace against a value-keyed matrix as a sum over candidate values.
* `schur_record`: the Schur complement on a source of a quotient series.
* `grade_current_series`: the first grade of a vanishing current in `R⟦ε⟧`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

section Algebra

variable {K : Type*} [CommRing K] {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
  [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n]

omit [Fintype m₁] [DecidableEq m₁] in
/-- The compression of the source itself is its Schur complement. -/
theorem compress_self (A : Matrix m₁ m₁ K) (B : Matrix m₁ n K) (C : Matrix n m₁ K)
    (D D' : Matrix n n K) (hD : D * D' = 1) :
    compress B C D' A B C D = A - B * D' * C := by
  unfold compress
  have : B * D' * D * D' * C = B * D' * C := by
    rw [Matrix.mul_assoc B D' D, mul_eq_one_comm.mp hD, Matrix.mul_one]
  rw [this]
  abel

/-- The whole determinant is `det D · det S`. -/
theorem det_fromBlocks_schur (A : Matrix m₁ m₁ K) (B : Matrix m₁ n K) (C : Matrix n m₁ K)
    (D D' : Matrix n n K) (hD : D * D' = 1) :
    (fromBlocks A B C D).det = D.det * (A - B * D' * C).det := by
  let _ : Invertible D := ⟨D', mul_eq_one_comm.mp hD, hD⟩
  rw [det_fromBlocks₂₂]
  rfl

/-- **The coarse current from the raised current.**  Two sources with a common fixed block `D`
(inverted by `D'`) and a common fixed raised block `K₂₂`, whose whole determinants are equal and a
unit and whose raised traces are equal, have equal coarse currents against the adjugates of their
Schur complements. -/
theorem trace_adjugate_schur_eq (A₁ : Matrix m₁ m₁ K) (B₁ : Matrix m₁ n K) (C₁ : Matrix n m₁ K)
    (A₂ : Matrix m₂ m₂ K) (B₂ : Matrix m₂ n K) (C₂ : Matrix n m₂ K) (D D' : Matrix n n K)
    (hD : D * D' = 1) (K11₁ : Matrix m₁ m₁ K) (K12₁ : Matrix m₁ n K) (K21₁ : Matrix n m₁ K)
    (K11₂ : Matrix m₂ m₂ K) (K12₂ : Matrix m₂ n K) (K21₂ : Matrix n m₂ K) (K22 : Matrix n n K)
    (hdet : (fromBlocks A₁ B₁ C₁ D).det = (fromBlocks A₂ B₂ C₂ D).det)
    (hu : IsUnit (fromBlocks A₁ B₁ C₁ D).det)
    (hcur : trace (adjugate (fromBlocks A₁ B₁ C₁ D) * fromBlocks K11₁ K12₁ K21₁ K22)
      = trace (adjugate (fromBlocks A₂ B₂ C₂ D) * fromBlocks K11₂ K12₂ K21₂ K22)) :
    trace (adjugate (A₁ - B₁ * D' * C₁) * compress B₁ C₁ D' K11₁ K12₁ K21₁ K22)
      = trace (adjugate (A₂ - B₂ * D' * C₂) * compress B₂ C₂ D' K11₂ K12₂ K21₂ K22) := by
  set S₁ := A₁ - B₁ * D' * C₁
  set S₂ := A₂ - B₂ * D' * C₂
  have e₁ := det_fromBlocks_schur A₁ B₁ C₁ D D' hD
  have e₂ := det_fromBlocks_schur A₂ B₂ C₂ D D' hD
  have hDu : IsUnit D.det := by
    have := congrArg det hD
    rw [det_mul, det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hS₁ : IsUnit S₁.det := isUnit_of_mul_isUnit_right (e₁ ▸ hu)
  have hS₂ : IsUnit S₂.det := isUnit_of_mul_isUnit_right (e₂ ▸ hdet ▸ hu)
  have hSS : S₁.det = S₂.det := by
    have := e₁.symm.trans (hdet.trans e₂)
    exact hDu.mul_left_cancel this
  have i₁ : S₁ * S₁⁻¹ = 1 := mul_nonsing_inv _ hS₁
  have i₂ : S₂ * S₂⁻¹ = 1 := mul_nonsing_inv _ hS₂
  rw [trace_adjugate_fromBlocks A₁ B₁ C₁ D D' S₁⁻¹ hD i₁,
    trace_adjugate_fromBlocks A₂ B₂ C₂ D D' S₂⁻¹ hD i₂, ← hdet] at hcur
  have h := add_right_cancel (hu.mul_left_cancel hcur)
  rw [adjugate_eq_det_smul_of_mul_eq_one i₁, adjugate_eq_det_smul_of_mul_eq_one i₂, smul_mul_assoc,
    smul_mul_assoc, trace_smul, trace_smul, h, hSS]

/-- **The normalized raised trace of a block source.**  With `D D' = 1` and an invertible Schur
complement, `tr (M⁻¹ K) = tr (S⁻¹ · W K U) + tr (D' K₂₂)`. -/
theorem trace_inv_fromBlocks (A : Matrix m₁ m₁ K) (B : Matrix m₁ n K) (C : Matrix n m₁ K)
    (D D' : Matrix n n K) (hD : D * D' = 1) (hS : IsUnit (A - B * D' * C).det)
    (K11 : Matrix m₁ m₁ K) (K12 : Matrix m₁ n K) (K21 : Matrix n m₁ K) (K22 : Matrix n n K) :
    trace ((fromBlocks A B C D)⁻¹ * fromBlocks K11 K12 K21 K22)
      = trace ((A - B * D' * C)⁻¹ * compress B C D' K11 K12 K21 K22) + trace (D' * K22) := by
  have hS' : (A - B * D' * C) * (A - B * D' * C)⁻¹ = 1 := mul_nonsing_inv _ hS
  have h1 := fromBlocks_mul_blockInv A B C D D' _ hD hS'
  rw [inv_eq_right_inv h1]
  unfold blockInv compress
  rw [fromBlocks_multiply, trace_fromBlocks']
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul,
    trace_add, trace_sub, trace_neg]
  set S' := (A - B * D' * C)⁻¹
  have c1 : trace (D' * C * S' * K12) = trace (S' * (K12 * D' * C)) := by
    have := Matrix.trace_mul_comm (D' * C) (S' * K12)
    simpa [Matrix.mul_assoc] using this
  have c2 : trace (D' * C * S' * B * D' * K22) = trace (S' * (B * D' * K22 * D' * C)) := by
    have := Matrix.trace_mul_comm (D' * C) (S' * B * D' * K22)
    simpa [Matrix.mul_assoc] using this
  simp only [Matrix.mul_assoc] at c1 c2 ⊢
  rw [c1, c2]
  ring

/-- **The normalized coarse current.**  Two block sources with a common fixed block `D` and a
common fixed raised block `K₂₂`, with invertible Schur complements and equal normalized raised
traces `tr (M⁻¹ K)`, have equal normalized coarse currents `tr (S⁻¹ · W K U)`.  No sign enters:
a common reindexing of rows and columns leaves `tr (M⁻¹ K)` unchanged. -/
theorem trace_inv_schur_eq (A₁ : Matrix m₁ m₁ K) (B₁ : Matrix m₁ n K) (C₁ : Matrix n m₁ K)
    (A₂ : Matrix m₂ m₂ K) (B₂ : Matrix m₂ n K) (C₂ : Matrix n m₂ K) (D D' : Matrix n n K)
    (hD : D * D' = 1) (hS₁ : IsUnit (A₁ - B₁ * D' * C₁).det)
    (hS₂ : IsUnit (A₂ - B₂ * D' * C₂).det) (K11₁ : Matrix m₁ m₁ K) (K12₁ : Matrix m₁ n K)
    (K21₁ : Matrix n m₁ K) (K11₂ : Matrix m₂ m₂ K) (K12₂ : Matrix m₂ n K) (K21₂ : Matrix n m₂ K)
    (K22 : Matrix n n K)
    (hcur : trace ((fromBlocks A₁ B₁ C₁ D)⁻¹ * fromBlocks K11₁ K12₁ K21₁ K22)
      = trace ((fromBlocks A₂ B₂ C₂ D)⁻¹ * fromBlocks K11₂ K12₂ K21₂ K22)) :
    trace ((A₁ - B₁ * D' * C₁)⁻¹ * compress B₁ C₁ D' K11₁ K12₁ K21₁ K22)
      = trace ((A₂ - B₂ * D' * C₂)⁻¹ * compress B₂ C₂ D' K11₂ K12₂ K21₂ K22) := by
  rw [trace_inv_fromBlocks _ _ _ _ _ hD hS₁, trace_inv_fromBlocks _ _ _ _ _ hD hS₂] at hcur
  exact add_right_cancel hcur

/-- **The normalized trace is invariant under a common reindexing.** -/
theorem trace_inv_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (M N : Matrix ι ι K) (er ec : κ ≃ ι) :
    trace ((M.submatrix er ec)⁻¹ * N.submatrix er ec) = trace (M⁻¹ * N) := by
  rw [inv_submatrix_equiv, submatrix_mul_equiv]
  simp only [trace, diag, submatrix_apply]
  exact ec.sum_comp fun i => (M⁻¹ * N) i i

/-- **A trace against a value-keyed matrix.**  For a square matrix `S` on `ι` with row values `xv`
and column values `yv`, injective, inside the candidate lists `jx`, `ky` on `m` (also injective),
`tr (S · X) = ∑_{j, k} keyed(S)(jx j, ky k) X(jx j, ky k)` when `X i i' = F (yv i) (xv i')`. -/
theorem trace_keyed {ι m : Type*} [Fintype ι] [Fintype m] {α : Type*}
    [DecidableEq α] (S : Matrix ι ι K) (xv yv : ι → α) (jx ky : m → α)
    (hxv : Function.Injective xv) (hyv : Function.Injective yv) (hjx : Function.Injective jx)
    (hky : Function.Injective ky) (hx : ∀ i, ∃ j, jx j = xv i) (hy : ∀ i, ∃ k, ky k = yv i)
    (F : α → α → K) :
    trace (S * Matrix.of fun i i' => F (yv i) (xv i'))
      = ∑ j, ∑ k, (if h : ∃ i, xv i = jx j then
          if h' : ∃ i', yv i' = ky k then S h.choose h'.choose else 0 else 0) *
        F (ky k) (jx j) := by
  classical
  simp only [trace, diag, mul_apply, of_apply]
  -- reindex a sum over `ι` by the candidates
  have reidx : ∀ (v : ι → α) (w : m → α), Function.Injective v → Function.Injective w →
      (∀ i, ∃ j, w j = v i) → ∀ f : ι → K,
        ∑ i, f i = ∑ j, if h : ∃ i, v i = w j then f h.choose else 0 := by
    intro v w hv hw hvw f
    refine Fintype.sum_of_injective (fun i => (hvw i).choose)
      (fun i i' h => hv (((hvw i).choose_spec.symm.trans (congrArg w h)).trans
        (hvw i').choose_spec)) f _
      (fun j hj => dite_eq_right fun ⟨i, hi⟩ => hj ⟨i, hw ((hvw i).choose_spec.trans hi)⟩)
      (fun i => ?_)
    have h : ∃ i', v i' = w (hvw i).choose := ⟨i, (hvw i).choose_spec.symm⟩
    rw [dite_eq_left h, hv (h.choose_spec.trans (hvw i).choose_spec)]
  have hxs := reidx xv jx hxv hjx hx
  have hys := reidx yv ky hyv hky hy
  rw [hxs]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [hys]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h'
    · rw [h.choose_spec, h'.choose_spec]
    · rw [zero_mul]
  · rw [Finset.sum_eq_zero fun k _ => by rw [zero_mul]]

end Algebra

section Lambda

open SkewGluing

variable {F : Type*} [Field F]

/-- The normalized trace of an image matrix is the image of the raised trace over the image of the
determinant. -/
theorem trace_inv_map {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Lambda →+* F)
    (A K' : Matrix ι ι Lambda) :
    trace ((A.map φ)⁻¹ * K'.map φ) = (φ A.det)⁻¹ * φ (trace (adjugate A * K')) := by
  have hd : (A.map φ).det = φ A.det := (RingHom.map_det φ A).symm
  have ha : (A.map φ).adjugate = (A.adjugate).map φ := (RingHom.map_adjugate φ A).symm
  rw [inv_def, hd, ha, smul_mul_assoc, trace_smul, smul_eq_mul, Ring.inverse_eq_inv']
  congr 1
  rw [← Matrix.map_mul]
  simp only [trace, diag, map_apply, map_sum]

/-- **`ph:current` in normalized form at any point.**  Under a ring map `φ` from `Λ` to a field
at which the common whole function is nonzero, equal raised currents give equal normalized
traces `tr (φ(A)⁻¹ φ(K_Q))`. -/
theorem trace_inv_map_eq {n n' : ℕ} (φ : Lambda →+* F) (P : Profile n) (P' : Profile n') (Q : ℤ)
    (hT : raisedTrace P Q = raisedTrace P' Q) (hs : P.schur = P'.schur) :
    trace (((Comparison.jtMatrix P 0).map φ)⁻¹ * (Comparison.jtMatrix P Q).map φ)
      = trace (((Comparison.jtMatrix P' 0).map φ)⁻¹ * (Comparison.jtMatrix P' Q).map φ) := by
  rw [trace_inv_map, trace_inv_map, det_jtMatrix_zero, det_jtMatrix_zero, hs]
  unfold raisedTrace at hT
  rw [hT]

/-- A common unit scaling of a matrix and its raised companion leaves the normalized trace
unchanged. -/
theorem trace_inv_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : F) (hc : c ≠ 0)
    (A K' : Matrix ι ι F) : trace ((c • A)⁻¹ * (c • K')) = trace (A⁻¹ * K') := by
  by_cases h : IsUnit A.det
  · have : Invertible c := invertibleOfNonzero hc
    rw [inv_smul _ _ h, smul_mul_assoc, mul_smul_comm, smul_smul, invOf_mul_self, one_smul]
  · have h' : ¬ IsUnit (c • A).det := fun hu => by
      rw [det_smul] at hu
      exact h (isUnit_of_mul_isUnit_right hu)
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', Matrix.zero_mul,
      Matrix.zero_mul]

end Lambda

section Record

open PowerSeries

variable {K : Type*} [CommRing K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

omit [Fintype m] in
/-- **The Schur complement on a source of a quotient series.**  On a source of `H` with `G H = P`,
if for every coarse column `k₀` the shifted record `z^{c k₀} G` sits on the source columns with
coarse part `e_{k₀}` and the numerator vanishes at every fixed row it meets, then the Schur
complement is `S_{j k} = [c_k ≤ x_j] P_{x_j - c_k}`. -/
theorem schur_record [Finite m] (G H P : K⟦X⟧) (hP : G * H = P) (xc : m → ℕ) (xf : n → ℕ)
    (yc : m → ℕ) (yf : n → ℕ) (hinj : Function.Injective (colVal yc yf)) (c : m → ℕ)
    (hcoarse : ∀ k₀ k, shiftCoeff G (c k₀) (yc k) = if k = k₀ then 1 else 0)
    (hY : ∀ k₀ m', coeff m' G ≠ 0 → ∃ z, colVal yc yf z = c k₀ + m')
    (hfix : ∀ k₀ p, c k₀ ≤ xf p → coeff (xf p - c k₀) P = 0)
    (D' : Matrix n n K) (hD : (Matrix.of fun p q => hEntry H (xf p) (yf q)) * D' = 1) (j k : m) :
    ((Matrix.of fun j k => hEntry H (xc j) (yc k)) -
        (Matrix.of fun j q => hEntry H (xc j) (yf q)) * D' *
          (Matrix.of fun p k => hEntry H (xf p) (yc k))) j k
      = if c k ≤ xc j then coeff (xc j - c k) P else 0 := by
  have := Fintype.ofFinite m
  have h := column_record G H P hP xc xf yc yf hinj 0 (c k) k (hcoarse k) (hY k) (hfix k) D' hD j
  simp only [zero_add] at h
  rw [compress_self _ _ _ _ D' hD] at h
  rw [h, sub_eq_self]
  refine Finset.sum_eq_zero fun p _ => ?_
  split_ifs with hp
  · rw [hfix k p hp, mul_zero]
  · rw [mul_zero]

end Record

section Grade

variable {R : Type*} [CommRing R] {ι κ : Type*}

/-- **The first grade of a vanishing current, in power series.**  If
`∑_{j,k} A_{jk} W_{jk} = 0` in `R⟦ε⟧` and every `A_{jk}` vanishes below the grade `μ`, then
`∑_{j,k} [ε^μ] A_{jk} · [ε^0] W_{jk} = 0`: only the grade-zero part of `W` meets the first grade
of the array. -/
theorem grade_current_series (s : Finset ι) (t : Finset κ) (A W : ι → κ → PowerSeries R) (μ : ℕ)
    (hcur : ∑ j ∈ s, ∑ k ∈ t, A j k * W j k = 0)
    (hlow : ∀ j k, ∀ μ' < μ, PowerSeries.coeff μ' (A j k) = 0) :
    ∑ j ∈ s, ∑ k ∈ t, PowerSeries.coeff μ (A j k) * PowerSeries.coeff 0 (W j k) = 0 := by
  have h := congrArg (PowerSeries.coeff μ) hcur
  simp only [map_sum, map_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_eq_zero fun p hp => by
      rw [hlow j k p (Finset.mem_range.1 hp), zero_mul], zero_add, Nat.sub_self]

end Grade

end SkewRibbonRecognition.Comparison
