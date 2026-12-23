/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.BlockToeplitz
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Normalizing the carrier rows of a two-symbol Toeplitz matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the step "Normalizing the ordinary rows by `G⁻¹`
and clearing their identity columns" behind `rt:mixed-source-normalization`.

After the fixed block is eliminated, the carrier rows `0, …, N - 1` meet two kinds of column: a
column of the first kind at copy `k` reads the causal Toeplitz column `a_{j - k}` of the
original-outer string `A`, one of the second kind reads `g_{j - k}` of the missing-row string
`G`.  If the second-kind copies are distinct and `g₀ ≠ 0`, multiplying by the Toeplitz section
of `G⁻¹` turns every second-kind column into a unit vector, and the determinant is
`± g₀^N` times the minor of `(A / G)_{j - k}` on the rows that are not second-kind copies
(`det_twoSymbol`).

* `toeRow φ j k`: the causal Toeplitz entry `φ_{j - k}`, zero for `j < k`.
* `det_toe`: a Toeplitz section has determinant `φ₀^N`.
* `det_twoSymbol`: the reduction.
* `schur_toeplitz`, `det_toeplitz_elim`: the complete elimination of a lower block Toeplitz fixed
  block `T_N(D)` from a matrix whose carrier rows read the causal row symbol `ℓ` and whose string
  columns read causal column symbols `β_c` at copies `κ c`.  The Schur complement is causal
  Toeplitz in the eliminated symbols `α_c - ℓ D⁻¹ β_c`, and the determinant is `det T_N(D)` times
  its determinant.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix

variable {K : Type*} [Field K]

/-- The causal Toeplitz entry `φ_{j - k}`. -/
noncomputable def toeRow {N : ℕ} (φ : K⟦X⟧) (j k : Fin N) : K :=
  if k ≤ j then coeff (j.val - k.val) φ else 0

theorem det_toe (N : ℕ) (φ : K⟦X⟧) :
    (Matrix.of fun j k : Fin N => toeRow φ j k).det = constantCoeff φ ^ N := by
  rw [det_of_isLowerTriangular]
  · simp [toeRow, Finset.prod_const]
  · intro j k hjk
    simp only [Matrix.of_apply, toeRow]
    rw [ite_eq_right]
    intro h
    exact absurd hjk (not_lt.mpr h)

theorem sum_toeRow (N : ℕ) (φ ψ : K⟦X⟧) (j k : Fin N) :
    ∑ m : Fin N, toeRow φ j m * toeRow ψ m k = toeRow (φ * ψ) j k :=
  Comparison.sum_toeplitz N j k φ ψ

theorem toeRow_one {N : ℕ} (j k : Fin N) : toeRow (1 : K⟦X⟧) j k = if j = k then 1 else 0 := by
  unfold toeRow
  by_cases hjk : j = k
  · subst hjk; simp
  · simp only [hjk, ite_false]
    split_ifs with h
    · rw [coeff_one, if_neg]
      intro h0; apply hjk; ext; rw [Fin.le_def] at h; omega
    · rfl

/-- **The two-symbol reduction.**  Let `S` be the `N × N` matrix whose column `c` reads the causal
Toeplitz column of `g` at copy `κ c` when `c` is of the second kind (`isG c`), and that of `a`
otherwise.  If `κ` is injective on the second kind and `g₀ ≠ 0`, then for every matching `e` of
the rows outside the second-kind copies with the first-kind columns,
`det S = ± g₀^N · det ((a g⁻¹)_{x - κ (e x)})`. -/
theorem det_twoSymbol {N : ℕ} (a g : K⟦X⟧) (hg : constantCoeff g ≠ 0) (isG : Fin N → Prop)
    [DecidablePred isG] (κ : Fin N → Fin N)
    (hκ : ∀ c c', isG c → isG c' → κ c = κ c' → c = c')
    (e : {j : Fin N // ∀ c, isG c → κ c ≠ j} ≃ {c : Fin N // ¬ isG c}) :
    ∃ ε : ℤˣ, (Matrix.of fun j c : Fin N =>
        if isG c then toeRow g j (κ c) else toeRow a j (κ c)).det =
      (ε : K) * constantCoeff g ^ N *
        (Matrix.of fun x y : {j : Fin N // ∀ c, isG c → κ c ≠ j} =>
          toeRow (a * g⁻¹) x.1 (κ (e y).1)).det := by
  classical
  set S := Matrix.of fun j c : Fin N => if isG c then toeRow g j (κ c) else toeRow a j (κ c)
  set T := Matrix.of fun j k : Fin N => toeRow g⁻¹ j k
  have hgi : g⁻¹ * g = 1 := PowerSeries.inv_mul_cancel _ hg
  -- the normalized matrix
  set S' := T * S with hS'
  have hS'apply : ∀ j c, S' j c =
      if isG c then (if j = κ c then 1 else 0) else toeRow (a * g⁻¹) j (κ c) := by
    intro j c
    rw [hS', mul_apply]
    by_cases hc : isG c
    · simp only [T, S, Matrix.of_apply, hc, ite_true]
      rw [sum_toeRow, hgi, toeRow_one]
    · simp only [T, S, Matrix.of_apply, hc, ite_false]
      rw [sum_toeRow, mul_comm]
  -- the row and column orders
  let fr : {c : Fin N // isG c} ⊕ {j : Fin N // ∀ c, isG c → κ c ≠ j} → Fin N :=
    Sum.elim (fun c => κ c.1) (fun x => x.1)
  have hfr : Function.Bijective fr := by
    constructor
    · rintro (c | x) (c' | x') h
      · exact congrArg Sum.inl (Subtype.ext (hκ _ _ c.2 c'.2 h))
      · exact absurd h.symm (x'.2 c c.2).symm
      · exact absurd h (x.2 c' c'.2).symm
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro j
      by_cases hj : ∀ c, isG c → κ c ≠ j
      · exact ⟨Sum.inr ⟨j, hj⟩, rfl⟩
      · push Not at hj
        obtain ⟨c, hc, hcj⟩ := hj
        exact ⟨Sum.inl ⟨c, hc⟩, hcj⟩
  let er : {c : Fin N // isG c} ⊕ {j : Fin N // ∀ c, isG c → κ c ≠ j} ≃ Fin N := Equiv.ofBijective fr hfr
  let ec : {c : Fin N // isG c} ⊕ {j : Fin N // ∀ c, isG c → κ c ≠ j} ≃ Fin N := (Equiv.sumCongr (Equiv.refl {c : Fin N // isG c}) e).trans (Equiv.sumCompl isG)
  have hblock : S'.submatrix er ec = fromBlocks 1
      (Matrix.of fun (c : {c : Fin N // isG c}) (x : {j : Fin N // ∀ c, isG c → κ c ≠ j}) => S' (κ c.1) (e x).1) 0
      (Matrix.of fun x y : {j : Fin N // ∀ c, isG c → κ c ≠ j} => toeRow (a * g⁻¹) x.1 (κ (e y).1)) := by
    ext (c | x) (c' | x')
    · simp only [submatrix_apply, fromBlocks_apply₁₁, one_apply]
      change S' (κ c.1) c'.1 = _
      rw [hS'apply, if_pos c'.2]
      by_cases h : c = c'
      · subst h; simp
      · rw [if_neg (fun h' => h (Subtype.ext (hκ _ _ c.2 c'.2 h'))), if_neg h]
    · rfl
    · simp only [submatrix_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
      change S' x.1 c'.1 = 0
      rw [hS'apply, if_pos c'.2, if_neg (fun h => x.2 c' c'.2 h.symm)]
    · simp only [submatrix_apply, fromBlocks_apply₂₂, of_apply]
      change S' x.1 (e x').1 = _
      rw [hS'apply, if_neg (e x').2]
  have hdet : (S'.submatrix er ec).det = (Matrix.of fun x y : {j : Fin N // ∀ c, isG c → κ c ≠ j} =>
      toeRow (a * g⁻¹) x.1 (κ (e y).1)).det := by
    rw [hblock, det_fromBlocks_zero₂₁, det_one, one_mul]
  obtain ⟨σ, hre⟩ : ∃ σ : ℤˣ, (S'.submatrix er ec).det = (σ : K) * S'.det := by
    refine ⟨Equiv.Perm.sign (ec.symm.trans er.symm.symm), ?_⟩
    have := det_reindex er.symm ec.symm S'
    rw [reindex_apply, Equiv.symm_symm, Equiv.symm_symm] at this
    rw [this]; rfl
  have hT : T.det = (constantCoeff g⁻¹) ^ N := det_toe N g⁻¹
  have hgc : constantCoeff g⁻¹ = (constantCoeff g)⁻¹ := by
    rw [PowerSeries.constantCoeff_inv]
  have hS'det : S'.det = (constantCoeff g)⁻¹ ^ N * S.det := by
    rw [hS', det_mul, hT, hgc]
  refine ⟨σ⁻¹, ?_⟩
  have hgN : (constantCoeff g) ^ N ≠ 0 := pow_ne_zero _ hg
  rw [← hdet, hre, hS'det]
  rcases Int.units_eq_one_or σ with hs | hs <;> subst hs <;> simp <;> field_simp

/-! ### Elimination of a block Toeplitz fixed block -/

section Elim

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of a block Toeplitz system: fixed rows and columns `Fin N × ι` carrying `T_N(D)`,
`N` carrier rows reading the row symbol `ℓ`, and string columns `c` at copies `κ c` reading the
column symbol `β c` on the fixed rows and the scalar symbol `α c` on the carrier rows. -/
noncomputable def toeSystem {N : ℕ} {σ : Type*} (D : Matrix ι ι K⟦X⟧) (ℓ : ι → K⟦X⟧)
    (β : σ → ι → K⟦X⟧) (α : σ → K⟦X⟧) (κ : σ → Fin N) :
    Matrix ((Fin N × ι) ⊕ Fin N) ((Fin N × ι) ⊕ σ) K :=
  fromBlocks (Comparison.toeplitzSection N D)
    (Matrix.of fun p c => toeRow (β c p.2) p.1 (κ c))
    (Matrix.of fun x q => toeRow (ℓ q.2) x q.1)
    (Matrix.of fun x c => toeRow (α c) x (κ c))

/-- **The Schur complement of a block Toeplitz fixed block is Toeplitz.** -/
theorem schur_toeplitz {N : ℕ} {σ : Type*} (D : Matrix ι ι K⟦X⟧) (hD : IsUnit D.det)
    (ℓ : ι → K⟦X⟧) (β : σ → ι → K⟦X⟧) (κ : σ → Fin N) (x : Fin N) (c : σ) :
    ((Matrix.of fun x q => toeRow (ℓ q.2) x q.1 : Matrix (Fin N) (Fin N × ι) K) *
        (Comparison.toeplitzSection N D)⁻¹ *
        (Matrix.of fun p c => toeRow (β c p.2) p.1 (κ c) : Matrix (Fin N × ι) σ K)) x c =
      toeRow (∑ a, ∑ b, ℓ a * D⁻¹ a b * β c b) x (κ c) := by
  classical
  rw [Comparison.toeplitzSection_inv N D hD]
  -- view the row and column symbols as one-row and one-column matrices
  set Lm : Matrix Unit ι K⟦X⟧ := Matrix.of fun _ q => ℓ q
  set Bm : Matrix ι Unit K⟦X⟧ := Matrix.of fun q _ => β c q
  have hL : ∀ (x : Fin N) (q : Fin N × ι),
      toeRow (ℓ q.2) x q.1 = Comparison.toeplitzSection N Lm (x, ()) q := by
    intro x q; rw [Comparison.toeplitzSection_apply]; rfl
  have hB : ∀ p : Fin N × ι,
      toeRow (β c p.2) p.1 (κ c) = Comparison.toeplitzSection N Bm p (κ c, ()) := by
    intro p; rw [Comparison.toeplitzSection_apply]; rfl
  have key : (Comparison.toeplitzSection N Lm * Comparison.toeplitzSection N D⁻¹ *
      Comparison.toeplitzSection N Bm) (x, ()) (κ c, ()) =
      toeRow (∑ a, ∑ b, ℓ a * D⁻¹ a b * β c b) x (κ c) := by
    rw [← Comparison.toeplitzSection_mul, ← Comparison.toeplitzSection_mul,
      Comparison.toeplitzSection_apply]
    unfold toeRow
    congr 2
    simp only [Lm, Bm, mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  calc _ = ∑ p, (∑ q, toeRow (ℓ q.2) x q.1 * Comparison.toeplitzSection N D⁻¹ q p) *
        toeRow (β c p.2) p.1 (κ c) := by simp only [mul_apply, Matrix.of_apply]
    _ = ∑ p, (∑ q, Comparison.toeplitzSection N Lm (x, ()) q *
          Comparison.toeplitzSection N D⁻¹ q p) * Comparison.toeplitzSection N Bm p (κ c, ()) := by
        simp only [hL, hB]
    _ = _ := by rw [← key]; simp only [mul_apply]

/-- **The complete elimination.**  The determinant of a block Toeplitz system with `N` carrier
rows and `N` string columns is `det T_N(D)` times the determinant of the causal Toeplitz matrix of
the eliminated symbols `α_c - ℓ D⁻¹ β_c` at the string copies. -/
theorem det_toeplitz_elim {N : ℕ} (D : Matrix ι ι K⟦X⟧) (hD : IsUnit D.det) (ℓ : ι → K⟦X⟧)
    (β : Fin N → ι → K⟦X⟧) (α : Fin N → K⟦X⟧) (κ : Fin N → Fin N) :
    (toeSystem D ℓ β α κ).det = (Comparison.toeplitzSection N D).det *
      (Matrix.of fun x c => toeRow (α c - ∑ a, ∑ b, ℓ a * D⁻¹ a b * β c b) x (κ c)).det := by
  classical
  have hT : IsUnit (Comparison.toeplitzSection N D).det := by
    have h1 := Comparison.toeplitzSection_mul N D D⁻¹
    rw [Matrix.mul_nonsing_inv _ hD, Comparison.toeplitzSection_one] at h1
    exact IsUnit.of_mul_eq_one (Comparison.toeplitzSection N D⁻¹).det
      (by rw [← det_mul, ← h1, det_one])
  let _ := (Comparison.toeplitzSection N D).invertibleOfIsUnitDet hT
  unfold toeSystem
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  congr 2
  ext x c
  rw [Matrix.sub_apply, schur_toeplitz D hD ℓ β κ x c, Matrix.of_apply, Matrix.of_apply]
  unfold toeRow
  split_ifs <;> simp [map_sub]

end Elim

end SkewRibbonRecognition
