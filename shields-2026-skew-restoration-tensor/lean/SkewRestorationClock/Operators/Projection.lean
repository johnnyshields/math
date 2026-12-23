/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Projection.lean (proper square)
import SkewRestorationClock.Operators.Truncated

/-!
# The projection of a padded inverse and the two exterior multipliers

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `eq:operators`, `eq:motion` (first identity), `eq:flags`).

`IsPaddedInverse M L C I` says that `L` is the inverse of the square submatrix of `M` with rows
`I` and columns `C`, padded by zeros: its output seats are the selected columns `C`, its input
seats the selected rows `I`.  For the truncated Toeplitz matrix `M = mulMat m H` of a series
`H`, the paper's objects are

* `unitU L H = 1 - L H` (a polynomial supported on `C` together with the constant `1`),
* `V = H * unitU L H`,
* `projOp L H = M_{1/U} L M_V`.

Results: `eq:flags` (`IsPaddedInverse.flags_left`, `IsPaddedInverse.flags_right`);
`L M_H L = L` (`IsPaddedInverse.mul_mul_self`); `P² = P` (`projOpOf_idem`, valid for any weak
inverse `L` of `M_H` and any series `U` with nonzero constant term; `projOp_idem`);
`V` vanishes at the proper rows (`coeff_valueV_of_mem`); `P 1 = 0` and `P e_m = 0`
(`projOp_mulVec_one`, `projOp_mulVec_last`); `tr P = |C|` (`trace_projOp`);
`tr (M_g P) = tr (L M_{H g})` (`trace_mulMat_projOp`); the two forms of the exterior multipliers
of `eq:operators` (`projOpOf_mul_inv_wOf`, `kOp_pair`); the antidiagonal transposition of a padded
inverse and of `K` (`IsPaddedInverse.antiT`, `antiT_kOp`).

Not covered here: that the two boards of `eq:operators` share `G` and `W` (a consequence of the
equality of the two Schur functions); `tr (M_{z^i} P) = ∂_{z^i} log d` for the determinant `d` of
the local square (needs the derivative of a determinant).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix Finset

section PaddedInverse

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- `L` is the inverse of the square submatrix `M[I, C]` (rows `I`, columns `C`), padded by zeros:
`L` is supported on `C × I` (row `c` an output seat, column `i` an input seat), and inverts
`M[I, C]` on both sides. -/
structure IsPaddedInverse (M L : Matrix n n R) (C I : Finset n) : Prop where
  row_eq_zero : ∀ c ∉ C, ∀ i, L c i = 0
  col_eq_zero : ∀ c, ∀ i ∉ I, L c i = 0
  left : ∀ c ∈ C, ∀ c' ∈ C, ∑ i ∈ I, L c i * M i c' = if c = c' then 1 else 0
  right : ∀ i ∈ I, ∀ i' ∈ I, ∑ c ∈ C, M i c * L c i' = if i = i' then 1 else 0

variable {M L : Matrix n n R} {C I : Finset n}

theorem IsPaddedInverse.mul_apply_left (h : IsPaddedInverse M L C I) (c c' : n) :
    (L * M) c c' = ∑ i ∈ I, L c i * M i c' := by
  rw [Matrix.mul_apply]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  rw [h.col_eq_zero c i hi, zero_mul]

theorem IsPaddedInverse.mul_apply_right (h : IsPaddedInverse M L C I) (i i' : n) :
    (M * L) i i' = ∑ c ∈ C, M i c * L c i' := by
  rw [Matrix.mul_apply]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c _ hc
  rw [h.row_eq_zero c hc i', mul_zero]

/-- `eq:flags`, first half: `(L M)_{jj} = [j ∈ C]`. -/
theorem IsPaddedInverse.flags_left (h : IsPaddedInverse M L C I) (j : n) :
    (L * M) j j = if j ∈ C then 1 else 0 := by
  rw [h.mul_apply_left]
  by_cases hj : j ∈ C
  · simp only [hj, ↓reduceIte, h.left j hj j hj]
  · simp only [hj, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ => by rw [h.row_eq_zero j hj i, zero_mul]

/-- `eq:flags`, second half: `(M L)_{jj} = [j ∈ I]`. -/
theorem IsPaddedInverse.flags_right (h : IsPaddedInverse M L C I) (j : n) :
    (M * L) j j = if j ∈ I then 1 else 0 := by
  rw [h.mul_apply_right]
  by_cases hj : j ∈ I
  · simp only [hj, ↓reduceIte, h.right j hj j hj]
  · simp only [hj, ↓reduceIte]
    exact Finset.sum_eq_zero fun c _ => by rw [h.col_eq_zero c j hj, mul_zero]

/-- The padded inverse is a weak inverse: `L M L = L`. -/
theorem IsPaddedInverse.mul_mul_self (h : IsPaddedInverse M L C I) : L * M * L = L := by
  ext c i'
  rw [Matrix.mul_apply]
  by_cases hc : c ∈ C
  · have hsub : ∑ c' ∈ C, (L * M) c c' * L c' i' = ∑ c' : n, (L * M) c c' * L c' i' := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c' _ hc'
      rw [h.row_eq_zero c' hc' i', mul_zero]
    rw [← hsub]
    calc ∑ c' ∈ C, (L * M) c c' * L c' i'
        = ∑ c' ∈ C, (if c = c' then 1 else 0) * L c' i' := by
          apply Finset.sum_congr rfl
          intro c' hc'
          rw [h.mul_apply_left, h.left c hc c' hc']
      _ = L c i' := by simp [hc]
  · rw [Finset.sum_eq_zero, h.row_eq_zero c hc i']
    intro c' _
    rw [h.mul_apply_left, Finset.sum_eq_zero, zero_mul]
    intro i _
    rw [h.row_eq_zero c hc i, zero_mul]

omit [Fintype n] in
/-- The padded inverse of a given submatrix is unique. -/
theorem IsPaddedInverse.unique [Finite n] {L' : Matrix n n R} (h : IsPaddedInverse M L C I)
    (h' : IsPaddedInverse M L' C I) : L = L' := by
  have := Fintype.ofFinite n
  have e1 : L * M * L' = L := by
    ext c i'
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    by_cases hi : i' ∈ I
    · have hsub : ∑ i ∈ I, L c i * (M * L') i i' = ∑ i : n, L c i * (M * L') i i' := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi'
        rw [h.col_eq_zero c i hi', zero_mul]
      rw [← hsub]
      calc ∑ i ∈ I, L c i * (M * L') i i' = ∑ i ∈ I, L c i * (if i = i' then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro i hi2
            rw [h'.mul_apply_right, h'.right i hi2 i' hi]
        _ = L c i' := by simp [hi]
    · rw [h.col_eq_zero c i' hi, Finset.sum_eq_zero]
      intro i _
      rw [h'.mul_apply_right, Finset.sum_eq_zero, mul_zero]
      intro c' _
      rw [h'.col_eq_zero c' i' hi, mul_zero]
  have e2 : L * M * L' = L' := by
    ext c i'
    rw [Matrix.mul_apply]
    by_cases hc : c ∈ C
    · have hsub : ∑ c' ∈ C, (L * M) c c' * L' c' i' = ∑ c' : n, (L * M) c c' * L' c' i' := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro c' _ hc'
        rw [h'.row_eq_zero c' hc' i', mul_zero]
      rw [← hsub]
      calc ∑ c' ∈ C, (L * M) c c' * L' c' i'
          = ∑ c' ∈ C, (if c = c' then 1 else 0) * L' c' i' := by
            apply Finset.sum_congr rfl
            intro c' hc'
            rw [h.mul_apply_left, h.left c hc c' hc']
        _ = L' c i' := by simp [hc]
    · rw [Finset.sum_eq_zero, h'.row_eq_zero c hc i']
      intro c' _
      rw [h.mul_apply_left, Finset.sum_eq_zero, zero_mul]
      intro i _
      rw [h.row_eq_zero c hc i, zero_mul]
  rw [← e1, e2]

/-- The trace of `L M` is the number of selected columns. -/
theorem IsPaddedInverse.trace_mul (h : IsPaddedInverse M L C I) :
    Matrix.trace (L * M) = C.card := by
  simp [Matrix.trace, Matrix.diag, h.flags_left]

end PaddedInverse

section Operators

variable {K : Type*} [Field K] {m : ℕ}

/-- `U = 1 - L H`, with `H` the coefficient vector of the heat series. -/
noncomputable def unitU (m : ℕ) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧) : K⟦X⟧ :=
  1 - ofVec m (L *ᵥ coeffVec m H)

/-- `V = H U`. -/
noncomputable def valueV (m : ℕ) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧) : K⟦X⟧ :=
  H * unitU m L H

/-- `P = M_{1/U} L M_{H U}` for a given series `U`. -/
noncomputable def projOpOf (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H U : K⟦X⟧) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  mulMat m U⁻¹ * L * mulMat m (H * U)

/-- `P = M_{1/U} L M_V` with `U = 1 - L H`, `V = H U`. -/
noncomputable def projOp (m : ℕ) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  projOpOf L H (unitU m L H)

theorem projOp_eq (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧) :
    projOp m L H = mulMat m (unitU m L H)⁻¹ * L * mulMat m (valueV m L H) := rfl

/-- `M_V M_{1/U} = M_H`. -/
theorem mulMat_mul_inv_mul (H U : K⟦X⟧) (hU : constantCoeff U ≠ 0) :
    mulMat m (H * U) * mulMat m U⁻¹ = mulMat m H := by
  rw [← mulMat_mul, mul_assoc, PowerSeries.mul_inv_cancel U hU, mul_one]

/-- **`P² = P`** (`eq:motion`), for any weak inverse `L M_H L = L` and any series `U` with
nonzero constant term. -/
theorem projOpOf_idem (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H U : K⟦X⟧)
    (hL : L * mulMat m H * L = L) (hU : constantCoeff U ≠ 0) :
    projOpOf L H U * projOpOf L H U = projOpOf L H U := by
  unfold projOpOf
  calc mulMat m U⁻¹ * L * mulMat m (H * U) * (mulMat m U⁻¹ * L * mulMat m (H * U))
      = mulMat m U⁻¹ * (L * (mulMat m (H * U) * mulMat m U⁻¹) * L) * mulMat m (H * U) := by
        simp only [Matrix.mul_assoc]
    _ = mulMat m U⁻¹ * L * mulMat m (H * U) := by
        rw [mulMat_mul_inv_mul H U hU, hL]

theorem constantCoeff_unitU (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧)
    (h0 : ∀ i, L 0 i = 0) : constantCoeff (unitU m L H) = 1 := by
  have h : coeff 0 (ofVec m (L *ᵥ coeffVec m H)) = (L *ᵥ coeffVec m H) 0 :=
    coeff_ofVec_fin (L *ᵥ coeffVec m H) 0
  have h1 : (L *ᵥ coeffVec m H) 0 = 0 := by simp [Matrix.mulVec, dotProduct, h0]
  have : coeff 0 (unitU m L H) = 1 := by
    simp only [unitU, map_sub, coeff_zero_one, h, h1, sub_zero]
  simpa using this

/-- **`P² = P`** for `U = 1 - L H` of a padded inverse omitting column zero. -/
theorem projOp_idem {C I : Finset (Fin (m + 1))} {H : K⟦X⟧}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hL : IsPaddedInverse (mulMat m H) L C I)
    (h0 : 0 ∉ C) : projOp m L H * projOp m L H = projOp m L H :=
  projOpOf_idem L H _ hL.mul_mul_self
    (by rw [constantCoeff_unitU L H (hL.row_eq_zero 0 h0)]; exact one_ne_zero)

/-- `tr P = |C|`: cyclicity of the trace and `eq:flags`. -/
theorem trace_projOp {C I : Finset (Fin (m + 1))} {H : K⟦X⟧}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hL : IsPaddedInverse (mulMat m H) L C I)
    (h0 : 0 ∉ C) : Matrix.trace (projOp m L H) = C.card := by
  have hU : constantCoeff (unitU m L H) ≠ 0 := by
    rw [constantCoeff_unitU L H (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  unfold projOp projOpOf
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, mulMat_mul_inv_mul H _ hU,
    hL.trace_mul]

/-- `V` vanishes at the proper rows: `(M_H L M_H)` restricted to the rows `I`. -/
theorem coeff_valueV_of_mem {C I : Finset (Fin (m + 1))} {H : K⟦X⟧}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hL : IsPaddedInverse (mulMat m H) L C I)
    {i : Fin (m + 1)} (hi : i ∈ I) : coeffVec m (valueV m L H) i = 0 := by
  have hv : coeffVec m (valueV m L H) = coeffVec m H - mulMat m H *ᵥ (L *ᵥ coeffVec m H) := by
    have h1 : coeffVec m (valueV m L H) = mulMat m H *ᵥ coeffVec m (unitU m L H) := by
      rw [mulMat_mulVec]; rfl
    rw [h1]
    have h2 : coeffVec m (unitU m L H) = coeffVec m 1 - (L *ᵥ coeffVec m H) := by
      ext j; simp [unitU, coeff_ofVec_fin]
    rw [h2, Matrix.mulVec_sub, mulMat_mulVec, mul_one]
  rw [hv]
  simp only [Pi.sub_apply]
  rw [Matrix.mulVec_mulVec, sub_eq_zero]
  have key : (mulMat m H * L) i = Pi.single i 1 := by
    ext i'
    by_cases hi' : i' ∈ I
    · rw [hL.mul_apply_right, hL.right i hi i' hi']
      simp [Pi.single_apply, eq_comm]
    · rw [hL.mul_apply_right, Finset.sum_eq_zero, Pi.single_eq_of_ne]
      · intro h; exact hi' (h ▸ hi)
      · intro c _; rw [hL.col_eq_zero c i' hi', mul_zero]
  rw [Matrix.mulVec, dotProduct, key]
  simp [Pi.single_apply, coeffVec]

/-- A vector vanishing on the input seats is killed by a matrix supported on those seats. -/
theorem mulVec_eq_zero_of_vanish {n : Type*} [Fintype n] {R : Type*} [CommRing R]
    {L : Matrix n n R} {I : Finset n} (hcol : ∀ c, ∀ i ∉ I, L c i = 0) {w : n → R}
    (hw : ∀ i ∈ I, w i = 0) : L *ᵥ w = 0 := by
  ext c
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ I
  · rw [hw i hi, mul_zero]
  · rw [hcol c i hi, zero_mul]

/-- `P 1 = 0`: the solve kills the constant input. -/
theorem projOp_mulVec_one {C I : Finset (Fin (m + 1))} {H : K⟦X⟧}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hL : IsPaddedInverse (mulMat m H) L C I) :
    projOp m L H *ᵥ coeffVec m (1 : K⟦X⟧) = 0 := by
  unfold projOp projOpOf
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulMat_mulVec,
    mulVec_eq_zero_of_vanish (L := L) (I := I) hL.col_eq_zero, Matrix.mulVec_zero]
  intro i hi
  have := coeff_valueV_of_mem hL hi
  simpa [valueV] using this

/-- `P e_m = 0` when the last row is absent from the selection. -/
theorem projOp_mulVec_last {C I : Finset (Fin (m + 1))} {H : K⟦X⟧}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hL : IsPaddedInverse (mulMat m H) L C I)
    (hlast : Fin.last m ∉ I) :
    projOp m L H *ᵥ coeffVec m ((X : K⟦X⟧) ^ m) = 0 := by
  unfold projOp projOpOf
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulMat_mulVec,
    mulVec_eq_zero_of_vanish (L := L) (I := I) hL.col_eq_zero, Matrix.mulVec_zero]
  intro i hi
  have hne : (i : ℕ) < m := by
    have : i ≠ Fin.last m := fun h => hlast (h ▸ hi)
    have := Fin.val_lt_last this
    simpa using this
  simp only [coeffVec_apply]
  rw [PowerSeries.coeff_mul_X_pow']
  simp [Nat.not_le.mpr hne]

/-- The exterior multiplier `K = M_{1/U} L M_{1/U'}` of `eq:operators`, where `U'` is the series of
the opposite reading. -/
noncomputable def kOp (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (U U' : K⟦X⟧) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  mulMat m U⁻¹ * L * mulMat m U'⁻¹

/-- The paired heat `W = H G`, `G = U U'`, of `eq:operators`. -/
noncomputable def wOf (H U U' : K⟦X⟧) : K⟦X⟧ := H * (U * U')

theorem wOf_comm (H U U' : K⟦X⟧) : wOf H U' U = wOf H U U' := by
  unfold wOf; rw [mul_comm U' U]

theorem constantCoeff_wOf {H U U' : K⟦X⟧} (hH : constantCoeff H ≠ 0) (hU : constantCoeff U ≠ 0)
    (hU' : constantCoeff U' ≠ 0) : constantCoeff (wOf H U U') ≠ 0 := by
  simp [wOf, hH, hU, hU']

/-- **`P^σ M_{1/W} = M_{1/U^σ} L^σ M_{1/U^{-σ}}`** (`eq:operators`): `V/W = 1/U^{-σ}`.  The only
inputs are that `H`, `U^σ`, `U^{-σ}` have nonzero constant term. -/
theorem projOpOf_mul_inv_wOf (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {H U U' : K⟦X⟧}
    (hH : constantCoeff H ≠ 0) (hU : constantCoeff U ≠ 0) (hU' : constantCoeff U' ≠ 0) :
    projOpOf L H U * mulMat m (wOf H U U')⁻¹ = kOp L U U' := by
  have hW := constantCoeff_wOf hH hU hU'
  have hWne : wOf H U U' ≠ 0 := fun h => hW (by rw [h]; simp)
  have hWi : (wOf H U U')⁻¹ * wOf H U U' = 1 := PowerSeries.inv_mul_cancel _ hW
  have hUi : U'⁻¹ * U' = 1 := PowerSeries.inv_mul_cancel _ hU'
  have hser : H * U * (wOf H U U')⁻¹ = U'⁻¹ := by
    apply mul_right_cancel₀ hWne
    unfold wOf at hWi ⊢
    linear_combination (H * U) * hWi - (H * U) * hUi
  unfold projOpOf kOp
  rw [Matrix.mul_assoc, ← mulMat_mul, hser]

/-- Both readings use the same `W`; their exterior multipliers are `K^+` and `K^-`. -/
theorem kOp_pair (Lp Lm : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {H Up Um : K⟦X⟧}
    (hH : constantCoeff H ≠ 0) (hp : constantCoeff Up ≠ 0) (hm : constantCoeff Um ≠ 0) :
    projOpOf Lp H Up * mulMat m (wOf H Up Um)⁻¹ = kOp Lp Up Um ∧
      projOpOf Lm H Um * mulMat m (wOf H Up Um)⁻¹ = kOp Lm Um Up := by
  refine ⟨projOpOf_mul_inv_wOf Lp hH hp hm, ?_⟩
  rw [wOf_comm H Um Up]
  exact projOpOf_mul_inv_wOf Lm hH hm hp

/-- The antidiagonal transpose `A ↦ J Aᵀ J`, with `J` the reversal of the indices. -/
def antiT {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  A.transpose.submatrix Fin.rev Fin.rev

theorem antiT_apply {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    antiT A i j = A j.rev i.rev := rfl

theorem antiT_mul {n : ℕ} {R : Type*} [CommRing R] (A B : Matrix (Fin n) (Fin n) R) :
    antiT (A * B) = antiT B * antiT A := by
  ext i j
  simp only [antiT_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.revPerm_apply]
  rw [mul_comm]

/-- Turning a board: the antidiagonal transpose of a padded inverse is the padded inverse of the
antidiagonal transpose, with the selected rows and columns exchanged and reversed. -/
theorem IsPaddedInverse.antiT {n : ℕ} {R : Type*} [CommRing R] {M L : Matrix (Fin n) (Fin n) R}
    {C I : Finset (Fin n)} (h : IsPaddedInverse M L C I) :
    IsPaddedInverse (antiT M) (antiT L) (I.map Fin.revPerm.toEmbedding)
      (C.map Fin.revPerm.toEmbedding) where
  row_eq_zero c hc i := by
    rw [antiT_apply]
    refine h.col_eq_zero _ _ fun hm => hc ?_
    rw [Finset.mem_map_equiv]
    simpa using hm
  col_eq_zero c i hi := by
    rw [antiT_apply]
    refine h.row_eq_zero _ (fun hm => hi ?_) _
    rw [Finset.mem_map_equiv]
    simpa using hm
  left c hc c' hc' := by
    rw [Finset.sum_map]
    simp only [Fin.revPerm_apply, antiT_apply, Fin.rev_rev, Equiv.coe_toEmbedding]
    rw [Finset.mem_map_equiv] at hc hc'
    simp only [Fin.revPerm_symm, Fin.revPerm_apply] at hc hc'
    have := h.right _ hc' _ hc
    rw [show (∑ k ∈ C, L k c.rev * M c'.rev k) = ∑ k ∈ C, M c'.rev k * L k c.rev from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
    rw [this]
    simp only [Fin.rev_inj, eq_comm]
  right i hi i' hi' := by
    rw [Finset.sum_map]
    simp only [Fin.revPerm_apply, antiT_apply, Fin.rev_rev, Equiv.coe_toEmbedding]
    rw [Finset.mem_map_equiv] at hi hi'
    simp only [Fin.revPerm_symm, Fin.revPerm_apply] at hi hi'
    have := h.left _ hi' _ hi
    rw [show (∑ x ∈ I, M x i.rev * L i'.rev x) = ∑ x ∈ I, L i'.rev x * M x i.rev from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, this]
    simp only [Fin.rev_inj, eq_comm]

/-- Truncated multiplication is invariant under the antidiagonal transpose. -/
theorem antiT_mulMat (g : K⟦X⟧) : antiT (mulMat m g) = mulMat m g := by
  ext i j
  rw [antiT_apply, mulMat_apply, mulMat_apply]
  have ei : ((Fin.rev i : Fin (m + 1)) : ℕ) = m - i := by rw [Fin.val_rev]; omega
  have ej : ((Fin.rev j : Fin (m + 1)) : ℕ) = m - j := by rw [Fin.val_rev]; omega
  have hi := i.2
  have hj := j.2
  rw [ei, ej]
  by_cases h : (j : ℕ) ≤ i
  · have h1 : m - (i : ℕ) ≤ m - j := by omega
    have h2 : m - (j : ℕ) - (m - i) = i - j := by omega
    simp only [h, h1, h2, ↓reduceIte]
  · have h1 : ¬ m - (i : ℕ) ≤ m - j := by omega
    simp only [h, h1, ↓reduceIte]

/-- The two exterior multipliers are transposes in the antidiagonal when the two padded inverses
are. -/
theorem antiT_kOp (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (U U' : K⟦X⟧) :
    antiT (kOp L U U') = kOp (antiT L) U' U := by
  unfold kOp
  rw [antiT_mul, antiT_mul, antiT_mulMat, antiT_mulMat, Matrix.mul_assoc]

/-- `tr (M_g P) = tr (L M_{H g})`: cyclicity of the trace, the identity behind
`tr (M_{z^i} P) = ∂_{z^i} log d` of `lem:paired`. -/
theorem trace_mulMat_projOp {C I : Finset (Fin (m + 1))} {H : K⟦X⟧}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hL : IsPaddedInverse (mulMat m H) L C I)
    (h0 : 0 ∉ C) (g : K⟦X⟧) :
    Matrix.trace (mulMat m g * projOp m L H) = Matrix.trace (L * mulMat m (H * g)) := by
  have hU : constantCoeff (unitU m L H) ≠ 0 := by
    rw [constantCoeff_unitU L H (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hBA : mulMat m (H * unitU m L H) * mulMat m (unitU m L H)⁻¹ = mulMat m H :=
    mulMat_mul_inv_mul H _ hU
  have hcomm : mulMat m g * mulMat m (unitU m L H)⁻¹ = mulMat m (unitU m L H)⁻¹ * mulMat m g :=
    mulMat_comm _ _
  have hB : mulMat m (H * unitU m L H) * (mulMat m g * mulMat m (unitU m L H)⁻¹) =
      mulMat m (H * g) := by
    rw [hcomm, ← Matrix.mul_assoc, hBA, ← mulMat_mul]
  unfold projOp projOpOf
  calc Matrix.trace (mulMat m g * (mulMat m (unitU m L H)⁻¹ * L * mulMat m (H * unitU m L H)))
      = Matrix.trace (mulMat m (H * unitU m L H) *
          (mulMat m g * mulMat m (unitU m L H)⁻¹ * L)) := by
        rw [show mulMat m g * (mulMat m (unitU m L H)⁻¹ * L * mulMat m (H * unitU m L H)) =
            (mulMat m g * mulMat m (unitU m L H)⁻¹ * L) * mulMat m (H * unitU m L H) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    _ = Matrix.trace (L * mulMat m (H * g)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (mulMat m g), hB,
          Matrix.trace_mul_comm]

end Operators

end SkewRestorationClock.Operators
