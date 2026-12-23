/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.EmbeddedInverse
import SkewRestorationBash.Exit.MultipleFlatLinks
import SkewRestorationBash.Exit.MultipleRunAssembly

/-!
# Reflection of the proper inverse under the half-turn

Manuscript, `rs:regular-end-seed`: "\(\Psi(U)=(GC)^{-1}U^*(GC)\)" with \(U^*\) the reversed
transpose, "\(\Psi\) fixes the lower Toeplitz matrices", and "\(\Psi(D)=-D\)"; and, in the run
calculation, "Reflection uses the two own native caps \(G,C\), with
\(\Psi(Z)=(GC)^{-1}\mathcal J Z^{\mathsf T}\mathcal J(GC)\) for the reversal matrix \(\mathcal J\)".

`revConj U = J Uᵀ J` is the reversed transpose.  It is an anti-automorphism of the matrix ring and
an involution.  A Toeplitz-type matrix is fixed by it.  `refl M U = M⁻¹ (J Uᵀ J) M` is an
involution when `M` is fixed by `revConj`, and it fixes everything commuting with `M` that is itself
`revConj`-fixed.

The half-turn of a profile sends the proper flags to the reversed, complemented column and row
flags, and the negative embedded proper inverse of the half-turned profile is the reversed
transpose of the original (`embeddedNegativeInverse_halfTurn`).
-/

open scoped Matrix

namespace SkewRestorationBash

section Reversal

variable {d : ℕ} {K : Type*} [CommRing K]

/-- The reversed transpose `J Uᵀ J` of a square matrix on `Fin d`. -/
def revConj (U : Matrix (Fin d) (Fin d) K) : Matrix (Fin d) (Fin d) K :=
  U.transpose.submatrix Fin.rev Fin.rev

@[simp] theorem revConj_apply (U : Matrix (Fin d) (Fin d) K) (i j : Fin d) :
    revConj U i j = U j.rev i.rev := rfl

theorem revConj_revConj (U : Matrix (Fin d) (Fin d) K) : revConj (revConj U) = U := by
  ext i j; simp

theorem revConj_add (U V : Matrix (Fin d) (Fin d) K) : revConj (U + V) = revConj U + revConj V := by
  ext i j; simp

theorem revConj_neg (U : Matrix (Fin d) (Fin d) K) : revConj (-U) = -revConj U := by
  ext i j; simp

theorem revConj_sub (U V : Matrix (Fin d) (Fin d) K) : revConj (U - V) = revConj U - revConj V := by
  ext i j; simp

theorem revConj_one : revConj (1 : Matrix (Fin d) (Fin d) K) = 1 := by
  ext i j
  simp only [revConj_apply, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · have : j.rev ≠ i.rev := fun e => h (Fin.rev_injective e).symm
    simp [h, this]

/-- `revConj` reverses products. -/
theorem revConj_mul (U V : Matrix (Fin d) (Fin d) K) : revConj (U * V) = revConj V * revConj U := by
  ext i j
  simp only [revConj_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

/-- `revConj` commutes with inversion. -/
theorem revConj_inv (U : Matrix (Fin d) (Fin d) K) (hU : IsUnit U.det) :
    revConj U⁻¹ = (revConj U)⁻¹ := by
  have hu : IsUnit (revConj U).det := by
    have : (revConj U).det = U.det := by
      have h := Matrix.det_submatrix_equiv_self (Fin.revPerm : Fin d ≃ Fin d) U.transpose
      exact h.trans (Matrix.det_transpose U)
    rw [this]; exact hU
  symm
  apply Matrix.inv_eq_right_inv
  rw [← revConj_mul, Matrix.nonsing_inv_mul _ hU, revConj_one]

/-- A Toeplitz-type matrix is fixed by the reversed transpose. -/
theorem revConj_toeplitzLower (t : ℕ → K) : revConj (Shields.toeplitzLower t d) = Shields.toeplitzLower t d := by
  ext i j
  simp only [revConj_apply, Shields.toeplitzLower_apply]
  have h1 : (i.rev : ℕ) = d - 1 - i := by simp [Fin.val_rev]; omega
  have h2 : (j.rev : ℕ) = d - 1 - j := by simp [Fin.val_rev]; omega
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : j.val ≤ i.val
  · have h' : i.rev.val ≤ j.rev.val := by omega
    rw [if_pos h, if_pos h']
    congr 1
    omega
  · have h' : ¬ i.rev.val ≤ j.rev.val := by omega
    rw [if_neg h, if_neg h']

/-- **The reflection `Ψ`** attached to an invertible matrix `M` fixed by `revConj` (the product of
the two native caps): `Ψ(U) = M⁻¹ (J Uᵀ J) M`. -/
noncomputable def refl (M : Matrix (Fin d) (Fin d) K) (U : Matrix (Fin d) (Fin d) K) : Matrix (Fin d) (Fin d) K :=
  M⁻¹ * revConj U * M

/-- `Ψ` is an involution. -/
theorem refl_refl (M : Matrix (Fin d) (Fin d) K) (hM : IsUnit M.det) (hr : revConj M = M)
    (U : Matrix (Fin d) (Fin d) K) : refl M (refl M U) = U := by
  have hMi : revConj M⁻¹ = M⁻¹ := by rw [revConj_inv M hM, hr]
  unfold refl
  rw [revConj_mul, revConj_mul, revConj_revConj, hMi, hr]
  calc _ = (M⁻¹ * M) * U * (M⁻¹ * M) := by simp only [Matrix.mul_assoc]
    _ = U := by rw [Matrix.nonsing_inv_mul _ hM]; simp

/-- `Ψ` fixes every `revConj`-fixed matrix commuting with `M`, in particular the lower Toeplitz
matrices when `M` is one. -/
theorem refl_of_commute (M : Matrix (Fin d) (Fin d) K) (hM : IsUnit M.det) (T : Matrix (Fin d) (Fin d) K)
    (hT : revConj T = T) (hc : Commute M T) : refl M T = T := by
  unfold refl
  rw [hT, Matrix.mul_assoc, ← hc.eq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM,
    Matrix.one_mul]

/-- `Ψ` has trivial kernel under its hypotheses: it is an involution. -/
theorem refl_refl_of_zero (M : Matrix (Fin d) (Fin d) K) (hM : IsUnit M.det) (U : Matrix (Fin d) (Fin d) K)
    (h : refl M U = 0) : U = 0 := by
  unfold refl at h
  have h1 : revConj U = 0 := by
    have := congrArg (fun X => M * X * M⁻¹) h
    simp only [Matrix.mul_zero, Matrix.zero_mul] at this
    have e : M * (M⁻¹ * revConj U * M) * M⁻¹ = revConj U := by
      calc _ = (M * M⁻¹) * revConj U * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.mul_nonsing_inv _ hM]; simp
    rwa [e] at this
  have := congrArg revConj h1
  rwa [revConj_revConj, show revConj (0 : Matrix (Fin d) (Fin d) K) = 0 by ext i j; simp] at this

/-- `Ψ` is additive and negation-compatible. -/
theorem refl_neg (M U : Matrix (Fin d) (Fin d) K) : refl M (-U) = -refl M U := by
  unfold refl; rw [revConj_neg]; simp

theorem refl_sub (M U V : Matrix (Fin d) (Fin d) K) : refl M (U - V) = refl M U - refl M V := by
  unfold refl; rw [revConj_sub]; simp [Matrix.mul_sub, Matrix.sub_mul]

/-- **Reflection of a conjugated difference.**  With `G` fixed by `revConj` and invertible,
`Ψ(G⁻¹ V G) = C⁻¹ (J Vᵀ J) C` for `M = G C` with `C` fixed by `revConj`: the reflection of the
normalized block `G⁻¹ V G` is the reversed transpose of `V` in the opposite frame `C`. -/
theorem refl_conj (G C : Matrix (Fin d) (Fin d) K) (hG : IsUnit G.det) (hC : IsUnit C.det)
    (hGr : revConj G = G) (V : Matrix (Fin d) (Fin d) K) :
    refl (G * C) (G⁻¹ * V * G) = C⁻¹ * revConj V * C := by
  have hGi : revConj G⁻¹ = G⁻¹ := by rw [revConj_inv G hG, hGr]
  have hdet : IsUnit (G * C).det := by rw [Matrix.det_mul]; exact hG.mul hC
  unfold refl
  rw [revConj_mul, revConj_mul, hGr, hGi, Matrix.mul_inv_rev]
  calc _ = C⁻¹ * (G⁻¹ * G) * revConj V * (G⁻¹ * G) * C := by simp only [Matrix.mul_assoc]
    _ = C⁻¹ * revConj V * C := by rw [Matrix.nonsing_inv_mul _ hG]; simp [Matrix.mul_assoc]

/-- **The reflected defects.**  Let `G`, `C` be invertible and `revConj`-fixed (the two native caps),
`P` the native forest and `Pb j` the actual forests of the central blocks of a run.  Suppose the
actual reflected normalized block at `j` is `C⁻¹ (Pb (ρ j))^* C` (the reflected reading of block `j`
is the transposed-reversed forward block at the mirrored index `ρ j`) and the exact low identity
`R_j = R_0 - X_j` holds, with `R_0 = C⁻¹ P^* C` and `X_j = G⁻¹ (Pb j - P) G`.  Then
`Ψ(X_{ρ j}) = -X_j`.  Manuscript: "\(\Psi(X_j)=-X_{k+t-1-j}\)". -/
theorem refl_defect_of_reflected_blocks (G C : Matrix (Fin d) (Fin d) K) (hG : IsUnit G.det)
    (hC : IsUnit C.det) (hGr : revConj G = G) {ι : Type*} (ρ : ι → ι)
    (P : Matrix (Fin d) (Fin d) K) (Pb : ι → Matrix (Fin d) (Fin d) K)
    (hR : ∀ j, C⁻¹ * revConj (Pb (ρ j)) * C =
      C⁻¹ * revConj P * C - G⁻¹ * (Pb j - P) * G) (j : ι) :
    refl (G * C) (G⁻¹ * (Pb (ρ j) - P) * G) = -(G⁻¹ * (Pb j - P) * G) := by
  rw [refl_conj G C hG hC hGr, revConj_sub, Matrix.mul_sub, Matrix.sub_mul]
  have := hR j
  rw [this]
  abel

end Reversal

section RunEnd

variable {d : ℕ} {K : Type*} [CommRing K]

/-- **The right zero end from the left one, by reflection.**  If the defects of a run are skew
under `Ψ` with the run reversed, `Ψ(A (s+L-i) - F) = -(A (s+i) - F)`, and the run starts at its
reference, `A s = F`, then it ends at its reference. -/
theorem run_right_end_of_reflection (M : Matrix (Fin d) (Fin d) K) (A : ℕ → Matrix (Fin d) (Fin d) K)
    (F : Matrix (Fin d) (Fin d) K) (s L : ℕ) (hM : IsUnit M.det)
    (hrefl : refl M (A (s + L) - F) = -(A s - F)) (h₀ : A s = F) : A (s + L) = F := by
  have h : refl M (A (s + L) - F) = 0 := by rw [hrefl, h₀, sub_self, neg_zero]
  have h2 := refl_refl_of_zero M hM _ h
  exact sub_eq_zero.mp h2

end RunEnd

section HalfTurn

variable {ι I C K : Type*} [DecidableEq ι] [CommRing K] [Fintype ι] [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]

/-- The entries of the negative embedded inverse: minus the inverse entry at a retained column and
row, zero elsewhere. -/
theorem embeddedNegativeInverse_apply (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K) (x y : ι) :
    embeddedNegativeInverse rows cols B x y =
      -∑ j : C, ∑ i : I, (if x = cols j then 1 else 0) * B j i * (if y = rows i then 1 else 0) := by
  change -(((1 : Matrix ι ι K).submatrix cols id).transpose * B *
    (1 : Matrix ι ι K).submatrix rows id) x y = _
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id,
    Matrix.one_apply]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x = cols j <;> by_cases hy : y = rows i <;>
    simp [hx, hy, eq_comm]

/-- **The half-turn.**  Let `e` be an involution of the coordinates (the reversal `x ↦ N − x`),
`H` a matrix with `H (e y) (e x) = H x y` (a Toeplitz-type raw matrix), and let the half-turned
flags be `rows' = e ∘ cols` and `cols' = e ∘ rows`.  Then the restricted raw matrix of the
half-turned flags is the transpose of the original, and the negative embedded inverse of the
half-turned flags, with inverse `Bᵀ`, is the reversed transpose of the original. -/
theorem embeddedNegativeInverse_halfTurn (e : ι ≃ ι) (he : ∀ x, e (e x) = x) (rows : I ↪ ι)
    (cols : C ↪ ι) (B : Matrix C I K) :
    embeddedNegativeInverse (cols.trans e.toEmbedding) (rows.trans e.toEmbedding) B.transpose =
      (embeddedNegativeInverse rows cols B).transpose.submatrix e e := by
  ext x y
  rw [embeddedNegativeInverse_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    embeddedNegativeInverse_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 : ∀ i : I, (x = e (rows i)) ↔ (e x = rows i) := fun i => by
    constructor <;> intro h
    · rw [h, he]
    · rw [← h, he]
  have h2 : ∀ j : C, (y = e (cols j)) ↔ (e y = cols j) := fun j => by
    constructor <;> intro h
    · rw [h, he]
    · rw [← h, he]
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Matrix.transpose_apply,
    h1, h2]
  ring

/-- The restricted raw matrix of the half-turned flags is the transpose of the original when the
raw matrix is persymmetric for the coordinate involution. -/
theorem halfTurn_restricted (e : ι ≃ ι) (H : Matrix ι ι K) (hH : ∀ x y, H (e y) (e x) = H x y)
    (rows : I ↪ ι) (cols : C ↪ ι) :
    H.submatrix (cols.trans e.toEmbedding) (rows.trans e.toEmbedding) =
      (H.submatrix rows cols).transpose := by
  ext j i
  simp only [Matrix.submatrix_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Matrix.transpose_apply]
  exact hH (rows i) (cols j)

end HalfTurn

section ReflectedRun

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SkewCornerDescent.Matrix.SelectedCoordinate X hX) {d : ℕ}

/-- **The run returns its band, with the right end obtained by reflection.**  This is
`gap_run_returns` with the right zero value `A₁ (s + L) = F₁` replaced by the reflection
hypothesis `Ψ(A₁ (s+L) - F₁) = -(A₁ s - F₁)` for the matrix `M = G C` of the two native caps,
which holds in the paper's "\(\Psi(X_j)=-X_{k+t-1-j}\)" (`refl_defect_of_reflected_blocks`). -/
theorem gap_run_returns_reflected
    (A₁ A₂ : ℕ → Matrix (Fin d) (Fin d) (SkewCornerDescent.Matrix.OtherField c.top))
    (F₁ F₂ : Matrix (Fin d) (Fin d) (SkewCornerDescent.Matrix.OtherField c.top)) (s L : ℕ)
    (τ : ℕ → ℕ → SkewCornerDescent.Matrix.OtherField c.top)
    (hτ0 : ∀ q < d, ∀ r < q, τ q r = 0) (hτq : ∀ q < d, τ q q = 1)
    (W₁ W₂ V₁ V₂ : ℕ → Matrix (Fin d) (Fin d) (SkewCornerDescent.Matrix.OtherField c.top))
    (hW₁ : ∀ q < d, Commute (Shields.toeplitzLower (τ q) d) (W₁ q))
    (hW₂ : ∀ q < d, Commute (Shields.toeplitzLower (τ q) d) (W₂ q))
    (hV₁ : ∀ q < d, Commute (Shields.toeplitzLower (τ q) d) (V₁ q))
    (hV₂ : ∀ q < d, Commute (Shields.toeplitzLower (τ q) d) (V₂ q))
    (hNode : ∀ i ≤ L, A₁ (s + i) + A₂ (s + i) = F₁ + F₂)
    (hEdge : ∀ q < d, ∀ i < L,
      pathEdge (Shields.toeplitzLower (τ q) d) (W₁ q) (A₁ (s + i)) (A₁ (s + i + 1)) +
        pathEdge (Shields.toeplitzLower (τ q) d) (W₂ q) (A₂ (s + i)) (A₂ (s + i + 1)) =
      pathEdge (Shields.toeplitzLower (τ q) d) (V₁ q) F₁ F₁ +
        pathEdge (Shields.toeplitzLower (τ q) d) (V₂ q) F₂ F₂)
    (hSelf : ∀ q < d, ∀ i ≤ L,
      tracePair (Shields.toeplitzLower (τ q) d) (Shields.toeplitzLower (τ q) d)
          (A₁ (s + i)) (A₁ (s + i)) +
        tracePair (Shields.toeplitzLower (τ q) d) (Shields.toeplitzLower (τ q) d)
          (A₂ (s + i)) (A₂ (s + i)) =
      tracePair (Shields.toeplitzLower (τ q) d) (Shields.toeplitzLower (τ q) d) F₁ F₁ +
        tracePair (Shields.toeplitzLower (τ q) d) (Shields.toeplitzLower (τ q) d) F₂ F₂)
    (h₀ : A₁ s = F₁)
    (M : Matrix (Fin d) (Fin d) (SkewCornerDescent.Matrix.OtherField c.top)) (hM : IsUnit M.det)
    (hrefl : refl M (A₁ (s + L) - F₁) = -(A₁ s - F₁)) :
    ∀ i ≤ L, ∀ a b : Fin d, a.val ≤ b.val → (A₁ (s + i) - F₁) a b = 0 :=
  gap_run_returns c A₁ A₂ F₁ F₂ s L τ hτ0 hτq W₁ W₂ V₁ V₂ hW₁ hW₂ hV₁ hV₂ hNode hEdge hSelf h₀
    (run_right_end_of_reflection M A₁ F₁ s L hM hrefl h₀)

end ReflectedRun

end SkewRestorationBash
