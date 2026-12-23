-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionStarWronskian.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionStarWronskian.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionStarWronskian.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBridgeERecords
import SkewRibbonRecognition.Comparison.JacobiCurrent

/-!
# The Wronskian identity of the local mark

Formalizes `rt:mark-wronskian` of `shields-2026-skew-ribbon-recognition.tex` (proof of
`rt:principal-star`):
```
ε B² L_W R_W = B ∂_{h_v} A - A ∂_{h_v} B.
```
Here `B = det JT(B₊, C₊)`, `A = det JT(B₊ ∪ {s}, C₊ ∪ {t})` (the sorted bordered determinant),
`ε = (-1)^{α_s + α_t}` with `α_s = #{b ∈ B₊ : b < s}`, `α_t = #{c ∈ C₊ : c < t}`, and the one-port
values `L_W`, `R_W` are the coordinates at the labels `v` and `0` of the full null row and column
of the bordered matrix (`1` at a selected port, `onePortL`, `onePortU` otherwise).  The derivation
is `pderiv v` of `Λ = ℚ[h_1, h_2, …]`.

The proof is the Jacobi identity for the adjugate of the bordered matrix, differentiated along the
single entry `(v, 0)` that carries `h_v` (`wronskian_adjugate`), read through the explicit border
entries of the adjugate (`adj_border_row`, `adj_border_col`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

/-! ### The Wronskian of a bordered matrix -/

section generic

variable {R Λ K m : Type*} [CommRing R] [CommRing Λ] [Algebra R Λ] [Field K] [Algebra Λ K]
  [Fintype m] [DecidableEq m]

/-- Moving a single entry `(p, q)` of a square matrix at unit speed, the derivative of its
determinant is the `(q, p)` entry of its adjugate. -/
theorem derivation_det_single {n : Type*} [Fintype n] [DecidableEq n] (D : Derivation R Λ Λ)
    (M : Matrix n n Λ) (p q : n) (hM : M.map D = Matrix.single p q 1) :
    D M.det = adjugate M q p := by
  rw [derivation_det_eq_trace, hM]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single p]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- The determinant of a matrix of which a derivation moves exactly one entry, at unit speed, is
affine along it: `D (D det M) = 0`. -/
theorem derivation_derivation_det_single {n : Type*} [Fintype n] [DecidableEq n]
    (D : Derivation R Λ Λ) (M : Matrix n n Λ) (p q : n) (hM : M.map D = Matrix.single p q 1) :
    D (D M.det) = 0 := by
  rw [derivation_det_single D M p q hM, adjugate_apply, derivation_det]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h : D ((M.updateRow p (Pi.single q 1)) i j) = 0 := by
    by_cases hi : i = p
    · subst hi; simp [Matrix.updateRow_apply, Pi.single_apply]
      split_ifs <;> simp
    · have := congrFun (congrFun hM i) j
      simp only [Matrix.map_apply, Matrix.single_apply] at this
      simp [Matrix.updateRow_apply, hi, this, Ne.symm hi]
  rw [h, zero_mul]

/-- A matrix fixed by a derivation has a constant determinant. -/
theorem derivation_det_zero {n : Type*} [Fintype n] [DecidableEq n]
    (D : Derivation R Λ Λ) (M : Matrix n n Λ) (hM : M.map D = 0) : D M.det = 0 := by
  rw [derivation_det_eq_trace, hM]; simp

/-- **The Wronskian of a bordered matrix** (`rt:mark-wronskian`, generic form).  Let
`M = [[N, u], [ℓ, d]]` over `Λ`, with `det N` invertible in the field `K`, and let a derivation
`D` move exactly the entry `(p, q)` of `M`.  Then, in `K`,
`B D(A) - A D(B) = B² · (V₀)_p · (U₀)_q` for `A = det M`, `B = det N`, where `U₀ = (-N⁻¹ u, 1)ᵀ`
and `V₀ = (-ℓ N⁻¹, 1)` are the full one-port null column and row. -/
theorem bordered_wronskian (D : Derivation R Λ Λ) (N : Matrix m m Λ) (u : Matrix m Unit Λ)
    (l : Matrix Unit m Λ) (d : Matrix Unit Unit Λ)
    (hN : IsUnit ((N.map (algebraMap Λ K)).det)) (p q : m ⊕ Unit)
    (hM : (fromBlocks N u l d).map D = Matrix.single p q 1) :
    algebraMap Λ K N.det * algebraMap Λ K (D (fromBlocks N u l d).det) -
        algebraMap Λ K (fromBlocks N u l d).det * algebraMap Λ K (D N.det) =
      algebraMap Λ K N.det ^ 2 *
        (borderV (N.map (algebraMap Λ K)) (l.map (algebraMap Λ K))) () p *
        (borderU (N.map (algebraMap Λ K)) (u.map (algebraMap Λ K))) q () := by
  set f := algebraMap Λ K with hf
  set NK := N.map f with hNK
  set uK := u.map f
  set lK := l.map f
  set dK := d.map f
  have hMK : (fromBlocks N u l d).map f = fromBlocks NK uK lK dK := by
    rw [fromBlocks_map]
  have hdetM : f (fromBlocks N u l d).det = (fromBlocks NK uK lK dK).det := by
    rw [← hMK]; exact RingHom.map_det f _
  have hdetN : f N.det = NK.det := by exact RingHom.map_det f _
  -- the derivative of the determinant of `M`
  have hA : f (D (fromBlocks N u l d).det) = adjugate (fromBlocks NK uK lK dK) q p := by
    rw [derivation_det_single D _ p q hM, ← hMK]
    exact congrFun (congrFun (RingHom.map_adjugate f (fromBlocks N u l d)) q) p
  -- the derivative of the determinant of `N`
  have hB : f (D N.det) = NK.det * borderE NK Unit q p := by
    have hNa : NK.adjugate = NK.det • NK⁻¹ := by
      calc NK.adjugate = NK⁻¹ * (NK * NK.adjugate) := by
            rw [← Matrix.mul_assoc, nonsing_inv_mul NK hN, Matrix.one_mul]
        _ = _ := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    have hD0 : (∀ i j, (fromBlocks N u l d).map D (Sum.inl i) (Sum.inl j) = 0) → D N.det = 0 := by
      intro h
      rw [derivation_det_eq_trace]
      have : N.map D = 0 := by ext i j; simpa using h i j
      rw [this]; simp
    rcases p with p' | ⟨⟩ <;> rcases q with q' | ⟨⟩
    · have hDN : N.map D = Matrix.single p' q' 1 := by
        ext i j
        have := congrFun (congrFun hM (Sum.inl i)) (Sum.inl j)
        simpa [Matrix.single_apply] using this
      rw [derivation_det_single D N p' q' hDN]
      have hadj := congrFun (congrFun (RingHom.map_adjugate f N) q') p'
      change f (adjugate N q' p') = _
      have h2 : f (adjugate N q' p') = adjugate NK q' p' := hadj
      rw [h2, hNa]; simp [borderE]
    all_goals
      rw [hD0 (by intro i j; rw [hM]; simp [Matrix.single_apply])]
      simp [borderE]
  rw [hA, hB, hdetM, hdetN]
  have hbord := adjugate_fromBlocks_bordered NK uK lK dK hN
  rw [hbord]
  have hsub : (adjugate (schurZ NK uK lK dK)) = 1 := adjugate_subsingleton _
  have hdet : (fromBlocks NK uK lK dK).det = NK.det * (schurZ NK uK lK dK).det := by
    have : Invertible NK := Matrix.invertibleOfIsUnitDet NK hN
    rw [det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]; rfl
  rw [hdet, hsub]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_one]
  have : (borderU NK uK * borderV NK lK) q p = borderU NK uK q () * borderV NK lK () p := by
    simp [Matrix.mul_apply]
  rw [this]
  ring

/-- The Wronskian `B D A - A D B` is constant along `D` when `A` and `B` are affine along `D`. -/
theorem wronskian_constant (D : Derivation R Λ Λ) (A B : Λ) (hA : D (D A) = 0)
    (hB : D (D B) = 0) : D (B * D A - A * D B) = 0 := by
  rw [map_sub, Derivation.leibniz, Derivation.leibniz, hA, hB]
  simp only [smul_eq_mul]; ring

end generic

end SkewRibbonRecognition
