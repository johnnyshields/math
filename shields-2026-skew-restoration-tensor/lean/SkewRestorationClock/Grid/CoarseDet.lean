/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoarseDet.lean (dependency closure of the cell admission)
import SkewRestorationClock.Strip.WordsCoarseLetters

/-!
# The padded inverse of a coarse square from independence of the low letters

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "The
`c_j`, `j > 0`, are independent by the coframe coordinates on a sufficiently long strip".

`Strip.det_properSquare_coarse_ne_zero` takes a homomorphism `φ : Λ → Frac Λ` injective on all of
`Λ`.  The proper square of a profile of span `≤ m` involves only `h_1, …, h_m`, so it needs
injectivity only on `ℚ[h_1, …, h_m]`: `det_properSquare_ne_zero_of_le`.  For a series `H` with
`H_0 = 1`, the evaluation `ℚ[x_1, …, x_m] → Frac Λ` at `H_1, …, H_m` being injective gives the
padded inverse of the square of every profile of span `≤ m` (`exists_paddedInverse_of_aeval`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Matrix
  MvPolynomial

/-- The embedding `ℚ[x_1, …, x_m] → Λ`, `x_i ↦ h_i`. -/
noncomputable def lowLetters (m : ℕ) : MvPolynomial (Fin m) ℚ →ₐ[ℚ] Lambda :=
  MvPolynomial.aeval (fun i : Fin m => hPos ((i : ℕ) + 1))

theorem hh_mem_range (m : ℕ) {a : ℤ} (ha : a ≤ m) : hh a ∈ (lowLetters m).range := by
  by_cases h : a < 0
  · rw [hh_of_neg h]; exact Subalgebra.zero_mem _
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h)
    rw [hh_natCast]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hPos_zero]; exact Subalgebra.one_mem _
    · refine ⟨MvPolynomial.X ⟨k - 1, by omega⟩, ?_⟩
      have e : lowLetters m (MvPolynomial.X ⟨k - 1, by omega⟩) = hPos (k - 1 + 1) :=
        MvPolynomial.aeval_X _ _
      change lowLetters m _ = _
      rw [e]
      congr 1; omega

theorem det_jtMatrix_mem_range {k : ℕ} (ξ ζ : Fin k → ℤ) (m : ℕ) (h : ∀ i j, ξ i - ζ j ≤ m) :
    (jtMatrix ξ ζ).det ∈ (lowLetters m).range := by
  let M : Matrix (Fin k) (Fin k) (lowLetters m).range :=
    Matrix.of fun i j => ⟨hh (ξ i - ζ j), hh_mem_range m (h i j)⟩
  have e : jtMatrix ξ ζ = ((lowLetters m).range.val.toRingHom).mapMatrix M := by
    ext i j; rfl
  rw [e, ← RingHom.map_det]
  exact (M.det).2

/-- **The proper square of a profile of span `≤ m` at the coarse letters of a `φ` that is nonzero on
nonzero polynomials in `h_1, …, h_m`.** -/
theorem det_properSquare_ne_zero_of_le {n : ℕ} (P : Profile n) {φ : Lambda →+* LambdaField}
    {m : ℕ} (hm : Prof.span P ≤ m)
    (hφ : ∀ q : MvPolynomial (Fin m) ℚ, q ≠ 0 → φ (lowLetters m q) ≠ 0) :
    (squareOf (mulMat (Prof.span P) (coarseSeries φ)) (Prof.properPairing P)).det ≠ 0 := by
  have e : (squareOf (mulMat (Prof.span P) (coarseSeries φ)) (Prof.properPairing P)).det =
      φ (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := by
    rw [Prof.properPairing, det_squareOf_selectEquiv, RingHom.map_det]
    congr 1
    ext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, jtMatrix,
      Function.comp_apply]
    exact mulMat_coarse_rowIdx_colIdx P φ i.succ j.castSucc
  rw [e]
  have hne := det_jtMatrix_ne_zero (P.xi_strictAnti.comp_strictMono (Fin.strictMono_succ))
    (P.zeta_strictAnti.comp_strictMono (Fin.strictMono_castSucc))
    (fun i => P.zeta_le_xi_succ i)
  obtain ⟨q, hq⟩ := det_jtMatrix_mem_range (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) m
    (fun i j => by
      have h1 := Prof.xi_le_span P i.succ
      have h2 := P.zeta_nonneg j.castSucc
      have h3 := P.xi_pos i.succ
      simp only [Function.comp_apply]
      omega)
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hne (by rw [← hq]; simp)
  rw [← hq]
  exact hφ q hq0

/-- The homomorphism `Λ → Frac Λ`, `h_k ↦ H_k`. -/
noncomputable def seriesPhi (H : LambdaField⟦X⟧) : Lambda →ₐ[ℚ] LambdaField :=
  MvPolynomial.aeval (fun k : ℕ+ => coeff (k : ℕ) H)

theorem coarseSeries_seriesPhi (H : LambdaField⟦X⟧) (h0 : coeff 0 H = 1) :
    coarseSeries (seriesPhi H).toRingHom = H := by
  ext k
  rw [coeff_coarseSeries]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [hPos_zero, map_one, h0]
  · have : hPos k = X ⟨k, hk⟩ := hPos_pnat ⟨k, hk⟩
    change seriesPhi H (hPos k) = _
    rw [this]
    exact MvPolynomial.aeval_X _ _

theorem seriesPhi_lowLetters (H : LambdaField⟦X⟧) (m : ℕ) (q : MvPolynomial (Fin m) ℚ) :
    seriesPhi H (lowLetters m q) =
      MvPolynomial.aeval (fun i : Fin m => coeff ((i : ℕ) + 1) H) q := by
  have : (seriesPhi H).comp (lowLetters m) =
      MvPolynomial.aeval (fun i : Fin m => coeff ((i : ℕ) + 1) H) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, lowLetters, MvPolynomial.aeval_X]
    have : hPos ((i : ℕ) + 1) = X ⟨(i : ℕ) + 1, by omega⟩ := hPos_pnat ⟨(i : ℕ) + 1, by omega⟩
    rw [this]
    exact MvPolynomial.aeval_X _ _
  exact congrArg (fun f => f q) this

/-- **The padded inverse of the square of every profile of span `≤ m`**, from the injectivity of
the evaluation of `ℚ[x_1, …, x_m]` at `H_1, …, H_m`. -/
theorem exists_paddedInverse_of_aeval {n : ℕ} (P : Profile n) {H : LambdaField⟦X⟧}
    (h0 : coeff 0 H = 1) {m : ℕ} (hm : Prof.span P ≤ m)
    (hinj : Function.Injective (MvPolynomial.aeval (fun i : Fin m => coeff ((i : ℕ) + 1) H) :
      MvPolynomial (Fin m) ℚ →ₐ[ℚ] LambdaField)) :
    ∃ L : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField,
      IsPaddedInverse (mulMat (Prof.span P) H) L
        (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P)) := by
  have hφ : ∀ q : MvPolynomial (Fin m) ℚ, q ≠ 0 →
      (seriesPhi H).toRingHom (lowLetters m q) ≠ 0 := by
    intro q hq h
    have h' : seriesPhi H (lowLetters m q) = 0 := h
    rw [seriesPhi_lowLetters] at h'
    exact hq (hinj (by rw [h', map_zero]))
  have hd := det_properSquare_ne_zero_of_le P hm hφ
  rw [coarseSeries_seriesPhi H h0] at hd
  exact ⟨_, isPaddedInverse_paddedInv _ _ hd⟩

end SkewRestorationClock.Strip
