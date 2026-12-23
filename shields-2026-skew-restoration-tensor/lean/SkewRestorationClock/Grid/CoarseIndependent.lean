/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoarseIndependent.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Grid.CoarseSquare
import SkewRestorationClock.Operators.WordLink

/-!
# The coarse square is nonsingular for independent coarse letters

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`, proof): "The matrix in `eq:coarse-square` is the full coarse Jacobi--Trudi
square.  Its determinant is nonzero by independence of the `c_j`."

For a profile `P` (the coarse child) the flags `Y_c`, `X_c` are the supports of the words `Y`, `X`
of its diagram: the ranges of the beta lists `ζ`, `ξ` (`mem_zetaFlags_iff`, `mem_xiFlags_iff`),
both of cardinality `n + 1` (`card_zetaFlags`, `card_xiFlags`).  The coarse letters are the
coefficients of the series `coarseLetters φ`, the images `φ(h_k)` of the generators of `Λ` under a
ring homomorphism `φ : Λ → K`.  `coarseNonsingular_of_injective` proves `CoarseNonsingular` of the
flags when `φ` is injective, which is the independence of the `c_j`: the determinant of the full
square is the image of the Schur function of the child, nonzero in `Λ`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries Finset

variable {K : Type*} [Field K]

/-- The coarse letters: the series with coefficients `φ(h_k)`, `h_0 = 1`. -/
noncomputable def coarseLetters (φ : Lambda →+* K) : K⟦X⟧ :=
  PowerSeries.mk fun k => φ (hPos k)

theorem constantCoeff_coarseLetters (φ : Lambda →+* K) : constantCoeff (coarseLetters φ) = 1 := by
  simp [coarseLetters, ← coeff_zero_eq_constantCoeff_apply, hPos]

section Flags

variable {n : ℕ} (P : Profile n)

/-- The flag `Y_c` of the coarse child `P`: the range of the beta list `ζ`. -/
noncomputable def zetaFlags : Finset ℕ := Finset.univ.image fun j : Fin (n + 1) => (P.zeta j).toNat

/-- The flag `X_c` of the coarse child `P`: the range of the beta list `ξ`. -/
noncomputable def xiFlags : Finset ℕ := Finset.univ.image fun j : Fin (n + 1) => (P.xi j).toNat

theorem toNat_zeta_injective : Function.Injective fun j : Fin (n + 1) => (P.zeta j).toNat := by
  intro i j h
  have hi := P.zeta_nonneg i
  have hj := P.zeta_nonneg j
  exact P.zeta_strictAnti.injective (by simp only at h; omega)

theorem toNat_xi_injective : Function.Injective fun j : Fin (n + 1) => (P.xi j).toNat := by
  intro i j h
  have hi := P.xi_pos i
  have hj := P.xi_pos j
  exact P.xi_strictAnti.injective (by simp only at h; omega)

theorem card_zetaFlags : (zetaFlags P).card = n + 1 := by
  rw [zetaFlags, Finset.card_image_of_injective _ (toNat_zeta_injective P)]; simp

theorem card_xiFlags : (xiFlags P).card = n + 1 := by
  rw [xiFlags, Finset.card_image_of_injective _ (toNat_xi_injective P)]; simp

/-- The flag `Y_c` is the support of the word `Y` of the diagram. -/
theorem mem_zetaFlags_iff (k : ℕ) : k ∈ zetaFlags P ↔ wordY P.cells k = 1 := by
  rw [Operators.Prof.wordY_cells_eq_one_iff, zetaFlags, Finset.mem_image]
  constructor
  · rintro ⟨j, -, hj⟩
    exact ⟨j, by have := P.zeta_nonneg j; omega⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, Finset.mem_univ _, by omega⟩

/-- The flag `X_c` is the support of the word `X` of the diagram. -/
theorem mem_xiFlags_iff (k : ℕ) : k ∈ xiFlags P ↔ wordX P.cells k = 1 := by
  rw [Operators.Prof.wordX_cells_eq_one_iff, xiFlags, Finset.mem_image]
  constructor
  · rintro ⟨j, -, hj⟩
    exact ⟨j, by have := P.xi_pos j; omega⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, Finset.mem_univ _, by omega⟩

/-- The index of a row flag: `i ↦ ξ_i`. -/
noncomputable def xiEquiv : Fin (n + 1) ≃ xiFlags P :=
  Equiv.ofBijective (fun j => ⟨(P.xi j).toNat, by
    simp only [xiFlags, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨j, rfl⟩⟩)
    ⟨fun i j h => toNat_xi_injective P (congrArg Subtype.val h), fun ⟨k, hk⟩ => by
      simp only [xiFlags, Finset.mem_image, Finset.mem_univ, true_and] at hk
      obtain ⟨j, hj⟩ := hk
      exact ⟨j, Subtype.ext hj⟩⟩

/-- The index of a column flag: `j ↦ ζ_j`. -/
noncomputable def zetaEquiv : Fin (n + 1) ≃ zetaFlags P :=
  Equiv.ofBijective (fun j => ⟨(P.zeta j).toNat, by
    simp only [zetaFlags, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨j, rfl⟩⟩)
    ⟨fun i j h => toNat_zeta_injective P (congrArg Subtype.val h), fun ⟨k, hk⟩ => by
      simp only [zetaFlags, Finset.mem_image, Finset.mem_univ, true_and] at hk
      obtain ⟨j, hj⟩ := hk
      exact ⟨j, Subtype.ext hj⟩⟩

end Flags

variable {n : ℕ}

/-- **The coarse square of a profile is the Jacobi--Trudi matrix of its beta lists**, with the
letters mapped by `φ`. -/
theorem coarseSquare_eq_jtMatrix (P : Profile n) (φ : Lambda →+* K) (i j : Fin (n + 1)) :
    coarseSquare (coarseLetters φ) (zetaFlags P) (xiFlags P)
        (xiEquiv P i) (zetaEquiv P j) =
      φ (jtMatrix P.xi P.zeta i j) := by
  have hz := P.zeta_nonneg j
  have hx := P.xi_pos i
  have e1 : ((xiEquiv P i : xiFlags P) : ℕ) = (P.xi i).toNat := rfl
  have e2 : ((zetaEquiv P j : zetaFlags P) : ℕ) = (P.zeta j).toNat := rfl
  simp only [coarseSquare, Matrix.of_apply, e1, e2, jtMatrix, coarseLetters, coeff_mk]
  by_cases h : (P.zeta j).toNat ≤ (P.xi i).toNat
  · have h' : ¬ (P.xi i - P.zeta j < 0) := by omega
    simp only [h, ↓reduceIte, hh, h']
    congr 2
    omega
  · have h' : P.xi i - P.zeta j < 0 := by omega
    simp only [h, ↓reduceIte, hh, h', map_zero]

/-- **`CoarseNonsingular` from independence of the coarse letters.**  If `φ : Λ → K` is injective
(the letters `c_k = φ(h_k)` are independent), the coarse square of the flags of a profile is
nonsingular: its determinant is the image of the Schur function of the child. -/
theorem coarseNonsingular_of_injective (P : Profile n) {φ : Lambda →+* K}
    (hφ : Function.Injective φ) :
    CoarseNonsingular (coarseLetters φ) (zetaFlags P) (xiFlags P) := by
  classical
  set N : Matrix (Fin (n + 1)) (Fin (n + 1)) K := (jtMatrix P.xi P.zeta).map φ with hN
  have hdet : N.det ≠ 0 := by
    rw [hN, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    intro h
    have h0 : (jtMatrix P.xi P.zeta).det = 0 := hφ (h.trans (map_zero φ).symm)
    exact det_jtMatrix_ne_zero P.xi_strictAnti P.zeta_strictAnti
      (fun i => by have := P.xi_sub_zeta i; have := P.r_pos i; omega) h0
  have hinj : Function.Injective N.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hdet))
  have key : ∀ z : zetaFlags P → K, ∀ i : Fin (n + 1),
      (coarseSquare (coarseLetters φ) (zetaFlags P) (xiFlags P)).mulVec z
          (xiEquiv P i) = N.mulVec (fun j => z (zetaEquiv P j)) i := by
    intro z i
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (zetaEquiv P)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coarseSquare_eq_jtMatrix]
    rfl
  intro z z' h
  have h1 : N.mulVec (fun j => z (zetaEquiv P j)) =
      N.mulVec (fun j => z' (zetaEquiv P j)) := by
    funext i
    rw [← key, ← key, h]
  have h2 := hinj h1
  funext y
  obtain ⟨j, rfl⟩ := (zetaEquiv P).surjective y
  exact congrFun h2 j

/-- **The generic letters satisfy the independence hypothesis**: over `LambdaField = Frac Λ` the
canonical map `Λ → Frac Λ` is injective, so the coarse square of every profile is nonsingular for
the letters `h_k` themselves. -/
theorem coarseNonsingular_generic (P : Profile n) :
    CoarseNonsingular (coarseLetters (algebraMap Lambda LambdaField)) (zetaFlags P) (xiFlags P) :=
  coarseNonsingular_of_injective P (IsFractionRing.injective Lambda LambdaField)

end SkewRestorationClock.Grid
