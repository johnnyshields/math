-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LetterIndependence.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LetterIndependence.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LetterIndependence.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LetterTransfer
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# The letters of a chart are algebraically independent

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`): the letters `h_n`, `0 < n < M`, of the
alphabet of a chart are algebraically independent over `ℚ` in its coordinate field, whenever the
alphabet specializes to the letters of `Λ` below `M`.

Let `R` be a commutative `ℚ`-algebra with letters `hR : ℕ+ → R`, `f : R → K` an injective
`ℚ`-algebra map into a field and `φ : R → Frac Λ` a `ℚ`-algebra map with `φ (hR n) = h_n` for
`n < M`.  Since `Λ = ℚ[h_1, h_2, …]` is a polynomial ring in the letters, the images
`f (hR n)`, `n < M`, are algebraically independent (`letters_algebraicIndependent`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

/-- **Algebraic independence of the letters below `M`.** -/
theorem letters_algebraicIndependent {R K : Type*} [CommRing R] [Algebra ℚ R] [Field K]
    [Algebra ℚ K] (f : R →ₐ[ℚ] K) (hf : Function.Injective f)
    (φ : R →ₐ[ℚ] FractionRing Lambda) (hR : ℕ+ → R) (M : ℕ)
    (hφ : ∀ n : ℕ+, (n : ℕ) < M → φ (hR n) = algebraMap Lambda (FractionRing Lambda) (hh n)) :
    AlgebraicIndependent ℚ (fun n : {n : ℕ+ // (n : ℕ) < M} => f (hR n.1)) := by
  classical
  have hX : AlgebraicIndependent ℚ (fun n : ℕ+ => (MvPolynomial.X n : Lambda)) :=
    MvPolynomial.algebraicIndependent_X ℕ+ ℚ
  have hΛ : AlgebraicIndependent ℚ
      (fun n : ℕ+ => algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n : Lambda)) :=
    hX.map' (f := (IsScalarTower.toAlgHom ℚ Lambda (FractionRing Lambda)))
      (IsFractionRing.injective Lambda (FractionRing Lambda))
  have hsub : AlgebraicIndependent ℚ
      (fun n : {n : ℕ+ // (n : ℕ) < M} =>
        algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n.1 : Lambda)) :=
    hΛ.comp _ Subtype.val_injective
  have hφR : AlgebraicIndependent ℚ (fun n : {n : ℕ+ // (n : ℕ) < M} => φ (hR n.1)) := by
    have : (fun n : {n : ℕ+ // (n : ℕ) < M} => φ (hR n.1)) =
        fun n => algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n.1 : Lambda) := by
      funext n
      rw [hφ n.1 n.2]
      congr 1
      exact hh_pnat n.1
    rw [this]; exact hsub
  have hR' : AlgebraicIndependent ℚ (fun n : {n : ℕ+ // (n : ℕ) < M} => hR n.1) :=
    AlgebraicIndependent.of_comp φ hφR
  exact hR'.map' hf

end SkewRibbonRecognition
