/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.OrdPinBlockSolve
import SkewRibbonRecognition.Cofaces.LandingSupportGen

/-!
# The threshold block structure of a Jacobi-Trudi matrix

Formalizes the arithmetic part of `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: for the
rotated proper matrix `T = (h_{ξ_i - ζ_j})` and a threshold `θ = s + r`, let `P` be the rows with
`ξ ≥ θ` (the only rows that can carry a letter `h_n` with `n ≥ θ` against a column `ζ ≥ 0`) and
`Cθ` the columns with `ζ ≥ θ`.

* `thr_zero_block`: for a row `i ∉ P` and a column in `Cθ`, the entry is `0` (negative index).
* `thr_T11_index`: for rows in `P` and columns in `Cθ`, the index `ξ - ζ` is at most `ξmax - θ`; so
  with `ξmax - θ < v` the entries are letters of index at most `v`.
* `thr_det_Q`: with `#P = #Cθ`, the block of the rows outside `P` against the columns outside `Cθ`
  is invertible when `T` is.
* `thr_det_P`: likewise for the rows `P` against the columns `Cθ`.

The hypothesis `#P = #Cθ` of the two determinant lemmas fails for the rotated proper matrix in a
sixth of the classes measured; the profile uses the first `#P` columns instead (`BlockSplit`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

section

variable {K : Type*} [Field K] {k : ℕ}

/-- Rows with `ξ ≥ θ`. -/
def thrRows (ξ : Fin k → ℤ) (θ : ℤ) : Finset (Fin k) := Finset.univ.filter fun i => θ ≤ ξ i

/-- Columns with `ζ ≥ θ`. -/
def thrCols (ζ : Fin k → ℤ) (θ : ℤ) : Finset (Fin k) := Finset.univ.filter fun j => θ ≤ ζ j

theorem thr_zero_block (hk : ℤ → K) (hneg : ∀ n, n < 0 → hk n = 0) (ξ ζ : Fin k → ℤ) (θ : ℤ)
    (i : Fin k) (hi : i ∉ thrRows ξ θ) (j : Fin k) (hj : j ∈ thrCols ζ θ) :
    jtK hk ξ ζ i j = 0 := by
  have h1 : ξ i < θ := by
    by_contra h
    exact hi (by simp [thrRows]; omega)
  have h2 : θ ≤ ζ j := by simpa [thrCols] using hj
  show hk (ξ i - ζ j) = 0
  exact hneg _ (by omega)

theorem thr_T11_index (ξ ζ : Fin k → ℤ) (θ ξmax : ℤ) (hξ : ∀ i, ξ i ≤ ξmax) (i : Fin k)
    (hj : ∀ j ∈ thrCols ζ θ, θ ≤ ζ j) (j : Fin k) (hjC : j ∈ thrCols ζ θ) :
    ξ i - ζ j ≤ ξmax - θ := by
  have := hj j hjC
  have := hξ i
  omega

/-- The rows outside `P` against the columns outside `Cθ` form an invertible block. -/
theorem thr_det_Q (hk : ℤ → K) (hneg : ∀ n, n < 0 → hk n = 0) (ξ ζ : Fin k → ℤ) (θ : ℤ)
    (hdet : (jtK hk ξ ζ).det ≠ 0)
    (hcard : (thrRows ξ θ)ᶜ.card = (thrCols ζ θ)ᶜ.card) :
    (Matrix.of fun (a b : Fin (thrCols ζ θ)ᶜ.card) =>
      jtK hk ξ ζ (((((thrRows ξ θ)ᶜ).equivFin.trans (finCongr hcard)).symm a :
          ((thrRows ξ θ)ᶜ : Finset (Fin k))) : Fin k)
        ((((thrCols ζ θ)ᶜ).equivFin.symm b : ((thrCols ζ θ)ᶜ : Finset (Fin k))) : Fin k)).det
      ≠ 0 :=
  block_det_ne_zero (jtK hk ξ ζ) hdet _ _ hcard fun i hi j hj => by
    simp only [Finset.mem_compl, not_not] at hi hj
    exact thr_zero_block hk hneg ξ ζ θ i hi j hj

/-- The rows `P` against the columns `Cθ` form an invertible block (transposed statement). -/
theorem thr_det_P (hk : ℤ → K) (hneg : ∀ n, n < 0 → hk n = 0) (ξ ζ : Fin k → ℤ) (θ : ℤ)
    (hdet : (jtK hk ξ ζ).det ≠ 0)
    (hcard : (thrCols ζ θ).card = (thrRows ξ θ).card) :
    (Matrix.of fun (a b : Fin (thrRows ξ θ).card) =>
      (jtK hk ξ ζ)ᵀ (((((thrCols ζ θ)).equivFin.trans (finCongr hcard)).symm a :
          ((thrCols ζ θ) : Finset (Fin k))) : Fin k)
        ((((thrRows ξ θ)).equivFin.symm b : ((thrRows ξ θ) : Finset (Fin k))) : Fin k)).det
      ≠ 0 :=
  block_det_ne_zero (jtK hk ξ ζ)ᵀ (by rwa [Matrix.det_transpose]) _ _ hcard fun j hj i hi => by
    simp only [Matrix.transpose_apply]
    exact thr_zero_block hk hneg ξ ζ θ i hi j hj

end

end SkewRibbonRecognition
