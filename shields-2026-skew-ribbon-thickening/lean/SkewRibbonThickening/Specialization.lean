/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.BoundaryBoard

/-!
# Specializing the complete alphabet

Formalizes the use of one physical alphabet in `prop:complement` and
`thm:aligned-inverse` of `shields-2026-skew-ribbon-thickening.tex`.
A specialization of a whole equality need not be injective. The actual
diagonal private determinant must nevertheless stay nonzero.
-/

namespace SkewRibbonThickening

open SkewGluing BoundaryBoard

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- Evaluate all occurrences of the same positive index at the same letter. -/
noncomputable def specializeLetters (letters : ℤ → F) : Lambda →ₐ[ℚ] F :=
  MvPolynomial.aeval fun j : ℕ+ => letters ((j : ℕ) : ℤ)

/-- The ring evaluation realizes the signed alphabet, including the physical unit. -/
theorem specializeLetters_hh (letters : ℤ → F) (hneg : ∀ j < 0, letters j = 0)
    (h₀ : letters 0 = 1) (j : ℤ) : specializeLetters letters (hh j) = letters j := by
  rcases lt_trichotomy j 0 with hn | rfl | hp
  · rw [hh_of_neg hn, hneg _ hn, map_zero]
  · rw [hh_zero, h₀, map_one]
  · let k : ℕ+ := ⟨j.toNat, by omega⟩
    have hk : ((k : ℕ) : ℤ) = j := by dsimp [k]; omega
    rw [← hk, hh_pnat]
    exact MvPolynomial.aeval_X _ _

/-- A native whole equality gives equality of the complete reduced boards after every signed
specialization that preserves nonsingularity of the repeated diagonal block. -/
theorem outer_eq_of_whole_under_specialization {r m l : ℕ} (B : Period (r + 1)) (hb : B.Valid)
    (t v : Grid m l) (h : ℤ → F) (hn : ∀ j < 0, h j = 0) (hz : h 0 = 1)
    (hg : (G B h 0).det ≠ 0)
    (he : cellSchur (thickening B.a (parentProfile B hb t)).cells =
      cellSchur (thickening B.a (parentProfile B hb v)).cells) :
    (outerBoard B t h).det = (outerBoard B v h).det := by
  let f := (specializeLetters h).toRingHom
  have hh' : f ∘ hh = h := funext (specializeLetters_hh h hn hz)
  have res := det_outerBoard_eq_of_cellSchur_eq_of_det_ne_zero f B hb t v
    (by rw [hh']; exact hg) he
  rwa [hh'] at res

end SkewRibbonThickening
