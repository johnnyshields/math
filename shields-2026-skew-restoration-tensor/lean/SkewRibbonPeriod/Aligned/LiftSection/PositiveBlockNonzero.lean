-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockNonzero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockNonzero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockNonzero.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveBlockProbe

/-!
# The first-row-deleted minor of the upper block is a nonzero polynomial

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`).

For a profile `P` and `c ≤ n`, the minor of `blockMat` without its first row has rows
`ξ_1, …, ξ_c` and columns `ζ_0, …, ζ_{c-1}`.  Since `ζ_k ≤ ξ_{k+1}` it is the evaluation of the
Jacobi-Trudi determinant `blockDet`, whose diagonal monomial has coefficient one, so `blockDet` is
a nonzero element of `Λ` (`blockDet_ne_zero`) and `signedMinor (blockMat φ₀ P c _) 0` is its image
(`signedMinor_blockMat_zero`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

variable {K : Type*} [Field K]

/-- The Jacobi-Trudi determinant of the rows `ξ_1, …, ξ_c` and columns `ζ_0, …, ζ_{c-1}`. -/
noncomputable def blockDet {m : ℕ} (P : Profile m) (c : ℕ) (hc : c ≤ m) : Lambda :=
  betaDet (fun i : Fin c => P.xi ⟨i + 1, by have := i.2; omega⟩)
    (fun k : Fin c => P.zeta ⟨k, by have := k.2; omega⟩)

/-- **The block determinant is a nonzero element of `Λ`.** -/
theorem blockDet_ne_zero {m : ℕ} (P : Profile m) (c : ℕ) (hc : c ≤ m) : blockDet P c hc ≠ 0 := by
  have hext := betaDet_extremal
    (ξ := fun i : Fin c => P.xi ⟨i + 1, by have := i.2; omega⟩)
    (ζ := fun k : Fin c => P.zeta ⟨k, by have := k.2; omega⟩)
    (fun a b hab => P.xi_strictAnti (Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 hab; omega)))
    (fun a b hab => P.zeta_strictAnti (Fin.mk_lt_mk.2 (Fin.lt_def.1 hab)))
    (fun i => by
      have := P.zeta_le_xi_succ (⟨i, by have := i.2; omega⟩ : Fin m)
      simpa using this)
  intro h0
  have := hext.1
  unfold blockDet at h0
  rw [h0] at this
  simp at this

/-- **The first-row-deleted signed minor of the block is the image of `blockDet`.** -/
theorem signedMinor_blockMat_zero (φ₀ : Lambda →+* K) {m : ℕ} (P : Profile m) (c : ℕ) (hc : c ≤ m) :
    signedMinor (blockMat φ₀ P c hc) 0 = φ₀ (blockDet P c hc) := by
  unfold blockDet betaDet signedMinor blockMat
  rw [RingHom.map_det]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  congr 1

end SkewRibbonPeriod
