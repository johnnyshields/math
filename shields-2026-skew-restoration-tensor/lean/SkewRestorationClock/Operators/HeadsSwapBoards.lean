/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSwapBoards.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsSwapAssemble

/-!
# The mate reference is a source head modulo `E_0`, from the rows below the first

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`, `lem:transverse`).

Every principal projection block of a board at a window with the plain inclusions has the same rows
below the first as the initial block (`proj_blk_row_eq`, for the board and for its turn).  Write
`Bs` for the mate head at `s₀` and `Bs'` for its adjoint, which is the minus head at `M - s₀`
(`blk_projOp_adj_antiT`).  If the rows below the first of `Bs`, `Bs'` are those of the initial
blocks of the mate, if the same
holds for the source heads `F_1^±` and the initial blocks of the source, and if the initial blocks
of
mate and source are equal in the oriented reading, then `A - F_1^+` and the paired sums differ in
the
first row only, and `hswap_plain` (or `hswap_turned` for the half-turn orientation) gives the
matching of
the reference `A = B_{s₀}^+ - c E_0` with a source head modulo `K E_0` (`hswap_of_rows`,
`hswap_of_rows_turned`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {M : ℕ}

/-- A matrix whose rows below the first vanish is a first-row matrix. -/
theorem firstRow_of_rows (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (h : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, X i j = 0) :
    ∃ δ : Fin (w + 1) → K, X = Matrix.vecMulVec (e0 w) δ := by
  refine ⟨fun j => X 0 j, ?_⟩
  ext i j
  by_cases hi : i = 0
  · subst hi; simp [Matrix.vecMulVec_apply, e0]
  · simp [Matrix.vecMulVec_apply, e0, hi, h i hi j]

/-- **`hswap`, plain orientation, from the rows below the first.** -/
theorem hswap_of_rows (hW : constantCoeff W ≠ 0) (c : K)
    (Bs P0H P0Hm P0F P0Fm : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hBs : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, Bs i j = P0H i j)
    (hBs' : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, adj (gram w W) Bs i j = P0Hm i j)
    (hF : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, Fp 1 i j = P0F i j)
    (hF' : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, Fm 1 i j = P0Fm i j)
    (hinit : P0H = P0F) (hinit' : P0Hm = P0Fm)
    (hP : ∃ c : K, Fp (M - 1) = Fp 1 + c • E0 w W)
    (hstar : Fp (M - 1) = adj (gram w W) (Fm 1)) :
    ∃ c' : K, Bs - c • E0 w W = Fp 1 + c' • E0 w W := by
  have hE : E0 w W = Matrix.vecMulVec (e0 w) (rhoRow w W) := rfl
  have hE' : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, E0 w W i j = 0 := fun i hi j => by
    simp [hE, Matrix.vecMulVec_apply, e0, hi]
  obtain ⟨δ, hδ⟩ := firstRow_of_rows (Bs - c • E0 w W - Fp 1) fun i hi j => by
    simp [Matrix.sub_apply, hE' i hi j, hBs i hi j, hF i hi j, hinit]
  obtain ⟨ψ, hψ⟩ := firstRow_of_rows
    ((Fp 1 + Fm 1) - ((Bs - c • E0 w W) + adj (gram w W) (Bs - c • E0 w W))) fun i hi j => by
    have e1 := hBs' i hi j
    rw [adj_sub, adj_smul, adj_E0 hW]
    simp [Matrix.sub_apply, Matrix.add_apply, hE' i hi j, hBs i hi j, hF i hi j, hF' i hi j, e1,
      hinit, hinit']
  exact hswap_plain hW (Bs - c • E0 w W) Fp Fm hP hstar δ ψ hδ hψ

/-- **`hswap`, half-turn orientation, from the rows below the first.** -/
theorem hswap_of_rows_turned (hW : constantCoeff W ≠ 0) (c : K)
    (Bs P0H P0Hm P0F P0Fm : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Fp Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hBs : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, Bs i j = P0H i j)
    (hBs' : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, adj (gram w W) Bs i j = P0Hm i j)
    (hF : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, Fp 1 i j = P0F i j)
    (hF' : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, Fm 1 i j = P0Fm i j)
    (hinit : P0H = P0Fm) (hinit' : P0Hm = P0F)
    (hM : ∃ c : K, Fm (M - 1) = Fm 1 + c • E0 w W)
    (hstar : Fp 1 = adj (gram w W) (Fm (M - 1))) :
    ∃ c' : K, Bs - c • E0 w W = Fm 1 + c' • E0 w W := by
  have hE : E0 w W = Matrix.vecMulVec (e0 w) (rhoRow w W) := rfl
  have hE' : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, E0 w W i j = 0 := fun i hi j => by
    simp [hE, Matrix.vecMulVec_apply, e0, hi]
  obtain ⟨δ, hδ⟩ := firstRow_of_rows (Bs - c • E0 w W - Fm 1) fun i hi j => by
    simp [Matrix.sub_apply, hE' i hi j, hBs i hi j, hF' i hi j, hinit]
  obtain ⟨ψ, hψ⟩ := firstRow_of_rows
    ((Fm 1 + Fp 1) - ((Bs - c • E0 w W) + adj (gram w W) (Bs - c • E0 w W))) fun i hi j => by
    have e1 := hBs' i hi j
    rw [adj_sub, adj_smul, adj_E0 hW]
    simp [Matrix.sub_apply, Matrix.add_apply, hE' i hi j, hBs i hi j, hF i hi j, hF' i hi j, e1,
      hinit, hinit']
  exact hswap_turned hW (Bs - c • E0 w W) Fp Fm hM hstar δ ψ hδ hψ

end SkewRestorationClock.Operators
