/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/BoardBlocks.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.BoardSystem
import SkewRestorationClock.Ribbon.ExtremeExpansion

/-!
# The blocks of a board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): "Splitting at returns to zero of the weak height gives positive
components, isolated common flags (units) and vacancies."

For an increasingly paired selected square with each column at most its row, the components
`compIdx e` are either units (one column equal to its row) or positive blocks.  `PosBlock e k` is the
increasing enumeration `φ` of a positive block with the connectivity conditions; `block_cases`
produces it for every block that is not a unit.  The block determinant is the determinant of the
Jacobi--Trudi matrix of the lists `(e φ_i)`, `(φ_i)` (`PosBlock.bdet_eq`), the opening column is
`φ 0` and the closing row `φ n`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries

section Blocks

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

/-- The determinant of the diagonal block `k` of the selected square. -/
noncomputable def bdet (e : C ≃ I) (k : ℕ) : Lambda :=
  ((matΛ e).toSquareBlock (compIdx e) k).det

/-- The increasing enumeration of a positive block. -/
structure PosBlock (e : C ≃ I) (k : ℕ) where
  n : ℕ
  φ : Fin (n + 1) ≃o {c : C // compIdx e c = k}
  hint : ∀ t : Fin n, (((φ t.succ).1 : C) : Fin (m + 1)).val ≤
    ((e (φ t.castSucc).1 : Fin (m + 1)) : ℕ)
  hpos : (((φ 0).1 : C) : Fin (m + 1)).val < ((e (φ 0).1 : Fin (m + 1)) : ℕ)

/-- **Every block is a unit or a positive block.** -/
theorem block_cases (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (k : ℕ)
    (hk : ∃ c : C, compIdx e c = k) :
    (∃ c₀ : C, compIdx e c₀ = k ∧ (∀ c : C, compIdx e c = k → c = c₀) ∧
        ((e c₀ : Fin (m + 1)) : ℕ) = (c₀ : Fin (m + 1))) ∨ Nonempty (PosBlock e k) := by
  classical
  obtain ⟨c0, rfl⟩ := hk
  obtain ⟨n, φ, hint⟩ := component_enum he c0
  have hpos_lt : ∀ i j : Fin (n + 1), i < j →
      (((φ i).1 : C) : Fin (m + 1)).val < (((φ j).1 : C) : Fin (m + 1)).val := fun i j hij => by
    have := φ.strictMono hij
    exact this
  by_cases hu : n = 0 ∧ (((φ 0).1 : C) : Fin (m + 1)).val = ((e (φ 0).1 : Fin (m + 1)) : ℕ)
  · left
    obtain ⟨hn0, hu⟩ := hu
    refine ⟨(φ 0).1, (φ 0).2, ?_, hu.symm⟩
    intro c hc
    obtain ⟨s, hs⟩ := φ.surjective ⟨c, hc⟩
    have : s = 0 := Fin.ext (by have := s.2; omega)
    subst this
    exact congrArg Subtype.val hs.symm
  · right
    refine ⟨⟨n, φ, hint, ?_⟩⟩
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have := hweak (φ 0).1
      have : ¬ ((((φ 0).1 : C) : Fin (m + 1)).val = ((e (φ 0).1 : Fin (m + 1)) : ℕ)) :=
        fun h => hu ⟨h0, h⟩
      omega
    · have h1 := hint ⟨0, h0⟩
      have h2 := hpos_lt 0 ⟨1, by omega⟩ (by simp [Fin.lt_def])
      simp only [Fin.succ_mk, Fin.castSucc_mk] at h1
      have h1' : (((φ ⟨1, by omega⟩).1 : C) : Fin (m + 1)).val ≤
          ((e (φ ⟨0, by omega⟩).1 : Fin (m + 1)) : ℕ) := h1
      have : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
      rw [this] at h1'
      omega

namespace PosBlock

variable {e : C ≃ I} {k : ℕ} (P : PosBlock e k)

/-- The rows of the block, in increasing order. -/
def rows : Fin (P.n + 1) → ℤ := fun i => (((e (P.φ i).1 : Fin (m + 1)) : ℕ) : ℤ)

/-- The columns of the block, in increasing order. -/
def cols : Fin (P.n + 1) → ℤ := fun i => ((((P.φ i).1 : C) : Fin (m + 1)).val : ℤ)

/-- The opening column. -/
def openC : C := (P.φ 0).1

/-- The element of `C` whose row is the closing row. -/
def closeC : C := (P.φ (Fin.last P.n)).1

theorem bdet_eq : bdet e k = (jtInc P.rows P.cols).det := by
  unfold bdet
  rw [← Matrix.det_submatrix_equiv_self P.φ.toEquiv]
  congr 1
  ext i j
  simp only [Matrix.toSquareBlock_def, Matrix.submatrix_apply, matΛ_apply, jtInc,
    Matrix.of_apply, rows, cols]
  rfl

end PosBlock

end Blocks

end SkewRestorationClock.Ribbon
