/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/BlockFactor.lean (border matching and window readout)
import SkewRestorationClock.Ribbon.ColorCounts

/-!
# Diagonal blocks of a weak square

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`): "A positive component with first column `a` and last row
`b` is a whole connected diagram of span `b - a`.  The determinant factors over the diagonal
blocks."

A diagonal block of the selected square of `M_H` (columns `c` of one component, paired with the rows
`e c` by an order-preserving pairing) is the determinant of `(h_{e c - c'})`.

* `block_det_eq`: the block determinant is that of the Jacobi--Trudi matrix of the sorted lists.
* `block_irreducible`: a positive block, in which each column is at most the row of its
  predecessor in the component and the first column is before its row, has irreducible determinant.
* `block_det_unit`: a block of one column equal to its row has determinant one.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries

theorem jtΛ_apply (m : ℕ) (i j : Fin (m + 1)) :
    mulMat m (PowerSeries.mk fun i => hh (i : ℤ)) i j =
      hh (((i : Fin (m + 1)) : ℤ) - ((j : Fin (m + 1)) : ℤ)) := by
  rw [mulMat_apply]
  by_cases h : (j : ℕ) ≤ (i : ℕ)
  · simp only [h, ↓reduceIte, coeff_mk]
    congr 1
    omega
  · simp only [h, ↓reduceIte]
    have : ((i : Fin (m + 1)) : ℤ) - ((j : Fin (m + 1)) : ℤ) < 0 := by omega
    simp [hh, this]

section Block

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

/-- The block determinant through an enumeration of the component. -/
theorem block_det_eq (e : C ≃ I) (b : C → ℕ) (k n : ℕ) (φ : Fin n ≃ {c : C // b c = k}) :
    ((squareOf (mulMat m (PowerSeries.mk fun i => hh (i : ℤ))) e).toSquareBlock b k).det =
      (Matrix.of fun i j : Fin n =>
        hh ((((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ) - (((φ j).1 : Fin (m + 1)) : ℕ))).det := by
  rw [← Matrix.det_submatrix_equiv_self φ]
  congr 1
  ext i j
  simp only [Matrix.toSquareBlock_def, Matrix.submatrix_apply, squareOf, Matrix.of_apply,
    jtΛ_apply, Matrix.of_apply]

/-- A block with one column equal to its row has determinant one. -/
theorem block_det_unit (e : C ≃ I) (b : C → ℕ) (k : ℕ) (c₀ : C) (hc₀ : b c₀ = k)
    (hone : ∀ c : C, b c = k → c = c₀) (he : ((e c₀ : Fin (m + 1)) : ℕ) = (c₀ : Fin (m + 1))) :
    ((squareOf (mulMat m (PowerSeries.mk fun i => hh (i : ℤ))) e).toSquareBlock b k).det = 1 := by
  let φ : Fin 1 ≃ {c : C // b c = k} :=
    { toFun := fun _ => ⟨c₀, hc₀⟩
      invFun := fun _ => 0
      left_inv := fun i => Subsingleton.elim _ _
      right_inv := fun c => Subtype.ext (hone c.1 c.2).symm }
  rw [block_det_eq e b k 1 φ]
  simp [φ, he, hh_zero]

/-- **A positive block is a connected whole function, hence irreducible.**  The component is
enumerated increasingly by `φ`; the pairing `e` is order preserving, each column is at most the row
of its predecessor in the component (the weak height is positive inside), and the first column is
before its row. -/
theorem block_irreducible (e : C ≃ I) (b : C → ℕ) (k n : ℕ)
    (φ : Fin (n + 1) ≃o {c : C // b c = k})
    (he : StrictMono fun c : C => ((e c : Fin (m + 1)) : ℕ))
    (hint : ∀ t : Fin n, (((φ t.succ).1 : C) : Fin (m + 1)).val ≤
      ((e (φ t.castSucc).1 : Fin (m + 1)) : ℕ))
    (hpos : (((φ 0).1 : C) : Fin (m + 1)).val < ((e (φ 0).1 : Fin (m + 1)) : ℕ)) :
    Irreducible ((squareOf (mulMat m (PowerSeries.mk fun i => hh (i : ℤ))) e).toSquareBlock
      b k).det := by
  rw [block_det_eq e b k (n + 1) φ.toEquiv]
  have hφ : ∀ i j : Fin (n + 1), i < j → (((φ i).1 : C) : Fin (m + 1)).val <
      (((φ j).1 : C) : Fin (m + 1)).val := fun i j hij => φ.strictMono hij
  refine irreducible_det_of_increasing (fun i => (((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ))
    (fun i => ((((φ i).1 : C) : Fin (m + 1)).val : ℤ)) ?_ ?_ ?_ ?_
  · intro i j hij
    have := he (show (φ i).1 < (φ j).1 from φ.strictMono hij)
    simp only [Nat.cast_lt]
    exact this
  · intro i j hij
    simp only [Nat.cast_lt]
    exact hφ i j hij
  · intro t
    simpa using hint t
  · simpa using hpos

/-- **`WeakFactor` of an order-paired selected square from its components.**  Each component is
either an isolated unit or a positive block enumerated increasingly with the connectivity
conditions of `block_irreducible`. -/
theorem weakFactor_of_components (e : C ≃ I) (b : C → ℕ)
    (he : StrictMono fun c : C => ((e c : Fin (m + 1)) : ℕ))
    (hcut : ∀ c c', b c < b c' → ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)))
    (hk : ∀ k ∈ Finset.univ.image b,
      (∃ c₀ : C, b c₀ = k ∧ (∀ c : C, b c = k → c = c₀) ∧
        ((e c₀ : Fin (m + 1)) : ℕ) = (c₀ : Fin (m + 1))) ∨
      (∃ (n : ℕ) (φ : Fin (n + 1) ≃o {c : C // b c = k}),
        (∀ t : Fin n, (((φ t.succ).1 : C) : Fin (m + 1)).val ≤
          ((e (φ t.castSucc).1 : Fin (m + 1)) : ℕ)) ∧
        (((φ 0).1 : C) : Fin (m + 1)).val < ((e (φ 0).1 : Fin (m + 1)) : ℕ))) :
    WeakFactor e := by
  refine weakFactor_of_blocks e b hcut fun k hk' => ?_
  rcases hk k hk' with ⟨c₀, hc₀, hone, hee⟩ | ⟨n, φ, hint, hpos⟩
  · exact Or.inr (block_det_unit e b k c₀ hc₀ hone hee)
  · exact Or.inl (block_irreducible e b k n φ he hint hpos)

end Block

end SkewRestorationClock.Ribbon
