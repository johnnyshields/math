/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SquareExp.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.ExpPositivity

/-!
# Squares of the Toeplitz matrix of `exp`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "All feasible sorted minors are nonzero there."

`expEntry i c = 1/(i - c)!` for `c ≤ i` and `0` otherwise: the entry `(i, c)` of the Toeplitz matrix
of `exp`.  For index sets `I`, `C` of size `m` with `c_a ≤ i_a` for the sorted enumerations
(`nthElem`), the square `det [expEntry i_u c_v]` is a Jacobi--Trudi determinant of the shapes
`betaDiagram C L` and `betaDiagram I L` (`det_expEntry_eq_jt`) and is positive
(`det_expEntry_pos`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Shields Finset

/-- The Toeplitz entry of `exp`. -/
noncomputable def expEntry (i c : ℕ) : ℝ := if c ≤ i then ((Nat.factorial (i - c) : ℕ) : ℝ)⁻¹ else 0

theorem expEntry_eq_jtCoeff (i c : ℕ) :
    expEntry i c = jtCoeff (fun k => ((k.factorial : ℕ) : ℝ)⁻¹) i c := rfl

/-- The square of the Toeplitz matrix of `exp` is a Jacobi--Trudi determinant. -/
theorem det_expEntry_eq_jt (I C : Finset ℕ) (hcard : I.card = C.card) {L : ℕ}
    (hI : ∀ x ∈ I, x ≤ L) (hC : ∀ x ∈ C, x ≤ L) :
    (Matrix.of fun u v : Fin I.card => expEntry (nthElem I u) (nthElem C v)).det =
      jacobiTrudiDet (fun k => ((k.factorial : ℕ) : ℝ)⁻¹) (betaDiagram C L) (betaDiagram I L)
        I.card := by
  unfold jacobiTrudiDet
  rw [← Matrix.det_transpose]
  congr 1
  ext u v
  have hu : (u : ℕ) < C.card := hcard ▸ u.2
  have hv : (v : ℕ) < I.card := v.2
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [rowLen_betaDiagram hu, rowLen_betaDiagram hv, expEntry_eq_jtCoeff]
  have h1 : nthElem C u ≤ L := hC _ (nthElem_mem hu)
  have h2 : nthElem I v ≤ L := hI _ (nthElem_mem hv)
  unfold jtCoeff
  by_cases h : nthElem C u ≤ nthElem I v
  · have hp : L + (v : ℕ) + 1 - nthElem I v + (u : ℕ) ≤
        L + (u : ℕ) + 1 - nthElem C u + (v : ℕ) := by omega
    have e : L + (u : ℕ) + 1 - nthElem C u + (v : ℕ) -
        (L + (v : ℕ) + 1 - nthElem I v + (u : ℕ)) = nthElem I v - nthElem C u := by omega
    rw [if_pos h, if_pos hp]
    show _ = ((Nat.factorial (L + (u : ℕ) + 1 - nthElem C u + (v : ℕ) -
        (L + (v : ℕ) + 1 - nthElem I v + (u : ℕ))) : ℕ) : ℝ)⁻¹
    rw [e]
  · rw [if_neg h]
    have hn : ¬ (L + (v : ℕ) + 1 - nthElem I v + (u : ℕ) ≤
        L + (u : ℕ) + 1 - nthElem C u + (v : ℕ)) := by omega
    rw [if_neg hn]

/-- **The sorted squares of the Toeplitz matrix of `exp` are positive.** -/
theorem det_expEntry_pos (I C : Finset ℕ) (hcard : I.card = C.card)
    (hle : ∀ a, a < C.card → nthElem C a ≤ nthElem I a) :
    0 < (Matrix.of fun u v : Fin I.card => expEntry (nthElem I u) (nthElem C v)).det := by
  set L := (I ∪ C).sup id with hL
  have hI : ∀ x ∈ I, x ≤ L := fun x hx => le_sup (f := id) (mem_union_left _ hx)
  have hC : ∀ x ∈ C, x ≤ L := fun x hx => le_sup (f := id) (mem_union_right _ hx)
  rw [det_expEntry_eq_jt I C hcard hI hC]
  refine jtDet_exp_pos _ _ ?_ _ fun i hi => rowLen_betaDiagram_of_card_le (by omega)
  intro c hc
  obtain ⟨a, j⟩ := c
  have hc' : (a, j) ∈ betaDiagram I L := hc
  rw [YoungDiagram.mem_iff_lt_rowLen] at hc' ⊢
  by_cases ha : a < I.card
  · rw [rowLen_betaDiagram ha] at hc'
    rw [rowLen_betaDiagram (by omega)]
    have := hle a (by omega)
    omega
  · rw [rowLen_betaDiagram_of_card_le (by omega)] at hc'
    omega

end SkewRestorationClock.Domino
