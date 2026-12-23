/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Minor/Target.lean (hop-history model for the chronological departure colors)
import Mathlib
import SkewParityWord.Compound
import SkewParityWord.Compound.Slot
import SkewParityWord.Minor

/-!
# The target coordinate of a shear product

Formalizes `shields-2026-skew-parity-word.tex`, «Equality of the word counts and the
determinant» (`sec:equivalence`), the evaluation `eq:minor` of the coordinate `[B] g v_G`:
for a slot matrix `g` commuting with multiplication by `z`, the compound matrix entry
`cmp g B G` is the minor of the columns `z^j (u, v)`, `(u, v) = g (0, 1)`, at the rows `B`.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

/-- The target `B` of a flag pair as a state. -/
def FlagPair.stT (F : FlagPair N r) : St N :=
  ⟨F.target, mem_states.2 ⟨F.target_subset, F.card_target⟩⟩

/-- The entry of the first column of a slot matrix at slot `s` (zero outside the frame). -/
def col0 {R : Type*} [CommRing R] (g : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) (s : ℕ) : R :=
  if h : s < nSlots N then g ⟨s, h⟩ ⟨0, by simp only [nSlots]; omega⟩ else 0

theorem sortedSel_groundSt (i : Fin (N + 1)) : (sortedSel (groundSt N) i : ℕ) = 2 * i := by
  have hmono : StrictMono (fun i : Fin (N + 1) ↦ 2 * (i : ℕ)) := fun a b h ↦ by
    change 2 * (a : ℕ) < 2 * (b : ℕ)
    have := Fin.lt_def.1 h
    omega
  have hmem : ∀ i : Fin (N + 1), 2 * (i : ℕ) ∈ (groundSt N).1 := fun i ↦ by
    simp only [groundSt, ground, Finset.mem_image, Finset.mem_range]
    exact ⟨i, i.isLt, rfl⟩
  exact (congrFun (Finset.orderEmbOfFin_unique (groundSt N).card hmem hmono) i).symm

theorem sortedSel_stT (F : FlagPair N r) (a : Fin (N + 1)) :
    (sortedSel F.stT a : ℕ) = F.b a := rfl

/-- `eq:minor` for a slot matrix commuting with `z`: the target coordinate of `g v_G` is
`ε(B) u(0)^{N+1} det (K_{x-y})`, with `(u, v)` the first column of `g` and `u * K = v`. -/
theorem eq_minor_cmp {R : Type*} [CommRing R] (F : FlagPair N r)
    (g : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) (hg : g * slotZ N R = slotZ N R * g)
    (K : ℕ → R)
    (hK : ∀ d ≤ N, ∑ i ∈ range (d + 1), col0 g (2 * i + 1) * K (d - i) = col0 g (2 * d)) :
    cmp g F.stT (groundSt N) =
      (F.eps : R) * col0 g 1 ^ (N + 1) *
        (Matrix.of fun i j : Fin r ↦ kz K ((F.x i : ℤ) - F.y j)).det := by
  have hent : ∀ (s : Fin (nSlots N)) (i : Fin (N + 1)),
      g s ⟨2 * i, by have := i.isLt; simp only [nSlots]; omega⟩ =
        toeplitzEntry (fun m ↦ col0 g (2 * m + 1)) (fun m ↦ col0 g (2 * m)) s.1 i := by
    intro s i
    rw [entry_even_col_of_commute g hg]
    unfold toeplitzEntry
    have hs := s.isLt
    by_cases h : 2 * (i : ℕ) ≤ s.1
    · rw [dite_eq_left h, ite_eq_left h]
      have hlt : s.1 - 2 * (i : ℕ) < nSlots N := by simp only [nSlots] at hs ⊢; omega
      by_cases he : s.1 % 2 = 0
      · rw [ite_eq_left he]
        have : 2 * ((s.1 - 2 * (i : ℕ)) / 2) = s.1 - 2 * (i : ℕ) := by omega
        simp only [this]
        unfold col0
        rw [dite_eq_left hlt]
      · rw [ite_eq_right he]
        have : 2 * ((s.1 - 2 * (i : ℕ)) / 2) + 1 = s.1 - 2 * (i : ℕ) := by omega
        simp only [this]
        unfold col0
        rw [dite_eq_left hlt]
    · rw [dite_eq_right h, ite_eq_right h]
  have hmat : g.submatrix (sortedSel F.stT) (sortedSel (groundSt N)) =
      Matrix.of fun (a i : Fin (N + 1)) ↦
        toeplitzEntry (fun m ↦ col0 g (2 * m + 1)) (fun m ↦ col0 g (2 * m)) (F.b a) i := by
    ext a i
    have hi : sortedSel (groundSt N) i = ⟨2 * i, by have := i.isLt; simp only [nSlots]; omega⟩ :=
      Fin.ext (sortedSel_groundSt i)
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    rw [hi, hent, sortedSel_stT F a]
  have := eq_minor F (fun m ↦ col0 g (2 * m + 1)) (fun m ↦ col0 g (2 * m)) K hK
  rw [cmp_apply, hmat, this]

end SkewParityWord
