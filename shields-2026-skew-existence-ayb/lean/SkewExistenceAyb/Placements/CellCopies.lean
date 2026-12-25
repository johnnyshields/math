/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Wide.Short

/-!
# The copies of the end cells at any displacement

`subsec:reverse-masks`: the reference cell of the delayed row and the copy of the last cell.

**Differs from the paper's route**: the end cells are copied by the repetition of the word near
both ends, not by the agreements of the end caps.  The reference is the cell at the first site,
so that both compared cells are interior.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal SkewGluing
  SkewRestorationClock SkewRestorationClock.Words

variable {N g H q M L₀ L₁ : ℕ} {F B : Diagram} {h : Coequal F B N}
  {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0}

/-- **Every change of a cell is a change of an interior cell**: some cell `m₀` with
`0 < m₀ ≤ M - 2` has the square of the initial cell, and every cell other than the initial one
has the square of an interior cell. -/
theorem cells_interior (S : AtStable g H q M h hr) (R : Repeats F N q g L₀)
    (R' : Repeats (rotate F) N q g L₁) :
    ∃ m₀ : Fin M, 0 < m₀.val ∧ m₀.val + 2 ≤ M ∧
      (∀ r j, 0 < r → r < g → 0 < j → j < g → cellDiff g h m₀ r j = 0) ∧
      ∀ k : Fin M, 0 < k.val → ∃ k' : Fin M, 0 < k'.val ∧ k'.val + 2 ≤ M ∧
        ∀ r j, 0 < r → r < g → 0 < j → j < g → cellDiff g h k r j = cellDiff g h k' r j := by
  have g2 := S.two
  have g0 : 0 < g := by omega
  obtain ⟨gq, room⟩ := S.bounds
  obtain ⟨j, hj⟩ := S.dvd
  have q0 := S.site.pos
  have qj : j * g = q := by rw [hj, Nat.mul_comm]
  have j1 : 0 < j := Nat.pos_of_ne_zero fun c => by
    rw [c, Nat.mul_zero] at hj
    omega
  have jM : j + 1 < M := by
    refine Nat.lt_of_mul_lt_mul_right (a := g) ?_
    rw [← S.span, Nat.add_mul, Nat.one_mul]
    omega
  have M0 : 0 < M := by omega
  have zero : ∀ r s, 0 < r → r < g → 0 < s → s < g →
      cellDiff g h (⟨j, by omega⟩ : Fin M) r s = 0 := by
    intro r s r0 rg s0 sg
    rw [cellDiff_eq _ _ _ M0, sub_eq_zero]
    refine cellDiff_eq_zero_of_labels S (by omega) M0 (fun a a0 ag => ?_) r s r0 rg s0 sg
    rw [Nat.zero_mul, Nat.zero_add]
    change wordX F (j * g + a) = _ ∧ wordY F (j * g + a) = _
    rw [qj]
    exact R.words a (by omega) (lt_of_lt_of_le ag R.le)
  refine ⟨⟨j, by omega⟩, j1, by change j + 2 ≤ M; omega, zero, fun k k0 => ?_⟩
  by_cases kM : k.val + 2 ≤ M
  · exact ⟨k, k0, kM, fun _ _ _ _ _ _ => rfl⟩
  have klast : k.val = M - 1 := by
    have := k.isLt
    omega
  obtain ⟨-, k₂, -, -, k2, -, last⟩ := Wide.end_labels_of_repeats h.left h.span_left g0 S.span
    q0 S.dvd room R R'
  have copy : ∀ r s, 0 < r → r < g → 0 < s → s < g →
      cellDiff g h k r s = cellDiff g h (⟨k₂, by omega⟩ : Fin M) r s := by
    intro r s r0 rg s0 sg
    rw [cellDiff_eq _ _ _ M0, cellDiff_eq _ _ _ M0, klast,
      cellDiff_eq_zero_of_labels S (by omega) (by omega) last r s r0 rg s0 sg]
  by_cases k20 : 0 < k₂
  · exact ⟨⟨k₂, by omega⟩, k20, k2, copy⟩
  refine ⟨⟨j, by omega⟩, j1, by change j + 2 ≤ M; omega, fun r s r0 rg s0 sg => ?_⟩
  have z : k₂ = 0 := by omega
  rw [copy r s r0 rg s0 sg, zero r s r0 rg s0 sg, cellDiff_eq _ _ _ M0]
  simp only [z, sub_self]

end SkewExistenceAyb.Placements
