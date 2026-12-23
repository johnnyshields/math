/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ChildProjTurn.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.ChildProjWindow

/-!
# The turned component, and the three hypotheses of `interior_rows_of_inputs` from a local board

`compInv_antiT`: the proper inverse of the reflected component of the turned board is the turn of the
proper inverse of the component.  `child_facts`: if the projection of the local board
`Lb = blk (compInv L G Y') G G (S + 1)` has no later input on the positive rows of the heads `k' p`,
`k' ≤ k` (`hNLb`) and the rows of its head at `k p` are those of its head at `0` (`hYb`), then
`childProj L G Y'` has the three properties `hlow`, `hNL`, `hY` of `interior_rows_of_inputs`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Cell Matrix PowerSeries Finset

theorem blk_blk_sub {m a b w' S : ℕ} (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hb : b + w' ≤ S + 1) (ha : a + (S + 1) ≤ m + 1) :
    Operators.blk (Operators.blk X a a (S + 1)) b b w' = Operators.blk X (a + b) (a + b) w' := by
  ext i j
  have hi := i.2
  have hj := j.2
  show Operators.ext (Operators.blk X a a (S + 1)) (b + i) (b + j) =
    Operators.ext X (a + b + i) (a + b + j)
  rw [Operators.ext_fin (Operators.blk X a a (S + 1)) ⟨b + i, by omega⟩ ⟨b + j, by omega⟩]
  show Operators.ext X (a + (b + i)) (a + (b + j)) = _
  rw [show a + (b + (i : ℕ)) = a + b + i by ring, show a + (b + (j : ℕ)) = a + b + j by ring]

theorem compInv_antiT {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (g y : Fin (m + 1)) :
    compInv (antiT L) y.rev g.rev = antiT (compInv L g y) := by
  have hmem : ∀ c : Fin (m + 1), c ∈ Finset.Icc y.rev g.rev ↔ c.rev ∈ Finset.Icc g y := by
    intro c
    simp only [Finset.mem_Icc, Fin.le_def, Fin.val_rev]
    have := c.2; have := g.2; have := y.2
    omega
  ext c i
  simp only [compInv, Matrix.of_apply, antiT_apply, Fin.rev_rev]
  by_cases h1 : c ∈ Finset.Icc y.rev g.rev
  · by_cases h2 : i ∈ Finset.Icc y.rev g.rev
    · rw [if_pos ⟨h1, h2⟩, if_pos ⟨(hmem i).mp h2, (hmem c).mp h1⟩]
      ring
    · rw [if_neg (fun h => h2 h.2), if_neg (fun h => h2 ((hmem i).mpr h.1))]
  · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 ((hmem c).mpr h.2))]

section Facts

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {C I : Finset (Fin (m + 1))} {G Y' : Fin (m + 1)}

theorem ext_blk_win {S a b : ℕ} (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (g : ℕ) (hg : g + (S + 1) ≤ m + 1) (ha : a ≤ S) (hb : b ≤ S) :
    Operators.ext (Operators.blk X g g (S + 1)) a b = Operators.ext X (g + a) (g + b) := by
  rw [Operators.ext_fin (Operators.blk X g g (S + 1)) ⟨a, by omega⟩ ⟨b, by omega⟩]
  rfl

/-- **`hlow`, `hNL`, `hY` of `interior_rows_of_inputs` from the local board.** -/
theorem child_facts {S p w k : ℕ}
    (comp : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I G Y')
    (hyS : (Y' : ℕ) = G + S) (hkS : k * p + w ≤ S)
    (hNLb : ∀ k' ≤ k, ∀ i : ℕ, 1 ≤ i → i ≤ w → ∀ l : ℕ, k' * p + w + 1 ≤ l →
      Operators.ext (projOp S (Operators.blk (compInv L G Y') G G (S + 1)) jtSeries)
        (k' * p + i) l = 0)
    (hYb : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp S (Operators.blk (compInv L G Y') G G (S + 1)) jtSeries) (k * p) (k * p)
        (w + 1) i j =
      Operators.blk (projOp S (Operators.blk (compInv L G Y') G G (S + 1)) jtSeries) 0 0 (w + 1) i j) :
    (∀ a b : ℕ, a < G → (G : ℕ) ≤ b → Operators.ext (childProj L G Y') a b = 0) ∧
    (∀ k' ≤ k, ∀ i : ℕ, 1 ≤ i → i ≤ w → ∀ l : ℕ, (G : ℕ) + k' * p + w + 1 ≤ l →
      Operators.ext (childProj L G Y') ((G : ℕ) + k' * p + i) l = 0) ∧
    (∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (childProj L G Y') (G + k * p) (G + k * p) (w + 1) i j =
        Operators.blk (childProj L G Y') G G (w + 1) i j) := by
  have hym := Y'.2
  have hg : (G : ℕ) + (S + 1) ≤ m + 1 := by omega
  have hwin := blk_childProj_eq comp hyS
  refine ⟨fun a b ha _ => childProj_left_zero ha, ?_, ?_⟩
  · intro k' hk' i h1 h2 l hl
    by_cases hly : l ≤ (Y' : ℕ)
    · have e1 : (G : ℕ) + k' * p + i = G + (k' * p + i) := by ring
      have hk'p : k' * p ≤ k * p := Nat.mul_le_mul_right p hk'
      have e2 : l = G + (l - G) := by omega
      rw [e1, e2, ← ext_blk_win (childProj L G Y') (G : ℕ) hg (by omega) (by omega), hwin]
      exact hNLb k' hk' i h1 h2 (l - G) (by omega)
    · exact childProj_right_zero (by omega)
  · intro i hi j
    have hk1 : k * p + (w + 1) ≤ S + 1 := by omega
    have hk0 : 0 + (w + 1) ≤ S + 1 := by omega
    have a1 := blk_blk_sub (childProj L G Y') (a := G) (b := k * p) (w' := w + 1) (S := S) hk1 hg
    have a0 := blk_blk_sub (childProj L G Y') (a := G) (b := 0) (w' := w + 1) (S := S) hk0 hg
    have e0 : Operators.blk (childProj L G Y') G G (w + 1) =
        Operators.blk (Operators.blk (childProj L G Y') G G (S + 1)) 0 0 (w + 1) := a0.symm
    rw [← a1, e0, hwin]
    exact hYb i hi j

end Facts

end SkewRestorationClock.Grid
