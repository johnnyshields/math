/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SmallRes.MixedInsertionTest

/-!
# The hypotheses of `eq:mixed-insertion` are satisfiable

On the coequal pair of ribbons of span `9`: `X = e₃ - e₆` is odd and nonzero, and both motions
exist.
-/

namespace SkewExistenceAyb.SmallRes

open Finset SkewGluing
open PowerSeries (coeff)

/-- The motion of an odd signed list on a symmetric pure word. -/
theorem SymmetricErasure.exists_motion {E : Diagram} {N : ℕ} {S : Finset (Fin (N + 1))}
    (h : SymmetricErasure E N S) (Z : Fin (N + 1) → ℤ) (odd : ∀ k, Z k.rev = -Z k)
    (signed : ∀ k ∈ S, Z k = 0 ∨ Z k = 1 ∨ Z k = -1) :
    ∃ x, IsMotion h.conn N (signAt S Z) x := by
  have hI := firstInsertion_of_odd h.conn h.span_eq h.symm h.neutral Z odd
  obtain ⟨-, -, x, hx, -⟩ := sign_direct_installed h.conn h.span_eq h.pos h.pure h.neutral Z
    signed hI
  exact ⟨x, hx⟩

open CoequalInstance in
/-- `mixed_insertion` on the instance, with a nonzero `X`. -/
example : ∃ (E : Diagram) (N : ℕ) (S : Finset (Fin (N + 1))) (h : SymmetricErasure E N S)
    (X Y : Fin (N + 1) → ℤ) (x y : PowerSeries HField), X ≠ 0 ∧
      IsMotion h.conn N (signAt S X) x ∧ IsMotion h.conn N (signAt S Y) y ∧
      coeff N (uS h.conn * signal h.conn N * x * y) = 0 := by
  have hs : SymmetricErasure CoequalInstance.E 9 CoequalInstance.S :=
    ⟨setting.conn, setting.span_eq, setting.pos, setting.pure, setting.symm, setting.neutral⟩
  set Cf : Finset ℕ := insert (3 : Fin 10).val (level CoequalInstance.S
    CoequalInstance.Y 1) with hCf
  set Cg : Finset ℕ := insert (3 : Fin 10).rev.val (level CoequalInstance.S
    CoequalInstance.Y 1) with hCg
  have l1 : Cf = {1, 3, 4, 7} := by rw [hCf]; decide
  have l2 : Cg = {1, 4, 6, 7} := by rw [hCg]; decide
  have neut : ∀ C : Finset ℕ, C ⊆ {1, 2, 3, 4, 5, 6, 7, 8} → Neutral CoequalInstance.E C := by
    intro C hC k hk
    have := hC hk
    rw [spanE, XE, YE]
    simp only [mem_insert, mem_singleton] at this ⊢
    omega
  have nf : Neutral CoequalInstance.E Cf := neut _ (by rw [l1]; decide)
  have ng : Neutral CoequalInstance.E Cg := neut _ (by rw [l2]; decide)
  set X : Fin 10 → ℤ := fun k => (if k.val ∈ Cf then 1 else 0) - (if k.val ∈ Cg then 1 else 0)
    with hX
  set Y : Fin 10 → ℤ := fun k => (if k.val ∈ Cf then 1 else 0) - (if 9 - k.val ∈ Cg then 1 else 0)
    with hY
  have rv : ∀ k : Fin 10, k.rev.val = 9 - k.val := fun k => by rw [Fin.val_rev]; omega
  have Xodd : ∀ k, X k.rev = -X k := by
    intro k
    simp only [hX, rv, l1, l2]
    revert k
    decide
  have Yodd : ∀ k, Y k.rev = -Y k := by
    intro k
    simp only [hY, rv, l1, l2]
    revert k
    decide
  have Xs : ∀ k : Fin 10, X k = 0 ∨ X k = 1 ∨ X k = -1 := by
    intro k
    simp only [hX, l1, l2]
    revert k
    decide
  have Ys : ∀ k : Fin 10, Y k = 0 ∨ Y k = 1 ∨ Y k = -1 := by
    intro k
    simp only [hY, l1, l2]
    revert k
    decide
  obtain ⟨x, hx⟩ := hs.exists_motion X Xodd fun k _ => Xs k
  obtain ⟨y, hy⟩ := hs.exists_motion Y Yodd fun k _ => Ys k
  refine ⟨_, _, _, hs, X, Y, x, y, fun c => ?_, hx, hy,
    mixed_insertion hs nf ng coequal X Y (fun _ => rfl) (fun _ => rfl) (fun k _ => ?_) x y hx hy⟩
  · have := congrFun c 3
    simp only [hX, l1, l2, Pi.zero_apply] at this
    exact absurd this (by decide)
  · have := Xodd k
    simpa only [hX, rv] using this

end SkewExistenceAyb.SmallRes
