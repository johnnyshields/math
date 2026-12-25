/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowJointCharges

/-!
# `eq:short-older`: the terminal equation with the earlier direct incidences

On a short split `n + v = R s + τ + σ` and the starts `R - y < i < R`, every table entry is read at
its true position: `V_j(i) = table Y n v s τ j i`.  The grid argument `y s` may meet direct scores
`l < R`.  The simultaneous list enters only through the private legs, as the separate term
`J_y ΔW`; it is not removed here.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewExistenceAyb.Induction SkewExistenceAyb.Boxes

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N} {X Y : ℕ → ℕ → HField}

/-- `Z_y(i)`: the contribution of the earlier direct scores, on the true table entries. -/
noncomputable def olderTerm (X Y : ℕ → ℕ → HField) (n v s τ a R y i : ℕ) : HField :=
  ∑ l ∈ Ico a R, (if y < l then X (y * s) ((l - y) * s) *
    (table Y n v s τ (R - l) i - table Y n v s τ (R - l) ((i : ℤ) + y - l)) else 0)

/-- **`eq:short-older` with the genuine list**, before the private charges are paid. -/
theorem short_older_joint (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ e v y τ σ i : ℕ} [NeZero s] (γs : γ < s) (am : a * s = m)
    (aR : a ≤ R) (yR : y < R) (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s) (split : n + v = R * s + τ + σ)
    (start : R - y + 1 ≤ i) (finish : i ≤ R - 1)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f) :
    let b := i * s + τ
    let c := (R + (R - y) - i) * s + σ
    olderTerm X Y n v s τ a R y i
      + X (y * s) ((R - y) * s)
        * (table Y n v s τ 0 i - table Y n v s τ 0 ((i : ℤ) + y - R))
      + jointTerm X Y n R s γ v y b
      + (cycleCharge (postCoeff X R s) f γ v (y * s) (τ : ZMod s)
        + cycleCharge (postCoeff X R s) f γ v b (c : ZMod s)
        + cycleCharge (postCoeff X R s) f γ v c ((y * s : ℕ) : ZMod s)) = 0 := by
  intro b c
  have s0 : 0 < s := by omega
  obtain ⟨total, bn, cn, pb, pc, _, _, res⟩ :=
    grid_short_physical_triple (γ := γ) τ0 τs σ0 σs split yR.le start finish
  have bN : b ≤ N := NR ▸ bn
  have cN : c ≤ N := NR ▸ cn
  have yN : y * s ≤ N := by
    have := Nat.mul_le_mul_right s yR.le
    omega
  have row := grid_terminal_score_row H (a := a) s0 γs am total grid pb pc yN bN cN
  have bcast : (b : ℤ) = (i : ℤ) * s + τ := by simp [b]
  have here : ∀ l, cycleY Y n (v + (R - l) * s) b = table Y n v s τ (R - l) i := fun l => by
    rw [bcast]
    exact grid_table_read Y n v s τ (R - l) i
  have shifted : ∀ l, y ≤ l →
      cycleY Y n (v + (R - l) * s) ((b : ℤ) - ((l - y) * s : ℕ))
        = table Y n v s τ (R - l) ((i : ℤ) + y - l) := fun l yl => by
    rw [bcast]
    exact grid_table_shift_read Y n v s τ R l y yl i
  have eq : ∑ l ∈ Icc a R, (if y < l then X (y * s) ((l - y) * s) *
        (cycleY Y n (v + (R - l) * s) ((b : ℤ) - ((l - y) * s : ℕ)) -
          cycleY Y n (v + (R - l) * s) b) else 0)
      = -(olderTerm X Y n v s τ a R y i + X (y * s) ((R - y) * s)
        * (table Y n v s τ 0 i - table Y n v s τ 0 ((i : ℤ) + y - R))) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top aR, ite_eq_left yR, shifted R yR.le, here,
      Nat.sub_self, neg_add]
    congr 1
    · unfold olderTerm
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun l _ => ?_
      split_ifs with yl
      · rw [shifted l yl.le, here]
        ring
      · rw [neg_zero]
    · ring
  have grid_leg := charge_eq_cycleCharge_regular (X := X) (I := y * s) (x := b) (c := c) NR nN total pb pc
    yN bN cN f read
  have privates := private_legs_joint H yR.le NR nN total pb pc yN bN cN f read zero
  rw [res] at grid_leg
  rw [eq, grid_leg] at row
  linear_combination -row - privates

/-- **`eq:short-older`**: the private charges are paid and the joint term is absent on this split. -/
theorem short_older (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ e v y τ σ i : ℕ} [NeZero s] (γs : γ < s) (am : a * s = m)
    (aR : a ≤ R) (yR : y < R) (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s) (split : n + v = R * s + τ + σ)
    (start : R - y + 1 ≤ i) (finish : i ≤ R - 1)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f)
    (quiet : jointTerm X Y n R s γ v y ((i * s + τ : ℕ) : ℤ) = 0)
    (private_paid : ∀ I, ¬s ∣ I → I ≤ N → ∀ r, cycleCharge (postCoeff X R s) f γ v I r = 0) :
    olderTerm X Y n v s τ a R y i
      + X (y * s) ((R - y) * s)
        * (table Y n v s τ 0 i - table Y n v s τ 0 ((i : ℤ) + y - R))
      + cycleCharge (postCoeff X R s) f γ v (y * s) (τ : ZMod s) = 0 := by
  have row := short_older_joint H γs am aR yR NR nN τ0 τs σ0 σs split start finish grid f read zero
  dsimp only at row
  obtain ⟨_, bn, cn, pb, pc, _⟩ :=
    grid_short_physical_triple (γ := γ) τ0 τs σ0 σs split yR.le start finish
  rw [quiet, private_paid _ pb (NR ▸ bn), private_paid _ pc (NR ▸ cn)] at row
  simpa only [add_zero] using row

end SkewExistenceAyb.History
