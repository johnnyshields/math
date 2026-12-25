/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Gap
import SkewExistenceAyb.Forces.Lines
import SkewExistenceAyb.Boundary.LocalBlock

/-!
# The last column of a first item, and equal monics

On the window of a positive item the gap mask's inverse has last column `U_D / χ_D`.  So the entry
of row zero at the end of a first item is `1 / χ_D`, and two first items with the same entry there
have equal cell Schur functions.

* `item_column_self`, `item_column`: the column, on the item's own window and on a longer one.
* `items_coequal_of_entry`: equal entries give equal cell Schur functions.

This is the start of the equal-monic case of the first-border argument.  It does not separate two
different items with equal cell Schur functions, which needs the turned discrepancy of
`eq:opening`.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {A D : Diagram} {N a l n : ℕ}

/-- **The last column of an item** is its input over its monic. -/
theorem item_column_self (hA : IsConnectedSkew A) (I : ItemOf A a l D) (x : Fin (l + 1)) :
    (gapMask hA (s := a) (n := l) I.one_le I.cut_left I.cut_right).inverse x (Fin.last l)
      = uA I.connected x.val / chi I.connected := by
  set W := gapMask hA (s := a) (n := l) I.one_le I.cut_left I.cut_right with hW
  have hL := W.isPaddedInverse
  set χ := chi I.connected with hχ
  have χ0 : χ ≠ 0 := chi_ne_zero _
  have sp : span D = l := I.span_eq
  set v : Fin (l + 1) → HField := fun k => uA I.connected k.val / χ with hv
  have mX : ∀ k : Fin (l + 1), k ∈ W.P ↔ k.val ∈ boundaryX D := by
    intro k
    have kl : k.val ≤ l := Nat.lt_succ_iff.1 k.isLt
    rw [I.mem_boundaryX kl]
    change k ∈ univ.filter (fun k : Fin (l + 1) => a + k.val ∈ boundaryX A) ↔ _
    rw [mem_filter]
    exact and_iff_right (mem_univ _)
  have mY : ∀ k : Fin (l + 1), k ∈ W.S ↔ k.val ∈ boundaryY D := by
    intro k
    have kl : k.val ≤ l := Nat.lt_succ_iff.1 k.isLt
    rw [I.mem_boundaryY kl]
    change k ∈ univ.filter (fun k : Fin (l + 1) => a + k.val ∈ boundaryY A) ↔ _
    rw [mem_filter]
    exact and_iff_right (mem_univ _)
  have lastP : Fin.last l ∈ W.P := by
    rw [mX]
    obtain ⟨S⟩ := nonempty_seats I.connected
    exact S.mem_boundaryX.2 ⟨Fin.last S.rows, by rw [S.x_last, sp, Fin.val_last]⟩
  have heat : ∀ p : Fin (l + 1), (heatSquare l *ᵥ v) p = vA I.connected p.val / χ := by
    intro p
    have e : v = vec l (PowerSeries.C χ⁻¹ * uS I.connected) := by
      funext k
      change uA I.connected k.val / χ = coeff k.val (PowerSeries.C χ⁻¹ * uS I.connected)
      rw [PowerSeries.coeff_C_mul, uS, PowerSeries.coeff_mk, div_eq_inv_mul]
    rw [e, heatSquare_eq_toep, toep_mulVec_vec, vec, mul_left_comm, PowerSeries.coeff_C_mul,
      coeff_hS_mul_uS, div_eq_inv_mul]
  have zero : (fun k => W.inverse k (Fin.last l)) - v = 0 := by
    refine eq_zero_of_paddedInverse hL _ (fun k hk => ?_) (fun p hp => ?_)
    · have z : W.inverse k (Fin.last l) = 0 := by_contra fun c => hk (hL.support _ _ c).1
      have u0 : uA I.connected k.val = 0 :=
        (isInput_uA I.connected).support _ fun c => hk ((mY k).2 c)
      rw [Pi.sub_apply, z, hv]
      simp only [u0, zero_div, sub_zero]
    · have r : (heatSquare l *ᵥ fun k => W.inverse k (Fin.last l)) p
          = if p = Fin.last l then 1 else 0 := hL.right p hp _ lastP
      rw [mulVec_sub, Pi.sub_apply, r, heat]
      split_ifs with c
      · have top : vA I.connected l = χ := by
          have e := vA_span I.connected
          rwa [sp] at e
        rw [c, Fin.val_last, top, div_self χ0, sub_self]
      · have pl : p.val ≠ span D := by
          rw [sp]
          exact fun e => c (Fin.ext (by rw [Fin.val_last, e]))
        rw [vA_test I.connected ((mX p).1 hp) pl, zero_div, sub_zero]
  have := congrFun zero x
  rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
  exact this

/-- The same column in the inverse of a longer window which the item opens. -/
theorem item_column (hA : IsConnectedSkew A) (hN : span A = N) (I : ItemOf A a l D)
    (cut : IsCut A (a + n)) (h : a + n < N) (ln : l ≤ n) (x : Fin (l + 1)) :
    (gapMask hA (s := a) (n := n) I.one_le I.cut_left cut).inverse ⟨x.val, by omega⟩
        ⟨l, by omega⟩
      = uA I.connected x.val / chi I.connected := by
  have al : a + l < N := by
    have := I.lt_span
    omega
  rw [← item_column_self hA I x, gapMask_inverse hA hN I.one_le I.cut_left cut h,
    gapMask_inverse hA hN I.one_le I.cut_left I.cut_right al]
  rfl

/-- **Equal entries at the ends of two first items** give equal cell Schur functions. -/
theorem items_coequal_of_entry {B D' : Diagram} {b : ℕ} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (I : ItemOf A a l D) (J : ItemOf B b l D')
    (eq : (gapMask hA (s := a) (n := l) I.one_le I.cut_left I.cut_right).inverse 0 (Fin.last l)
      = (gapMask hB (s := b) (n := l) J.one_le J.cut_left J.cut_right).inverse 0 (Fin.last l)) :
    cellSchur D = cellSchur D' := by
  rw [item_column_self hA I 0, item_column_self hB J 0, Fin.val_zero, uA_zero, uA_zero,
    one_div, one_div, _root_.inv_inj] at eq
  exact cellSchur_eq_of_chi_eq I.connected J.connected (I.span_eq.trans J.span_eq.symm) eq

end SkewExistenceAyb.Forces
