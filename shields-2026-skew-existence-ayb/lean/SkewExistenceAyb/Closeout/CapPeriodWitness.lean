/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Prefix.FlatWitness
import SkewExistenceAyb.Caps.Heads
import SkewExistenceAyb.Clocks.StripRows
import SkewExistenceAyb.Grids.TrueStrip

/-!
# A nondegenerate instance of the data of `lem:cap-period`

The coequal pair `α ∘ (1,2)`, `α* ∘ (1,2)` of span `15`, `α` the ribbon with steps `1100`,
satisfies every hypothesis of `cap_period_strip` with `d = 3`, `e = 0`, `r₀ = 0` and `N = 16`,
except the induction hypothesis `FirstMarkBelow 16`.  The two words are not translates.
-/

namespace SkewExistenceAyb.Closeout

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Flat
  SkewExistenceAyb.ClosingColumn SkewExistenceAyb.Clocks SkewExistenceAyb.Clocks.StripRows
open PowerSeries (coeff)

/-- The repeated cycle: `0, 1, -1`. -/
noncomputable def capCycle3 (x : ZMod 3) : HField := if x = 1 then 1 else if x = 2 then -1 else 0

theorem capCycle3_data : CapCycle 3 0 0 capCycle3 where
  e_lt := by omega
  odd s := by
    have : ∀ s : ZMod 3, s = 0 ∨ s = 1 ∨ s = 2 := by decide
    have n1 : (0 : ZMod 3) - 1 = 2 := by decide
    have n2 : (0 : ZMod 3) - 2 = 1 := by decide
    have a : (2 : ZMod 3) ≠ 1 := by decide
    have b : (1 : ZMod 3) ≠ 2 := by decide
    have c : (0 : ZMod 3) ≠ 1 := by decide
    have d : (0 : ZMod 3) ≠ 2 := by decide
    rw [Int.cast_zero]
    rcases this s with rfl | rfl | rfl <;> simp [capCycle3, n1, n2, a, b, c, d]
  least l h := by
    have h0 := h 0
    rw [zero_add] at h0
    have : ∀ s : ZMod 3, s = 0 ∨ s = 1 ∨ s = 2 := by decide
    have a : (2 : ZMod 3) ≠ 1 := by decide
    have c : (0 : ZMod 3) ≠ 1 := by decide
    have d : (0 : ZMod 3) ≠ 2 := by decide
    rw [← ZMod.natCast_eq_zero_iff]
    rcases this (l : ZMod 3) with q | q | q
    · exact q
    · rw [q] at h0
      simp [capCycle3, c, d] at h0
    · rw [q] at h0
      simp [capCycle3, a, c, d] at h0
  blank i h1 h2 := by omega

/-- **The data of `lem:cap-period` on two different words**, `FirstMarkBelow 16` apart. -/
theorem cap_period_data_instance :
    ∃ (A B : Diagram) (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
      cellSchur A = cellSchur B ∧ ¬IsTranslate A B ∧ span A = 15 ∧ CapCycle 3 0 0 capCycle3 ∧
      (FirstMarkBelow 16 → CapData hA hB 16 3 0 0 capCycle3) := by
  have rotG := flatG.rot
  rw [show SG.image (15 - ·) = {2, 3, 5, 6, 8, 11, 14} by decide] at rotG
  obtain ⟨-, low, ne, -⟩ := first.lag
  have nt : ¬ IsTranslate F G := fun t => ne (by
    have := Grids.uA_of_isTranslate flatF.connected flatG.connected t
    exact (congrFun this 3).symm)
  refine ⟨F, G, flatF.connected, flatG.connected, coequal.schur, nt, flatF.span_eq,
    capCycle3_data, fun FM => ⟨FM, low, by rw [flatF.span_eq]; omega, fun h => ?_, by
      rw [flatF.span_eq]; norm_num, fun i i0 hi => ?_⟩⟩
  · have := congrFun h 1
    simp [capCycle3] at this
  rw [flatF.span_eq, add_zero] at hi
  have pn : ((i.toPNat' : ℕ+) : ℕ) = i := by rw [Nat.toPNat'_coe, ite_eq_left i0]
  have top : ∀ {T : Diagram} {R : Finset ℕ} (f : IsFlat T 15 R),
      coeff i (qS f.connected i.toPNat') = if i ∈ R then -1 else 0 := by
    intro T R f
    have l : ∀ j < i, dh i.toPNat' (uA f.connected j) = 0 := fun j hj => by
      rw [uA_eq f]
      exact dh_U _ j (by rw [pn]; exact hj)
    rw [Caps.coeff_qS_of_low f.connected l, uA_eq f]
    have := dh_U_top (S := R) i.toPNat'
    rwa [pn] at this
  rw [add_zero, dh_logRow _ _ _ i0]
  change coeff i (qS rotG.connected i.toPNat') - coeff i (qS flatF.connected i.toPNat') = _
  rw [top rotG, top flatF]
  have table : ∀ j < 15, 0 < j →
      ((if j ∈ ({2, 3, 5, 6, 8, 11, 14} : Finset ℕ) then (-1 : ℤ) else 0)
        - (if j ∈ SF then -1 else 0)) = (if j % 3 = 1 then 1 else if j % 3 = 2 then -1 else 0) := by
    decide
  have h := congrArg (fun z : ℤ => (z : HField)) (table i hi i0)
  simp only [Int.cast_sub, apply_ite (fun z : ℤ => (z : HField)), Int.cast_neg, Int.cast_one,
    Int.cast_zero] at h
  rw [h]
  have m1 : ((i : ZMod 3) = 1) ↔ i % 3 = 1 := by
    rw [← ZMod.natCast_mod, show (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) by simp]
    exact ⟨fun h => by
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this,
      fun h => by rw [h]⟩
  have m2 : ((i : ZMod 3) = 2) ↔ i % 3 = 2 := by
    rw [← ZMod.natCast_mod, show (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) by simp]
    exact ⟨fun h => by
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this,
      fun h => by rw [h]⟩
  simp only [capCycle3, m1, m2]

end SkewExistenceAyb.Closeout
