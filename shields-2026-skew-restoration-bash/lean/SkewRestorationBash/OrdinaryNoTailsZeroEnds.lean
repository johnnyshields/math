/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsLiveRows
import SkewRestorationBash.OrdinaryNoTailsZeroFlag
import SkewRestorationBash.OrdinaryAsymmetricDriver

/-!
# Both physical extremes of a nonspanning mark

A single zero row follows after subtracting the known live row. Two zero
rows require the complete actual noncancellation argument. The last row
flag is removed only after the actual reflected top observation relates
that window to its complementary physical grid.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)

open scoped Classical in
/-- A full paired row, with the actual top multiplicities and already
returned live rows, fixes each actual first row including a double zero.
The latter case uses the original derivatives of both unchanged reads. -/
theorem ordinary_no_tail_actual_rows_from_live_subtraction {N a : ℕ}
    (D E : NoTailRead N) (hN : 1 < N + 1) (h : a + (w + 1) ≤ N + 1)
    (cD₀ : HasPhysicalSquareCutBefore D.diagram a)
    (cD₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (cE₀ : HasPhysicalSquareCutBefore E.diagram a)
    (cE₁ : HasPhysicalSquareCutBefore E.diagram (a + (w + 1)))
    (ρ : Seat → CohField) :
    let d (q : Seat) := D.Q (strideWindow h 0) (strideWindow h q)
    let e (q : Seat) := E.Q (strideWindow h 0) (strideWindow h q)
    let rd (q : Seat) := if d (Fin.last w) = 0 then 0 else ρ q
    let re (q : Seat) := if e (Fin.last w) = 0 then 0 else ρ q
    (d (Fin.last w) ≠ 0 → d = ρ) → (e (Fin.last w) ≠ 0 → e = ρ) →
      (∀ q, d q + e q = rd q + re q) → d = rd ∧ e = re := by
  classical
  intro d e rd re hd he hsum
  by_cases hzD : d (Fin.last w) = 0
  · by_cases hzE : e (Fin.last w) = 0
    · have hsum' (q : Seat) : d q + e q = 0 := by
        simpa only [rd, re, ite_eq_left hzD, ite_eq_left hzE, add_zero] using hsum q
      have hh := ordinary_no_tail_actual_first_rows_no_cancel D E hN h cD₀ cD₁ cE₀ cE₁ hsum'
      refine ⟨funext fun q => ?_, funext fun q => ?_⟩
      · simpa only [rd, ite_eq_left hzD] using (hh q).1
      · simpa only [re, ite_eq_left hzE] using (hh q).2
    · have hh := he hzE
      have hd' (q : Seat) : d q = 0 := by
        have hs := hsum q
        dsimp only [rd, re] at hs
        rw [ite_eq_left hzD, ite_eq_right hzE, zero_add, hh] at hs
        exact add_right_cancel (hs.trans (zero_add (ρ q)).symm)
      exact ⟨funext fun q => (hd' q).trans (ite_eq_left hzD).symm,
        funext fun q => (congrFun hh q).trans (ite_eq_right hzE).symm⟩
  · have hh := hd hzD
    refine ⟨funext fun q => (congrFun hh q).trans (ite_eq_right hzD).symm, ?_⟩
    by_cases hzE : e (Fin.last w) = 0
    · funext q
      have hs := hsum q
      dsimp only [rd, re] at hs
      rw [ite_eq_right hzD, ite_eq_left hzE, hh] at hs
      exact (add_left_cancel hs).trans (ite_eq_left hzE).symm
    · exact funext fun q => (congrFun (he hzE) q).trans (ite_eq_right hzE).symm

/-- The zeroth moving coefficient at a true marked driver is precisely the
corresponding first row entry of its original actual square window. -/
theorem ordinary_no_tail_connection_of_window_row {N a : ℕ} (D : NoTailRead N)
    (h : a + (w + 1) ≤ N + 1) (q : Seat) :
    noTailConnection D a q.val 0 = D.Q (strideWindow h 0) (strideWindow h q) := by
  let u := strideWindow h q
  have hu : a + q.val < N + 1 := u.isLt
  have ha : a < N + 1 := by omega
  change (if hh : a + q.val < N + 1 then
    columnCoefficients (D.Q *ᵥ Pi.single (⟨a + q.val, hh⟩ : Fin (N + 1)) 1) (a + 0)
    else 0) = _
  rw [dite_eq_left hu]
  change columnCoefficients (D.Q *ᵥ Pi.single u 1) a = _
  rw [ordinary_stride_driver_constant D.Q u ha]
  have he : strideWindow h (0 : Seat) = (⟨a, ha⟩ : Fin (N + 1)) := Fin.ext (Nat.add_zero a)
  rw [he]

/-- Opposite actual marked windows exchange their top corners under the
original full half-turn. In particular zero at the forward window forces
zero at the opposite reflected grid, without comparing cap gauges. -/
theorem ordinary_no_tail_marked_corner_turn {N a b : ℕ}
    (D E : NoTailRead N) (hD : IsConnectedSkew D.diagram) (hE : E.diagram = rotate D.diagram)
    (ha : a + (w + 1) ≤ N + 1) (hb : b + (w + 1) ≤ N + 1)
    (ha₀ : 0 < a) (hb₀ : 0 < b) (hSum : a + b + w = N + 1)
    (ca₀ : HasPhysicalSquareCutBefore D.diagram a)
    (ca₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (cb₀ : HasPhysicalSquareCutBefore E.diagram b)
    (cb₁ : HasPhysicalSquareCutBefore E.diagram (b + (w + 1))) :
    E.Q (strideWindow hb 0) (strideWindow hb (Fin.last w)) =
      D.Q (strideWindow ha 0) (strideWindow ha (Fin.last w)) := by
  rw [← ordinary_no_tail_connection_of_window_row E hb (Fin.last w),
    ← ordinary_no_tail_connection_of_window_row D ha (Fin.last w), Fin.val_last]
  let V : NoTailRead N := ⟨rotate D.diagram, hE ▸ E.top⟩
  have hV : E = V := by cases E; cases hE; rfl
  change noTailConnection E b w 0 = noTailConnection D a w 0
  rw [hV]
  exact ordinary_actual_driver_turn hD D.top V.top ha hb ha₀ hb₀ hSum ca₀ ca₁
    (hE ▸ cb₀) (hE ▸ cb₁)

/-- At complementary actual marked zero windows, first-column absence in
the forward read and in the reflected read removes both extremes from the
forward panel. The two supplied complete zero rows must already have been
obtained from live subtraction, not from an inferred zero head shape. -/
theorem ordinary_no_tail_zero_end_flags {N a b : ℕ} (D E : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (hE : E.diagram = rotate D.diagram)
    (hSpan : span D.diagram = N + 1) (ha₀ : 0 < a) (hb₀ : 0 < b)
    (ha : a + (w + 1) ≤ N + 1) (hb : b + (w + 1) ≤ N + 1)
    (hSum : a + b + w = N + 1)
    (ca₀ : HasPhysicalSquareCutBefore D.diagram a)
    (ca₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (cb₀ : HasPhysicalSquareCutBefore E.diagram b)
    (cb₁ : HasPhysicalSquareCutBefore E.diagram (b + (w + 1)))
    (hza : ∀ q : Seat, D.Q (strideWindow ha 0) (strideWindow ha q) = 0)
    (hzb : ∀ q : Seat, E.Q (strideWindow hb 0) (strideWindow hb q) = 0) :
    Yw D.diagram (a : ℤ) = 0 ∧ Xw D.diagram ((a + w : ℕ) : ℤ) = 0 := by
  have hEr : IsConnectedSkew E.diagram := hE.symm ▸ isConnectedSkew_rotate hD
  have hY := ordinary_no_tail_actual_first_column_absent D hD ha₀ (Nat.succ_pos w) ha ca₀ ca₁ hza
  have hX := ordinary_no_tail_actual_first_column_absent E hEr hb₀ (Nat.succ_pos w) hb cb₀ cb₁ hzb
  have hSpan' : span (rotate D.diagram) = N + 1 := span_rotate.trans hSpan
  have hbE : (b : ℤ) < span (rotate D.diagram) := by rw [hSpan']; exact_mod_cast (show b < N + 1 by omega)
  have hbr : (span D.diagram : ℤ) - (b : ℤ) = ((a + w : ℕ) : ℤ) := by
    rw [hSpan, Nat.cast_add, Nat.cast_add]
    have h := congrArg (fun n : ℕ => (n : ℤ)) hSum
    push_cast at h
    omega
  have hbZ : (1 : ℤ) ≤ b := by exact_mod_cast hb₀
  rw [hE, Yw_of_mem hbZ hbE, wordA_rotate hD, hbr] at hX
  have haD : ((a + w : ℕ) : ℤ) < span D.diagram := by
    rw [hSpan]
    exact_mod_cast (show a + w < N + 1 by omega)
  have haZ : (1 : ℤ) ≤ ((a + w : ℕ) : ℤ) := by exact_mod_cast (show 1 ≤ a + w by omega)
  rw [← Xw_of_mem haZ haD] at hX
  exact ⟨hY, hX⟩

end SkewRestorationBash
