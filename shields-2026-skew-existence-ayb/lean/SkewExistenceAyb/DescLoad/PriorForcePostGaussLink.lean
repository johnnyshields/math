/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForcePostPrimitive

/-! # Linking the one-increase measurements to real caps

The `Ending` below belongs to the very same turned column as the averaged sum.
Its input column is the first reached post, not a separately chosen column.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.ClosingColumn SkewExistenceAyb.ClosingInternal
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Slab SkewExistenceAyb.LastCol

variable {X : Diagram} {N : ℕ} {hX : IsConnectedSkew X} {hN : span X = N}

/-- A fitted nonzero list increment is primitive if it is actually read as the
first input difference of two same-span connected caps with common earlier inputs. -/
theorem primitive_of_actual_cap_read {P Q : Diagram} {H r : ℕ}
    (hP : IsConnectedSkew P) (hQ : IsConnectedSkew Q)
    (spanP : span P = H) (spanQ : span Q = H)
    (earlier : ∀ t < r, uA hP t = uA hQ t)
    (value : HField) (read : value = uA hQ r - uA hP r) (nonzero : value ≠ 0) :
    GaussUnit value := by
  have unequal : uA hP r ≠ uA hQ r := by
    intro eq
    apply nonzero
    rw [read, eq, sub_self]
  rw [read]
  exact gaussUnit_first_difference hP hQ (spanP.trans spanQ.symm) earlier unequal

/-- The first-post column itself has exactly the two cap rows: the original
lead and the selected first post. Its real capped ending is constructed from
those rows, not imported from a differently indexed column. -/
theorem one_increase_same_column_ending {G C B d c e v : ℕ} [NeZero B]
    (col : Fin (C + 1)) (Q : ℕ → ZMod B → HField)
    (step : OneIncrease B d c e v Q
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col))
    (lead : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d) ≠ 0)
    (low : ∀ y, 0 < y → y < c - c % d →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y = 0)
    (zeroAt0 : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col 0 = 0)
    (colDate : col.val = c - c % d + v)
    (room : v < c - c % d)
    (headCap : CutGap (rotate X) G col.val) (initialCap : IsCut (rotate X) col.val)
    (visible : ∀ i j : Fin (col.val + 1), i ≤ j → i ≠ 0 → j ≠ Fin.last col.val →
      kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (G + i.val) (G + j.val) =
        kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) i.val j.val) :
    Nonempty (Ending (uS (isConnectedSkew_rotate hX))
      (fun i => columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
        (col.val - (if i = 0 then 0 else v)))
      (fun i => if i = 0 then 0 else v) 0 1) := by
  have v0 : 0 < v := by have := step.far; omega
  have colA : c - c % d < col.val := by omega
  have E := two_level_ending_of_selected_rows (isConnectedSkew_rotate hX) (span_turn hN)
    col colA (by omega) headCap initialCap visible lead
    (fun y hy => by
      by_cases y0 : y = 0
      · simpa [y0] using zeroAt0
      · exact low y (by omega) hy)
    (fun y ya yc neA neC => by
      have diff : 0 < y - (c - c % d) := by omega
      have upper : y - (c - c % d) < v := by omega
      have z := step.gap (y - (c - c % d)) diff upper
      simpa only [Nat.add_sub_of_le (by omega : c - c % d ≤ y)] using z)
  have diff : col.val - (c - c % d) = v := by omega
  simpa only [diff] using E

/-- At the same measured column and the same selected first post, the two-row
ending's cap ratio is exactly the `eta` in the one-increase cycle equation. The
two fitted list reads are actual first cap coefficients, not generic field units. -/
theorem same_column_ending_cycle_forces_index_two {G C B d c e v l : ℕ} [NeZero B]
    (col : Fin (C + 1)) (Q : ℕ → ZMod B → HField)
    (step : OneIncrease B d c e v Q
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col))
    (lead : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d) ≠ 0)
    (colDate : col.val = c - c % d + v) (vN : v < N)
    (E : Ending (uS (isConnectedSkew_rotate hX))
      (fun i => columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
        (col.val - (if i = 0 then 0 else v)))
      (fun i => if i = 0 then 0 else v) 0 1)
    (lostE : e < l) (lostFit : l + c % d < v)
    {P₀ P₁ U₀ U₁ : Diagram}
    (hP₀ : IsConnectedSkew P₀) (hP₁ : IsConnectedSkew P₁)
    (hU₀ : IsConnectedSkew U₀) (hU₁ : IsConnectedSkew U₁)
    (spanP : span P₀ = span P₁) (spanU : span U₀ = span U₁)
    {r r' : ℕ}
    (priorP : ∀ t < r, uA hP₀ t = uA hP₁ t)
    (priorU : ∀ t < r', uA hU₀ t = uA hU₁ t)
    (crossRead : Q v (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) - Q v (-(l : ZMod B)) =
      uA hP₁ r - uA hP₀ r)
    (postRead : Q 0 (-(l : ZMod B) + v) - Q 0 (-(l : ZMod B)) =
      uA hU₁ r' - uA hU₀ r')
    (move : Q v (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) - Q v (-(l : ZMod B)) ≠ 0)
    (two : 2 ≤ B / d) :
    B / d = 2 ∧
      Q v (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) - Q v (-(l : ZMod B)) =
        (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d + v) /
          columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d)) *
        (Q 0 (-(l : ZMod B) + v) - Q 0 (-(l : ZMod B))) := by
  have post : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d + v) ≠ 0 := step.top
  have leading : Q 0 (-(l : ZMod B) + v) - Q 0 (-(l : ZMod B)) ≠ 0 := by
    intro zero
    have inc := step.increment l lostE lostFit
    rw [zero, mul_zero] at inc
    exact move inc
  have lead₀ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col col.val ≠ 0 := by
    rw [colDate]; exact post
  have lead₁ : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (col.val - v) ≠ 0 := by
    rw [colDate, Nat.add_sub_cancel_right]
    exact lead
  have eta : GaussUnit (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
      (c - c % d + v) / columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col
      (c - c % d)) := by
    have r := measured_ratio_is_primitive_from_turned_cap (hX := hX) (hN := hN) col vN lead₀ lead₁ E
    simpa only [colDate, Nat.add_sub_cancel_right] using r
  have pUnit := primitive_of_actual_cap_read hP₀ hP₁ spanP rfl priorP _ crossRead move
  have uUnit := primitive_of_actual_cap_read hU₀ hU₁ spanU rfl priorU _ postRead leading
  have equation := step.increment l lostE lostFit
  have eq' : Q v (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) - Q v (-(l : ZMod B)) =
      ((B / d - 1 : ℕ) : HField) *
        (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d + v) /
          columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d)) *
        (Q 0 (-(l : ZMod B) + v) - Q 0 (-(l : ZMod B))) := by
    rw [Nat.cast_sub (by omega : 1 ≤ B / d), Nat.cast_one]
    exact equation
  have factor := primitive_cycle_factor_forces_same_weight (B / d - 1) _ _ _ eta pUnit uUnit eq'
  have index : B / d = 2 := by omega
  refine ⟨index, ?_⟩
  rw [index] at equation
  norm_num at equation
  exact equation

/-- In the actual one-increase column, the selected first post constructs its own
ending cap and the two real first-cap reads then leave only the index-two case. -/
theorem one_increase_physical_caps_index_two {G C B d c e v l : ℕ} [NeZero B]
    (col : Fin (C + 1)) (Q : ℕ → ZMod B → HField)
    (lists : SlabLists B d c e Q) (dB : d < B)
    (step : OneIncrease B d c e v Q
      (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col))
    (lead : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d) ≠ 0)
    (low : ∀ y, 0 < y → y < c - c % d →
      columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col y = 0)
    (zeroAt0 : columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col 0 = 0)
    (colDate : col.val = c - c % d + v) (room : v < c - c % d)
    (headCap : CutGap (rotate X) G col.val) (initialCap : IsCut (rotate X) col.val)
    (visible : ∀ i j : Fin (col.val + 1), i ≤ j → i ≠ 0 → j ≠ Fin.last col.val →
      kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) (G + i.val) (G + j.val) =
        kernelEntry (isConnectedSkew_rotate hX) (span_turn hN) i.val j.val)
    (lostE : e < l) (lostFit : l + c % d < v)
    {P₀ P₁ U₀ U₁ : Diagram}
    (hP₀ : IsConnectedSkew P₀) (hP₁ : IsConnectedSkew P₁)
    (hU₀ : IsConnectedSkew U₀) (hU₁ : IsConnectedSkew U₁)
    (spanP : span P₀ = span P₁) (spanU : span U₀ = span U₁)
    {r r' : ℕ}
    (priorP : ∀ t < r, uA hP₀ t = uA hP₁ t)
    (priorU : ∀ t < r', uA hU₀ t = uA hU₁ t)
    (crossRead : Q v (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) - Q v (-(l : ZMod B)) =
      uA hP₁ r - uA hP₀ r)
    (postRead : Q 0 (-(l : ZMod B) + v) - Q 0 (-(l : ZMod B)) =
      uA hU₁ r' - uA hU₀ r')
    (move : Q v (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) - Q v (-(l : ZMod B)) ≠ 0) :
    B / d = 2 ∧
      Q v (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) - Q v (-(l : ZMod B)) =
        (columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d + v) /
          columnDifference (isConnectedSkew_rotate hX) (span_turn hN) G C col (c - c % d)) *
        (Q 0 (-(l : ZMod B) + v) - Q 0 (-(l : ZMod B))) := by
  obtain ⟨E⟩ := one_increase_same_column_ending (hX := hX) (hN := hN) col Q step lead low
    zeroAt0 colDate room headCap initialCap visible
  have vN : v < N := by
    have cN := headCap.after.1
    rw [span_turn hN] at cN
    omega
  have d0 : 0 < d := by have := lists.e_lt; omega
  obtain ⟨m, hm⟩ := lists.d_dvd
  have m2 : 2 ≤ m := by
    by_contra no
    interval_cases m <;> simp_all
  have two : 2 ≤ B / d := by rw [hm, Nat.mul_div_cancel_left _ d0]; exact m2
  exact same_column_ending_cycle_forces_index_two (hX := hX) (hN := hN) col Q step lead
    colDate vN E lostE lostFit hP₀ hP₁ hU₀ hU₁ spanP spanU priorP priorU crossRead postRead move two

/-- In the index-two case the surviving equation is consistent with nonzero
primitive input differences. Thus equal integer weights alone cannot pay the loss. -/
theorem same_integer_weight_nonzero_consistent :
    ∃ eta cross post : HField, GaussUnit eta ∧ GaussUnit cross ∧ GaussUnit post ∧
      eta ≠ 0 ∧ cross ≠ 0 ∧ post ≠ 0 ∧ cross = eta * post := by
  exact ⟨1, 1, 1, Signal2.gaussUnit_one, Signal2.gaussUnit_one, Signal2.gaussUnit_one,
    one_ne_zero, one_ne_zero, one_ne_zero, by simp⟩

end SkewExistenceAyb.DescLoad
