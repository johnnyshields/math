/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinL2Rot
import SkewRestorationClock.Windows.BordersWinNativeSeats
import SkewRestorationClock.Windows.BordersWinRefSum
import SkewRestorationClock.Windows.BordersWinCompositePeriod
import SkewRestorationClock.Compensation.Comp2PairEnter

/-!
# Instances of the general theorems of `Windows/`

Each theorem below applies a general theorem with every hypothesis discharged on a held pair.

* `l2_composite_source_witness`: `exists_composite_occ` at the pair of span `17` (`t = 2`).
* `l2_proper_composite_source_witness`: `exists_proper_composite_occ` at the same pair
  (`2 ≤ t`, `⟨l2OuterS, pairMark⟩` proper legal).
* `pair20_spanning_witness`: `spanning_neutral_of_composite` at the first internal head `[3, 5]`
  of the `N = 20` mate (`pairMate_comp_head`).
* `native_of_slot_bounds_witness`: `native_of_slot_bounds` for the case `a` table with
  `R = {0}`, `C = {1}`, `s = 0`, `t = 1`, `w = 1`, with the head the neutral choice `(0, 0)`.
* `finite_native_witness`: `finite_native` for `T = ∅`, `I = {0, 1}`, `S = {0}`.
* `refSum_witness`: `HeadSplit.refSum_eq` for the zero head split; this instance is trivial and no
  held pair supplies a `HeadSplit` of these boards inside `Windows/`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Cell

/-- `exists_composite_occ` at the `l = 2` pair, every hypothesis discharged. -/
theorem l2_composite_source_witness {f : Lambda} (S : Setting 3 2 8 f l2Src l2Mate) {k : ℕ}
    (hk : k < S.O₁.r) :
    ∃ D : Diagram, IsConnectedSkew D ∧ span D = 2 ∧
      ∃ u, (compProfile (S.O₁.flags.comp k hk)).cells = translate u (pairMark.compose D) := by
  obtain ⟨v, hv⟩ := l2Src_hv
  exact exists_composite_occ l2Src S.O₁ pairMark_legal pairMark_period (by norm_num)
    l2OuterS_connected (eq_translate_symm hv)
    (by rw [pairMark_width, l2Src_span]; exact l2_largeHeights_src) (t := 2) (by norm_num)
    (by rw [pairMark_width]) hk

/-- `exists_proper_composite_occ` at the `l = 2` pair, every hypothesis discharged. -/
theorem l2_proper_composite_source_witness {f : Lambda} (S : Setting 3 2 8 f l2Src l2Mate)
    {k : ℕ} (hk : k < S.O₁.r) :
    ∃ D : Diagram, ∃ u, IsProperLegalOfPitch (Chart.mk D pairMark) 3 ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (Chart.mk D pairMark).parent := by
  obtain ⟨v, hv⟩ := l2Src_hv
  have hχ : (Chart.mk l2OuterS pairMark).IsProperLegal :=
    ⟨l2OuterS_connected, by show 2 ≤ l2OuterS.card; decide +kernel,
      by show 2 ≤ pairMark.E.card; decide +kernel, pairMark_legal⟩
  exact exists_proper_composite_occ l2Src S.O₁ pairMark_legal pairMark_period (by norm_num)
    l2OuterS_connected hχ (eq_translate_symm hv)
    (by rw [pairMark_width, l2Src_span]; exact l2_largeHeights_src) (t := 2) (by norm_num)
    (by rw [pairMark_width]) hk

/-- `spanning_neutral_of_composite` at the spanning first internal head of the `N = 20` mate. -/
theorem pair20_spanning_witness : wordX matOuter 1 = wordY matOuter 1 :=
  spanning_neutral_of_composite pairMate pairMark'_legal pairMark'_period (by norm_num)
    matOuter_connected
    ⟨0, by rw [SkewGluing.translate_zero]; exact pairMate_cells.symm⟩ le_rfl
    (by rw [matOuter_span]; norm_num)
    (by rw [pairMark'_width]; exact pairMate_comp_head)

/-- `native_of_slot_bounds` on a head whose seats are those of the neutral choice `(0, 0)` of the
case `a` table, every hypothesis discharged by `decide`. -/
theorem native_of_slot_bounds_witness :
    seats 1 (slotHead .a 0 1 {0} {1} 0 0).1 (slotHead .a 0 1 {0} {1} 0 0).2 =
        seats 1 (slotHead .a 0 1 {0} {1} 0 0).1 (slotHead .a 0 1 {0} {1} 0 0).2 ∨
      seats 1 (slotHead .a 0 1 {0} {1} 0 0).1 (slotHead .a 0 1 {0} {1} 0 0).2 =
        seats 1 (slotHead .a 0 1 {0} {1} 1 1).1 (slotHead .a 0 1 {0} {1} 1 1).2 :=
  native_of_slot_bounds .a (s := 0) (t := 1) (w := 1) (by norm_num) (by norm_num)
    (Or.inl (by norm_num)) {0} {1}
    (R' := (slotHead .a 0 1 {0} {1} 0 0).1) (C' := (slotHead .a 0 1 {0} {1} 0 0).2)
    (by decide) (by decide) (by decide)

/-- `finite_native` on `T = ∅`, `I = {0, 1}`, `S = {0}`. -/
theorem finite_native_witness :
    ({0} : Finset ℕ) = insert 0 ∅ ∨ ({0} : Finset ℕ) = insert 1 ∅ :=
  finite_native (T := ∅) (S := {0}) (I := {0, 1}) (a := 0) (b := 1) (by norm_num)
    (by decide) (by decide) (by decide) (by decide)

/-- `HeadSplit.refSum_eq` for the zero head split (trivial instance). -/
theorem refSum_witness : ∃ c : ℚ, (0 : Matrix (Fin 1) (Fin 1) ℚ) +
    adj (gram 0 (1 : PowerSeries ℚ)) (0 : Matrix (Fin 1) (Fin 1) ℚ) =
      (0 : Matrix (Fin 1) (Fin 1) ℚ) + 0 + c • E0 0 (1 : PowerSeries ℚ) := by
  let S : HeadSplit 0 (1 : PowerSeries ℚ) 2 :=
    { A := 0, Bp := fun _ => 0, Bm := fun _ => 0, lamP := fun _ => 0, lamM := fun _ => 0,
      X := fun _ => 0, corner_X := fun _ => by simp [corner],
      plus := fun _ => by simp [adj], minus := fun _ => by simp [adj] }
  exact S.refSum_eq (fun _ => 0) (fun _ => 0) (fun _ => by simp [S]) 1

end SkewRestorationClock.Windows
