/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.TerminalNativeDictionary

/-!
# The literal native terminal spectrum

The true terminal boards and their two native alternatives are read in both
orientations on the unchanged composites. The labels retain the full mark
and the genuine zero and terminal slots (`a12terminal:dictionary`).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open scoped Matrix

private theorem terminalReflectFlags_erase (w r : ℤ) (F : Finset ℤ) :
    terminalReflectFlags w (F.erase r) = (terminalReflectFlags w F).erase (w - r) := by
  simpa [terminalPatch] using terminalReflectFlags_patch w F r 0

private theorem terminalReflectFlags_insert (w r : ℤ) (F : Finset ℤ) :
    terminalReflectFlags w (insert r F) = insert (w - r) (terminalReflectFlags w F) := by
  simpa [terminalPatch] using terminalReflectFlags_patch w F r 1

private theorem terminal_reflected_grid_flags {ω : MarkedInner} (h : ω.IsLegal)
    {A : Diagram} (hA : IsConnectedSkew A) {j : ℤ} (hj : 0 ≤ j) (hjm : j ≤ (span A : ℤ)) :
    let D := ω.compose A
    let q := j * ω.period
    let u := ((span A : ℤ) - j) * ω.period
    let w := ω.widthZ
    terminalClosedRows (rotate D) u w = terminalReflectFlags w (terminalClosedCols D q w) ∧
      terminalClosedCols (rotate D) u w = terminalReflectFlags w (terminalClosedRows D q w) := by
  intro D q u w
  have hs := MarkedInner.span_compose_Z h hA
  have hp : 0 < ω.period := h.period_pos
  have hq : 0 ≤ q := mul_nonneg hj hp.le
  have hw : 0 ≤ w := Int.natCast_nonneg _
  have hqw : q + w ≤ (span D : ℤ) := by
    have he := mul_le_mul_of_nonneg_right hjm hp.le
    change j * ω.period + ω.widthZ ≤ _
    rw [show (span D : ℤ) = (span A : ℤ) * ω.period + ω.widthZ from hs]
    omega
  have he := terminal_closed_flags_rotate (h.isConnectedSkew_compose hA) hq hw hqw
  dsimp only at he
  have hpos : (span D : ℤ) - q - w = u := by
    change (span (ω.compose A) : ℤ) - j * ω.period - ω.widthZ = _
    rw [hs]
    dsimp only [u]
    ring
  rwa [hpos] at he

private theorem terminal_ordinary_mark_contacts {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (ha : ω.case = .a) {s t : ℤ} (hp : ω.IsPhases s t) :
    s ∈ terminalClosedRows ω.W 0 ω.widthZ ∧ t ∈ terminalClosedCols ω.W 0 ω.widthZ := by
  let O : Diagram := {(0, 0)}
  have hO : IsConnectedSkew O := isConnectedSkew_singleton _
  have hspan : span O = 1 := by decide
  have he := terminal_ordinary_native_port_slots h hO ha hp
    (j := (span O : ℤ)) (by positivity) le_rfl
  rw [show ω.compose O = ω.E from compose_zero_cell ω, Xw_span (span_pos hO),
    Yw_span (span_pos hO), hspan, Nat.cast_one, one_mul] at he
  have hs : 0 ≤ s := by have := hp.1; omega
  have ht := hp.2.2.1
  have htw := hp.2.2.2.1.le
  have hx := (native_upper_mark_words h hp hs hp.2.1).1
  have hy := (native_upper_mark_words h hp ht htw).2
  simp [ha, he.1] at hx
  simp [ha, he.2] at hy
  exact ⟨by simp [terminalClosedRows, terminalWordFlags, hs, hp.2.1, hx],
    by simp [terminalClosedCols, terminalWordFlags, ht, htw, hy]⟩

private theorem terminal_mixed_mark_contacts {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hd : ω.case = .d) {s t : ℤ} (hp : ω.IsPhases s t) :
    s ∉ terminalClosedCols ω.W 0 ω.widthZ ∧ t ∈ terminalClosedCols ω.W 0 ω.widthZ := by
  let O : Diagram := {(0, 0)}
  have hO : IsConnectedSkew O := isConnectedSkew_singleton _
  have hspan : span O = 1 := by decide
  have he := terminal_mixed_native_port_slots h hO hd hp
    (j := (span O : ℤ)) (by positivity) le_rfl
  rw [show ω.compose O = ω.E from compose_zero_cell ω, Xw_span (span_pos hO),
    Yw_span (span_pos hO), hspan, Nat.cast_one, one_mul, sub_self] at he
  have hs : 0 ≤ s := by have := hp.1; omega
  have ht := hp.2.2.1
  have htw := hp.2.2.2.1.le
  have hst : s ≠ t := (h.phases_lt (Or.inr hd) hp).ne'
  have hx := (native_upper_mark_words h hp hs hp.2.1).2
  have hy := (native_upper_mark_words h hp ht htw).2
  simp [hd, he.1, hst] at hx
  simp [hd, he.2] at hy
  exact ⟨by simp [terminalClosedCols, terminalWordFlags, hx],
    by simp [terminalClosedCols, terminalWordFlags, ht, htw, hy]⟩

/-- Ordinary true terminal boards in both readings. Only the true terminal
row is removed here: the terminal band starts at a positive absolute grid,
so its relative column zero is not the true outside column. -/
theorem terminal_ordinary_proper_end_flags {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (ha : ω.case = .a) {s t : ℤ} (hp : ω.IsPhases s t) (hf : 2 ≤ ω.period)
    {A : Diagram} (hA : IsConnectedSkew A) :
    let X := terminalClosedRows ω.W 0 ω.widthZ
    let Y := terminalClosedCols ω.W 0 ω.widthZ
    let X' := terminalReflectFlags ω.widthZ Y
    let Y' := terminalReflectFlags ω.widthZ X
    let D := ω.compose A
    let q := (span A : ℤ) * ω.period
    let w := ω.widthZ
    (terminalClosedRows D q w).erase w = X.erase w ∧ terminalClosedCols D q w = Y.erase t ∧
      (terminalClosedRows (rotate D) q w).erase w = X'.erase w ∧
      terminalClosedCols (rotate D) q w = Y'.erase (w - s) := by
  intro X Y X' Y' D q w
  obtain ⟨hS, hT⟩ := terminal_ordinary_mark_contacts h ha hp
  have htop := terminal_ordinary_band_flags h ha hp hf hA
    (j := (span A : ℤ)) (by positivity) le_rfl
  have hstart := terminal_ordinary_band_flags h ha hp hf hA
    (j := 0) le_rfl (by positivity)
  have hturn := terminal_reflected_grid_flags h.1 hA (j := 0) le_rfl (by positivity)
  dsimp only at hturn
  simp only [Xw_span (span_pos hA), Yw_span (span_pos hA), terminalPatch,
    ite_eq_right (zero_ne_one : (0 : ℤ) ≠ 1),
    Finset.insert_eq_of_mem hS] at htop
  simp [Xw_zero, Yw_zero, terminalPatch, hT] at hstart
  simp only [sub_zero, zero_mul, hstart.1, hstart.2, terminalReflectFlags_erase] at hturn
  exact ⟨congrArg (fun F : Finset ℤ => F.erase w) htop.1, htop.2,
    congrArg (fun F : Finset ℤ => F.erase w) hturn.1, hturn.2⟩

/-- Mixed true terminal boards. The extra reflected row is genuinely absent
from the reflected mark before insertion; it is not the true terminal row. -/
theorem terminal_mixed_proper_end_flags {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hd : ω.case = .d) {s t : ℤ} (hp : ω.IsPhases s t) (hf : 2 ≤ ω.period)
    {A : Diagram} (hA : IsConnectedSkew A) :
    let X := terminalClosedRows ω.W 0 ω.widthZ
    let Y := terminalClosedCols ω.W 0 ω.widthZ
    let X' := terminalReflectFlags ω.widthZ Y
    let Y' := terminalReflectFlags ω.widthZ X
    let D := ω.compose A
    let q := (span A : ℤ) * ω.period
    let w := ω.widthZ
    (terminalClosedRows D q w).erase w = X.erase w ∧ terminalClosedCols D q w = Y.erase t ∧
      (terminalClosedRows (rotate D) q w).erase w = insert (w - s) (X'.erase w) ∧
      terminalClosedCols (rotate D) q w = Y' ∧ w - s ∉ X' := by
  intro X Y X' Y' D q w
  obtain ⟨hS, hT⟩ := terminal_mixed_mark_contacts h hd hp
  have htop := terminal_mixed_band_flags h hd hp hf hA
    (j := (span A : ℤ)) (by positivity) le_rfl
  have hstart := terminal_mixed_band_flags h hd hp hf hA
    (j := 0) le_rfl (by positivity)
  have hturn := terminal_reflected_grid_flags h.1 hA (j := 0) le_rfl (by positivity)
  have hErase : s ∉ (terminalClosedCols ω.W 0 ω.widthZ).erase t :=
    fun hs => hS (Finset.mem_of_mem_erase hs)
  dsimp only at hturn
  simp [Xw_span (span_pos hA), Yw_span (span_pos hA), terminalPatch, hErase] at htop
  simp [Xw_zero, Yw_zero, terminalPatch, hT] at hstart
  simp only [sub_zero, zero_mul, hstart.1, hstart.2, terminalReflectFlags_insert] at hturn
  have hu : w - s ≠ w := by have := hp.1; omega
  have hrow : (terminalClosedRows (rotate D) q w).erase w = insert (w - s) (X'.erase w) := by
    rw [hturn.1]
    change (insert (w - s) X').erase w = _
    exact Finset.erase_insert_of_ne hu
  have hAbsent : w - s ∉ X' := by
    change w - s ∉ terminalReflectFlags w Y
    rw [terminal_mem_reflect_flags, sub_sub_cancel]
    exact hS
  exact ⟨congrArg (fun F : Finset ℤ => F.erase w) htop.1, htop.2, hrow, hturn.2, hAbsent⟩

/-- The ordinary native minor (`bit = false`) and overlap (`bit = true`)
at a real grid, and at its complementary grid in the turned original.
Both lists are complete closed bands at the original absolute positions. -/
theorem terminal_ordinary_native_choice_flags {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (ha : ω.case = .a) {s t : ℤ} (hp : ω.IsPhases s t) (hf : 2 ≤ ω.period)
    {A : Diagram} (hA : IsConnectedSkew A) {j : ℤ} (hj : 0 ≤ j) (hjm : j ≤ (span A : ℤ))
    (bit : Bool) (hX : Xw A j = if bit then 1 else 0) (hY : Yw A j = if bit then 1 else 0) :
    let X := terminalClosedRows ω.W 0 ω.widthZ
    let Y := terminalClosedCols ω.W 0 ω.widthZ
    let X' := terminalReflectFlags ω.widthZ Y
    let Y' := terminalReflectFlags ω.widthZ X
    let D := ω.compose A
    let q := j * ω.period
    let u := ((span A : ℤ) - j) * ω.period
    let w := ω.widthZ
    terminalClosedRows D q w = (if bit then X else X.erase s) ∧
      terminalClosedCols D q w = (if bit then Y else Y.erase t) ∧
      terminalClosedRows (rotate D) u w = (if bit then X' else X'.erase (w - t)) ∧
      terminalClosedCols (rotate D) u w = (if bit then Y' else Y'.erase (w - s)) := by
  intro X Y X' Y' D q u w
  obtain ⟨hs, ht⟩ := terminal_ordinary_mark_contacts h ha hp
  have hread := terminal_ordinary_band_flags h ha hp hf hA hj hjm
  have hturn := terminal_reflected_grid_flags h.1 hA hj hjm
  dsimp only at hturn
  cases bit <;>
    simp [hX, hY, terminalPatch, hs, ht] at hread <;>
    simp only [hread.1, hread.2, terminalReflectFlags_erase] at hturn <;>
    exact ⟨hread.1, hread.2, hturn.1, hturn.2⟩

/-- The mixed native minor and overlap at a real grid and its complementary
turned grid. The absent lower column is inserted only for the minor; all
original rows remain literal in the forward direction. -/
theorem terminal_mixed_native_choice_flags {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hd : ω.case = .d) {s t : ℤ} (hp : ω.IsPhases s t) (hf : 2 ≤ ω.period)
    {A : Diagram} (hA : IsConnectedSkew A) {j : ℤ} (hj : 0 ≤ j) (hjm : j ≤ (span A : ℤ))
    (bit : Bool) (hX : Xw A j = if bit then 1 else 0) (hY : Yw A j = if bit then 1 else 0) :
    let X := terminalClosedRows ω.W 0 ω.widthZ
    let Y := terminalClosedCols ω.W 0 ω.widthZ
    let X' := terminalReflectFlags ω.widthZ Y
    let Y' := terminalReflectFlags ω.widthZ X
    let D := ω.compose A
    let q := j * ω.period
    let u := ((span A : ℤ) - j) * ω.period
    let w := ω.widthZ
    terminalClosedRows D q w = X ∧
      terminalClosedCols D q w = (if bit then Y else insert s (Y.erase t)) ∧
      terminalClosedRows (rotate D) u w =
        (if bit then X' else insert (w - s) (X'.erase (w - t))) ∧
      terminalClosedCols (rotate D) u w = Y' := by
  intro X Y X' Y' D q u w
  obtain ⟨hs, ht⟩ := terminal_mixed_mark_contacts h hd hp
  have hread := terminal_mixed_band_flags h hd hp hf hA hj hjm
  have hturn := terminal_reflected_grid_flags h.1 hA hj hjm
  dsimp only at hturn
  cases bit <;>
    simp [hX, hY, terminalPatch, hs, ht] at hread <;>
    simp only [hread.1, hread.2, terminalReflectFlags_erase, terminalReflectFlags_insert]
      at hturn <;>
    exact ⟨hread.1, hread.2, hturn.1, hturn.2⟩

end SkewRestorationBash
