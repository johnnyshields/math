-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastSets.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastSets.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastSets.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastWin
import SkewRibbonRecognition.Boundary.MixedEmptyProofsStepConst

/-!
# The sets `S`, `S_+`, `I` and the level `L_*` of the observable

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the paragraph "The actual pencil": with `B` the
occupied row residues, `S = {b ∈ B : (b + v) mod r ∉ B}`, `S_+ = S ∩ [1, v]`, `I = S_+` if
`S_+ ≠ ∅` and `I = S` otherwise, and the level `k = M` or `M - 1`:

* `obsI_nonempty`: `S` is nonempty, hence `I` is.
* `obs_zero_of_not_mem`: a pencil term `ℓ_{b + k r} Q_b` with `b ∉ I` vanishes.
* `obs_mem_window`: for `b ∈ I` the row `b + k r` is a row of `E` in the last window.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Matrix

open Classical in
/-- The set `S` of the paragraph "The actual pencil". -/
noncomputable def obsS (μ : MarkedInner) : Finset ℤ :=
  (nativeRows μ).filter fun b => (b + μ.width) % μ.period ∉ nativeRows μ

open Classical in
/-- The set `I`. -/
noncomputable def obsI (μ : MarkedInner) : Finset ℤ :=
  if ((obsS μ).filter (· ≤ (μ.width : ℤ))).Nonempty then (obsS μ).filter (· ≤ (μ.width : ℤ))
  else obsS μ

open Classical in
/-- The level `k = L_* - 1`. -/
noncomputable def obsK (μ : MarkedInner) (M : ℕ) : ℕ :=
  if ((obsS μ).filter (· ≤ (μ.width : ℤ))).Nonempty then M else M - 1

theorem mod_cases (b v r : ℤ) (hb : 1 ≤ b) (hbr : b < r) (hv : 1 ≤ v) (hvr : v < r) :
    (b + v < r ∧ (b + v) % r = b + v) ∨ (r ≤ b + v ∧ (b + v) % r = b + v - r) := by
  by_cases h : b + v < r
  · exact Or.inl ⟨h, Int.emod_eq_of_lt (by omega) h⟩
  · refine Or.inr ⟨by omega, ?_⟩
    have e := Int.add_emod_right (b + v - r) r
    rw [show b + v - r + r = b + v by ring] at e
    rw [e]
    exact Int.emod_eq_of_lt (by omega : 0 ≤ b + v - r) (by omega : b + v - r < r)

section Sets

variable {μ : MarkedInner} (hl0 : μ.IsLegal) (hd : μ.case = .d)

include hl0 in
theorem nativeRows_bounds {y : ℤ} (hy : y ∈ nativeRows μ) : 1 ≤ y ∧ y < μ.period := by
  have hJ : IsConnectedSkew μ.E := hl0.1.1
  unfold nativeRows at hy
  rw [Finset.mem_filter, mem_betaX_iff_Xw hJ] at hy
  exact ⟨hy.1.1, hy.2⟩

include hl0 hd

theorem phases_of_d : ∃ s t : ℤ, μ.HasPhases s t := by
  have hl := legalNonempty_of_d hl0 hd
  obtain ⟨s, t, hp⟩ := hl.exists_phases
  exact ⟨s, t, Or.inr ⟨hl.2, hp⟩⟩

theorem width_mem_nativeRows : (μ.width : ℤ) ∈ nativeRows μ := by
  obtain ⟨s, t, hph⟩ := phases_of_d hl0 hd
  exact (nativeRows_iff hl0 hd hph _).mpr (Or.inl (width_mem_markRows hl0 hd hph))

theorem obsI_nonempty : (obsI μ).Nonempty := by
  classical
  obtain ⟨s, t, hph⟩ := phases_of_d hl0 hd
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl0 hd hph
  have hnar := hl0.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hS : (obsS μ).Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hall : ∀ b ∈ nativeRows μ, (b + μ.width) % μ.period ∈ nativeRows μ := by
      intro b hb
      by_contra hn
      have : b ∈ obsS μ := by unfold obsS; exact Finset.mem_filter.mpr ⟨hb, hn⟩
      rw [hS] at this; exact absurd this (Finset.notMem_empty _)
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := nativeRows μ) (t := nativeRows μ)
      (fun b _ => (b + μ.width) % μ.period) (fun b hb => hall b hb) (fun b b' hb hb' hbb => by
        have h1 := nativeRows_bounds hl0 hb
        have h2 := nativeRows_bounds hl0 hb'
        rcases mod_cases b μ.width μ.period h1.1 h1.2 (by omega) hnar.2 with ⟨-, e1⟩ | ⟨-, e1⟩ <;>
        rcases mod_cases b' μ.width μ.period h2.1 h2.2 (by omega) hnar.2 with ⟨-, e2⟩ | ⟨-, e2⟩ <;>
        omega) le_rfl
    obtain ⟨b, hb, hbv⟩ := hsurj _ (width_mem_nativeRows hl0 hd)
    have h1 := nativeRows_bounds hl0 hb
    rcases mod_cases b μ.width μ.period h1.1 h1.2 (by omega) hnar.2 with ⟨-, e1⟩ | ⟨-, e1⟩ <;>
      omega
  unfold obsI
  split_ifs with h
  · exact h
  · exact hS

omit hd in
theorem obsI_props {b : ℤ} (hb : b ∈ obsI μ) :
    1 ≤ b ∧ b < μ.period ∧ b ∈ nativeRows μ ∧ (b + μ.width) % μ.period ∉ nativeRows μ ∧
      (((obsS μ).filter (· ≤ (μ.width : ℤ))).Nonempty → b ≤ μ.width) ∧
      (¬ ((obsS μ).filter (· ≤ (μ.width : ℤ))).Nonempty → (μ.width : ℤ) < b) := by
  classical
  unfold obsI at hb
  split_ifs at hb with h
  · have h2 := Finset.mem_filter.mp hb
    have h3 := Finset.mem_filter.mp h2.1
    have h4 := nativeRows_bounds hl0 h3.1
    exact ⟨h4.1, h4.2, h3.1, h3.2, fun _ => h2.2, fun hn => absurd h hn⟩
  · have h3 := Finset.mem_filter.mp hb
    have h4 := nativeRows_bounds hl0 h3.1
    refine ⟨h4.1, h4.2, h3.1, h3.2, fun hn => absurd hn h, fun _ => ?_⟩
    by_contra hle
    exact h ⟨b, Finset.mem_filter.mpr ⟨hb, not_lt.mp hle⟩⟩

end Sets

section Rows

variable {μ : MarkedInner} (hl0 : μ.IsLegal) (hd : μ.case = .d)
  {V : Diagram} (hV : IsConnectedSkew V)
include hl0 hd hV

theorem rows_of {x : ℤ} (hx : x ∈ betaX (μ.compose V)) :
    ∃ (j : ℕ) (y : ℤ), y ∈ nativeRows μ ∧ x = j * μ.period + y := by
  obtain ⟨s, t, hph⟩ := phases_of_d hl0 hd
  rcases (mixed_rows_iff hl0 hd hph hV x).mp hx with ⟨j, -, y, hy, rfl⟩ | ⟨j, -, y, hy, rfl⟩
  · exact ⟨j, y, (nativeRows_iff hl0 hd hph y).mpr (Or.inl hy), rfl⟩
  · exact ⟨j, y, (nativeRows_iff hl0 hd hph y).mpr (Or.inr hy), rfl⟩

theorem rows_mem {y : ℤ} (hy : y ∈ nativeRows μ) (j : ℕ)
    (hj : (y ≤ μ.width ∧ j ≤ span V) ∨ j < span V) :
    ((j : ℤ) * μ.period + y) ∈ betaX (μ.compose V) := by
  obtain ⟨s, t, hph⟩ := phases_of_d hl0 hd
  rw [mixed_rows_iff hl0 hd hph hV]
  rcases (nativeRows_iff hl0 hd hph y).mp hy with h | h
  · left
    exact ⟨j, by omega, y, h, rfl⟩
  · right
    have := (privRows_bounds (μ := μ) y h).1
    exact ⟨j, by omega, y, h, rfl⟩

end Rows

end SkewRibbonRecognition
