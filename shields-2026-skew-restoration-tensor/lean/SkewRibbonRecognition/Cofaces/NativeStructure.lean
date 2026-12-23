-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/NativeStructure.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/NativeStructure.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/NativeStructure.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.NativeResponse
import SkewRibbonRecognition.Cofaces.FixedSystem

/-!
# The two copies of the rows and columns of a mixed finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): at a legal case-(d) mark the rows
`X_J` are the rows of `[0, r)` together with `r + X_W`, and the columns `Y_J` are the columns of
`[0, r)` together with `r + (Y_W \ {s, t})`.

* `betaX_high_iff`, `betaX_high`: `r + a ∈ X_J ↔ a ∈ X_J` for `1 ≤ a ≤ v`; a row at or above `r`
  is `r + a` with `a ∈ X_J`, `a ≤ v`.
* `betaY_high`: a column at or above `r` is `r + a` with `a ∈ Y_J`, `a ≠ s, t`.
* `native_mark_count`: the native rows and columns have equally many entries at most `v`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

theorem betaX_high_iff {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ μ.width) :
    μ.period + a ∈ betaX μ.E ↔ a ∈ betaX μ.E := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hX := mixed_Xw_high hl hc hph (x := a) (by omega) h2
  rw [mem_betaX_iff_Xw hJ, mem_betaX_iff_Xw hJ, hX]
  constructor
  · rintro ⟨-, -, h⟩; exact ⟨h1, by omega, h⟩
  · rintro ⟨-, -, h⟩; exact ⟨by omega, by omega, h⟩

theorem betaX_high {x : ℤ} (hx : x ∈ betaX μ.E) (hr : μ.period ≤ x) :
    x - μ.period ∈ betaX μ.E ∧ x - μ.period ≤ μ.width := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  rw [mem_betaX_iff_Xw hJ] at hx
  have hX := mixed_Xw_high hl hc hph (x := x - μ.period) (by omega) (by omega)
  rw [show μ.period + (x - μ.period) = x by ring, hx.2.2] at hX
  have ha1 : 1 ≤ x - μ.period := by
    by_contra h
    have : x - μ.period = 0 := by omega
    rw [this, Xw_zero] at hX; omega
  refine ⟨(mem_betaX_iff_Xw hJ _).mpr ⟨ha1, by omega, hX.symm⟩, by omega⟩

theorem betaY_high {y : ℤ} (hy : y ∈ betaY μ.E) (hr : μ.period ≤ y) :
    y - μ.period ∈ betaY μ.E ∧ y - μ.period ≠ s ∧ y - μ.period ≠ t ∧
      y - μ.period < μ.width := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  rw [mem_betaY_iff_Yw hJ] at hy
  have hY := mixed_Yw_high hl hc hph (x := y - μ.period) (by omega) (by omega)
  rw [show μ.period + (y - μ.period) = y by ring, hy.2.2] at hY
  by_cases hst : y - μ.period = s ∨ y - μ.period = t
  · rw [if_pos hst] at hY; omega
  · rw [if_neg hst] at hY
    push Not at hst
    exact ⟨(mem_betaY_iff_Yw hJ _).mpr ⟨by omega, by omega, hY.symm⟩, hst.1, hst.2, by omega⟩

/-- The native rows and columns have equally many entries at most `v`. -/
theorem native_mark_count :
    ((nativeRows μ).filter fun x : ℤ => x ≤ (μ.width : ℤ)).card =
      ((nativeCols μ t).filter fun x : ℤ => x ≤ (μ.width : ℤ)).card := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hcard, -⟩ := native_counts hl hc hph
  have hk := tail_count hJ (r := μ.period) (θ := μ.width + 1) (by omega) (by omega) (by omega)
  have hh1 : hwd μ.E (μ.width + 1 - 1) = 1 := by
    rw [show (μ.width : ℤ) + 1 - 1 = μ.width by ring]; exact (mixed_heights hl).1
  rw [hh1, (mixed_heights hl).2.1] at hk
  have htY : t ∈ (betaY μ.E).filter (· < μ.period) := by
    rw [Finset.mem_filter, mem_betaY_iff_Yw hJ]
    exact ⟨⟨ht0, by omega, (mixed_slots hl hc hph).2.1⟩, by omega⟩
  have e1 := card_filter_erase ((betaY μ.E).filter (· < μ.period)) htY (μ.width + 1)
  rw [if_neg (by omega)] at e1
  have hX1 := Finset.card_filter_add_card_filter_not (s := nativeRows μ)
    (fun x : ℤ => x ≤ (μ.width : ℤ))
  have hX2 := Finset.card_filter_add_card_filter_not (s := nativeCols μ t)
    (fun x : ℤ => x ≤ (μ.width : ℤ))
  have eX : ((nativeRows μ).filter fun x : ℤ => ¬ x ≤ (μ.width : ℤ)) =
      ((betaX μ.E).filter (· < μ.period)).filter (fun x : ℤ => (μ.width : ℤ) + 1 ≤ x) := by
    ext x; simp only [nativeRows, Finset.mem_filter]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, by omega⟩
  have eY : ((nativeCols μ t).filter fun x : ℤ => ¬ x ≤ (μ.width : ℤ)) =
      (((betaY μ.E).filter (· < μ.period)).erase t).filter (fun x : ℤ => (μ.width : ℤ) + 1 ≤ x) := by
    ext x; simp only [nativeCols, Finset.mem_filter]; constructor
    · rintro ⟨h1, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by omega⟩
  rw [eX] at hX1
  rw [eY] at hX2
  have e2 := congrArg (fun z : ℕ => (z : ℤ)) hcard
  push_cast at e2 e1 hk hX1 hX2
  simp only [Nat.cast_inj] at *
  omega

end Actual

end SkewRibbonRecognition
