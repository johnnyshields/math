-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastTerms.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastTerms.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastTerms.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastSets

/-!
# The pencil terms at the observable level

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the paragraph "The actual pencil": a term
`ℓ_{b + k r} Q_b` with `b ∉ I` vanishes, because either `b` is no residue of `X_E`, or the row
`b + k r` lies beyond `N`, or the replacement row of `Q_b` is an existing proper row; and for
`b ∈ I` the row `b + k r` is a row of `E` in the last window.

* `obs_term_zero`, `obs_mem_window`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Matrix

section Terms

variable {μ : MarkedInner} (hl0 : μ.IsLegal) (hd : μ.case = .d)
  {V : Diagram} (hV : IsConnectedSkew V) (hsp3 : 3 ≤ span V)
include hl0 hd hV hsp3

theorem obs_term_zero {n : ℕ} {P : Profile n} (hP : cellProfile (μ.compose V) = ⟨n, P⟩)
    {b : ℤ} (hb1 : 1 ≤ b) (hbr : b ≤ μ.period) (hbI : b ∉ obsI μ) :
    ellAt P (b + (obsK μ (span V) : ℤ) * μ.period) *
      rowRep P ((span (μ.compose V) : ℤ) + b - μ.period) = 0 := by
  classical
  obtain ⟨s, t, hph⟩ := phases_of_d hl0 hd
  have hnar := hl0.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl0 hd hph
  have hE := hl0.isConnectedSkew_compose hV
  have hM := mixedG_E_span hl0 hV hsp3 hd
  have hN : P.xi 0 = (span (μ.compose V) : ℤ) := (xi_zero_profile hE hP).symm
  have hsp : (3 : ℤ) ≤ span V := by exact_mod_cast hsp3
  by_cases hbB : b ∈ nativeRows μ
  · by_cases hS : (b + μ.width) % μ.period ∉ nativeRows μ
    · -- `b ∈ S \ I`: the row is beyond `N`
      have hbS : b ∈ obsS μ := Finset.mem_filter.mpr ⟨hbB, hS⟩
      have hSp : ((obsS μ).filter (· ≤ (μ.width : ℤ))).Nonempty := by
        by_contra hn
        apply hbI
        unfold obsI
        rw [if_neg hn]; exact hbS
      have hbv : (μ.width : ℤ) < b := by
        by_contra hle
        apply hbI
        unfold obsI
        rw [if_pos hSp]
        exact Finset.mem_filter.mpr ⟨hbS, not_lt.mp hle⟩
      have hk : (obsK μ (span V) : ℤ) = span V := by
        unfold obsK; rw [if_pos hSp]
      rw [hk]
      have : ellAt P (b + (span V : ℤ) * μ.period) = 0 := by
        apply ellAt_eq_zero_of_gt
        rw [hN, hM]; linarith
      rw [this, zero_mul]
    · -- the replacement row of `Q_b` is an existing proper row
      have hS' : (b + μ.width) % μ.period ∈ nativeRows μ := not_not.mp hS
      have hb' := nativeRows_bounds hl0 hbB
      have hq : ((span (μ.compose V) : ℤ) + b - μ.period) ∈ betaX (μ.compose V) := by
        rcases mod_cases b μ.width μ.period hb'.1 hb'.2 hv1 hnar.2 with ⟨hlt, hmod⟩ | ⟨hge, hmod⟩
        · rw [hmod] at hS'
          have := rows_mem hl0 hd hV hS' (span V - 1) (Or.inr (by omega))
          convert this using 1
          rw [Nat.cast_sub (by omega : 1 ≤ span V), hM]; push_cast; ring
        · rw [hmod] at hS'
          have := rows_mem hl0 hd hV hS' (span V)
            (Or.inl ⟨by omega, le_rfl⟩)
          convert this using 1
          rw [hM]; ring
      obtain ⟨i, hi⟩ := (mem_betaX_profile hP _).mp hq
      have hi0 : i ≠ 0 := fun h => by
        rw [h, hN] at hi; omega
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
      rw [← hi, rowRep_xi_succ, mul_zero]
  · -- `b` is no residue of `X_E`
    have : ellAt P (b + (obsK μ (span V) : ℤ) * μ.period) = 0 := by
      by_contra hne
      have hx := (mem_betaX_profile hP _).mpr (ellAt_ne_zero_label P hne)
      obtain ⟨j, y, hy, hxe⟩ := rows_of hl0 hd hV hx
      have hy' := nativeRows_bounds hl0 hy
      have hpos := hl0.period_pos
      have hu : (j : ℤ) = (obsK μ (span V) : ℤ) := by
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with h1 | h1
        · have : ((j : ℤ) - obsK μ (span V)) * μ.period ≤ -μ.period := by nlinarith
          nlinarith
        · have : ((j : ℤ) - obsK μ (span V)) * μ.period ≥ μ.period := by nlinarith
          nlinarith
      rw [hu] at hxe
      have : b = y := by linarith
      exact hbB (this ▸ hy)
    rw [this, zero_mul]

theorem obs_mem_window {b : ℤ} (hb : b ∈ obsI μ) :
    (b + (obsK μ (span V) : ℤ) * μ.period) ∈ betaX (μ.compose V) ∧
      (span (μ.compose V) : ℤ) - μ.period < b + (obsK μ (span V) : ℤ) * μ.period := by
  classical
  obtain ⟨h1, hbr, hbB, hmod, hSp1, hSp2⟩ := obsI_props hl0 hb
  have hM := mixedG_E_span hl0 hV hsp3 hd
  have hnar := hl0.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hsp : (3 : ℤ) ≤ span V := by exact_mod_cast hsp3
  by_cases hSp : ((obsS μ).filter (· ≤ (μ.width : ℤ))).Nonempty
  · have hk : (obsK μ (span V) : ℤ) = span V := by
      unfold obsK; rw [if_pos hSp]
    have hbv := hSp1 hSp
    rw [hk]
    refine ⟨?_, by rw [hM]; omega⟩
    have := rows_mem hl0 hd hV hbB (span V) (Or.inl ⟨hbv, le_rfl⟩)
    rwa [add_comm] at this
  · have hk : (obsK μ (span V) : ℤ) = (span V : ℤ) - 1 := by
      unfold obsK; rw [if_neg hSp]; push_cast [Nat.cast_sub (by omega : 1 ≤ span V)]; ring
    have hbv := hSp2 hSp
    rw [hk]
    refine ⟨?_, by rw [hM]; nlinarith⟩
    have := rows_mem hl0 hd hV hbB (span V - 1) (Or.inr (by omega))
    rw [Nat.cast_sub (by omega : 1 ≤ span V)] at this
    push_cast at this
    rwa [add_comm] at this

end Terms

end SkewRibbonRecognition
