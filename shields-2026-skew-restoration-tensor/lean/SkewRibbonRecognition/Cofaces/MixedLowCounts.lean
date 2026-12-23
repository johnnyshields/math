-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedLowCounts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedLowCounts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedLowCounts.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.FixedSystem

/-!
# The low sub-system of the wave-free mixed chart is square and interlaced

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): the rows `X_J ∩ [0, r)` and the columns
`(Y_J ∖ t) ∩ [0, r)` of the wave-free system have equal cardinalities and interlace, because the
native height at `r - 1` is `1` and every height on `[0, N_J)` is positive.

* `mixLowRows`, `mixLowCols`.
* `low_counts`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- The low rows `X_J ∩ [0, r)`. -/
noncomputable def mixLowRows (μ : MarkedInner) : Finset ℤ :=
  (betaX μ.E).filter fun x => x < μ.period

/-- The low columns `(Y_J ∖ t) ∩ [0, r)`. -/
noncomputable def mixLowCols (μ : MarkedInner) (t : ℤ) : Finset ℤ :=
  ((betaY μ.E).erase t).filter fun y => y < μ.period

section Counts

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

/-- **The low sub-system is square and interlaced.** -/
theorem low_counts :
    (mixLowCols μ t).card = (mixLowRows μ).card ∧
      ∀ θ, ((mixLowCols μ t).filter (θ ≤ ·)).card ≤ ((mixLowRows μ).filter (θ ≤ ·)).card := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hpos, hr, -⟩ := native_heights hl hc hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < (span μ.E : ℤ) ∧ Yw μ.E y = 1 :=
    mem_betaY_iff_Yw hJ
  obtain ⟨-, hYt, -, -⟩ := mixed_slots hl hc hph
  have htY : t ∈ betaY μ.E := (hY t).2 ⟨ht0, by omega, hYt⟩
  have h0Y : (0 : ℤ) ∈ betaY μ.E := (hY 0).2 ⟨le_rfl, by omega, Yw_zero _⟩
  have hX : ∀ x, x ∈ betaX μ.E → 1 ≤ x := fun x hx => ((mem_betaX_iff_Xw hJ x).1 hx).1
  -- the threshold counts of `Y ∩ [0, r)` against `X ∩ [0, r)`
  have hcols : ∀ θ, (((mixLowCols μ t).filter (θ ≤ ·)).card : ℤ) =
      (((betaY μ.E).filter (· < μ.period)).filter (θ ≤ ·)).card -
        if θ ≤ t then 1 else 0 := by
    intro θ
    have e : (mixLowCols μ t).filter (θ ≤ ·) =
        (((betaY μ.E).filter (· < μ.period)).filter (θ ≤ ·)).erase t := by
      ext y; simp only [mixLowCols, Finset.mem_filter, Finset.mem_erase]; tauto
    rw [e]
    have hm : t ∈ ((betaY μ.E).filter (· < μ.period)).filter (θ ≤ ·) ∨ ¬ θ ≤ t := by
      by_cases h : θ ≤ t
      · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨htY, by omega⟩, h⟩)
      · exact Or.inr h
    rcases hm with hm | hm
    · rw [Finset.card_erase_of_mem hm]
      have := Finset.card_pos.mpr ⟨t, hm⟩
      rw [if_pos (Finset.mem_filter.1 hm).2]
      push_cast [Nat.cast_sub this]; ring
    · rw [Finset.erase_eq_of_notMem (fun h => hm (Finset.mem_filter.1 h).2), if_neg hm]; simp
  refine ⟨?_, fun θ => ?_⟩
  · have h0 := tail_count hJ (r := μ.period) (θ := 0) le_rfl (by omega) (by omega)
    have f1 : ((betaX μ.E).filter (· < μ.period)).filter (fun x => 0 ≤ x) =
        mixLowRows μ := by
      ext x; simp only [mixLowRows, Finset.mem_filter]
      constructor
      · rintro ⟨h, -⟩; exact h
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, by have := hX x h1; omega⟩
    have f2 := hcols 0
    rw [f1] at h0
    have hm1 : hwd μ.E (0 - 1) = 0 := by unfold hwd; simp
    rw [hm1, hr] at h0
    rw [if_pos ht0] at f2
    have : ((mixLowCols μ t).filter (0 ≤ ·)) = mixLowCols μ t := Finset.filter_true_of_mem fun y hy => by
      have := Finset.mem_of_mem_erase (Finset.mem_filter.1 hy).1
      exact ((hY y).1 this).1
    rw [this] at f2
    have : (mixLowRows μ).card = (mixLowRows μ).card := rfl
    omega
  · have key : (((mixLowCols μ t).filter (θ ≤ ·)).card : ℤ) ≤
        (((mixLowRows μ).filter (θ ≤ ·)).card : ℤ) := by
      have e1 : (mixLowRows μ).filter (θ ≤ ·) =
          ((betaX μ.E).filter (· < μ.period)).filter (θ ≤ ·) := rfl
      rw [e1, hcols θ]
      by_cases hθ0 : θ ≤ 0
      · -- all of `Y ∩ [0, r)` and `X ∩ [0, r)` are counted
        have h0 := tail_count hJ (r := μ.period) (θ := 0) le_rfl (by omega) (by omega)
        have hm1 : hwd μ.E (0 - 1) = 0 := by unfold hwd; simp
        rw [hm1, hr] at h0
        have a1 : ((betaX μ.E).filter (· < μ.period)).filter (θ ≤ ·) =
            ((betaX μ.E).filter (· < μ.period)).filter (0 ≤ ·) := by
          ext x; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨h, -⟩; exact ⟨h, by have := hX x h.1; omega⟩
          · rintro ⟨h, -⟩; exact ⟨h, by have := hX x h.1; omega⟩
        have a2 : ((betaY μ.E).filter (· < μ.period)).filter (θ ≤ ·) =
            ((betaY μ.E).filter (· < μ.period)).filter (0 ≤ ·) := by
          ext y; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨h, -⟩; exact ⟨h, ((hY y).1 h.1).1⟩
          · rintro ⟨h, -⟩; exact ⟨h, by have := ((hY y).1 h.1).1; omega⟩
        rw [a1, a2, if_pos (by omega)]
        omega
      · push Not at hθ0
        by_cases hθr : μ.period < θ
        · have a1 : ((betaY μ.E).filter (· < μ.period)).filter (θ ≤ ·) = ∅ :=
            Finset.filter_false_of_mem fun y hy => by have := (Finset.mem_filter.1 hy).2; omega
          rw [a1]; split_ifs <;> simp
        · have h1 := tail_count hJ (r := μ.period) (θ := θ) (by omega) (by omega) (by omega)
          have h2 := hpos (θ - 1) (by omega) (by omega)
          rw [hr] at h1
          split_ifs <;> omega
    exact_mod_cast key

end Counts

end SkewRibbonRecognition
