-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplStationaryHw.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplStationaryHw.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplStationaryHw.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.MixedPrivateGate
import SkewRibbonRecognition.Children.SplStationaryData

/-!
# The weight inequality of the mixed stationary data, from the landing hypotheses

`2ρ < w₂` with `ρ = s - t` and `w₂ = s - (i - δ) + 2r` for an outside input `o` of position
`i = inPos o` that carries an active `GG` pair `(i, k)`.  Every premise is read off a landing
hypothesis: the weight line `i + k = r + s + t + δ` is `MixedActiveOnLine`, `0 ≤ t < s ≤ v` is
`mixed_phases`, `v < r` is the narrowness of the legal mark, and `v < k` is the membership of the
partner in the outside `G` set (`ActiveGGAt`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

/-- **`hw` of `mixed_stationary_data`.** -/
theorem mixed_hw_of_activeGG (hLine : MixedActiveOnLine) (hb : BranchCtx n F H χ ψ L)
    (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (o : OutIn L) (k : ℤ)
    (hact : ActiveGGAt L (s : ℤ) (t : ℤ) (inPos L o : ℤ) k)
    (ρ w₂ : ℕ) (hρ : (ρ : ℤ) = (s : ℤ) - t)
    (hw₂ : (w₂ : ℤ) = s - ((inPos L o : ℤ) - L.δ) + L.μ.period.toNat * 2) :
    2 * ρ < w₂ := by
  have hline := hLine n F H χ ψ L hb hc (s : ℤ) (t : ℤ) (inPos L o : ℤ) k hact
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hvr : (L.μ.width : ℤ) < L.μ.period := by
    have := L.legal.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  obtain ⟨σ, -, a, b, ha, hb', -⟩ := hact
  have hk : (L.μ.width : ℤ) < k := by
    have h2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp b.2).1).1
    rw [← hb']; exact h2
  have hper : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  omega

/-- **The input position of an outside `G` input is the index of the `GG` entry.**  For
`o = inr a` the position `inPos o` is `a.val.toNat`, and `a.val > width ≥ 0`, so as integers
`inPos o = a.val`; in `ActiveGGAt L s t j k` the witness `a` has `a.val = j`, so `j = inPos o`
for the input `o = inr a`. -/
theorem active_input_pos_eq (a : OutsideG L.μ.E L.μ.width) :
    ((inPos L (Sum.inr a) : ℕ) : ℤ) = a.val := by
  have h := (Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1).1
  have h0 : (0 : ℤ) ≤ a.val := by have := Int.natCast_nonneg L.μ.width; omega
  show (a.val.toNat : ℤ) = a.val
  exact Int.toNat_of_nonneg h0

/-- **`hw` for the input carried by an active `GG` entry.** -/
theorem mixed_hw_of_active_entry (hLine : MixedActiveOnLine) (hb : BranchCtx n F H χ ψ L)
    (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (a : OutsideG L.μ.E L.μ.width)
    (k : ℤ) (hact : ActiveGGAt L (s : ℤ) (t : ℤ) a.val k)
    (ρ w₂ : ℕ) (hρ : (ρ : ℤ) = (s : ℤ) - t)
    (hw₂ : (w₂ : ℤ) = s - ((inPos L (Sum.inr a) : ℤ) - L.δ) + L.μ.period.toNat * 2) :
    2 * ρ < w₂ :=
  mixed_hw_of_activeGG hLine hb hc hph (Sum.inr a) k
    (by rw [active_input_pos_eq]; exact hact) ρ w₂ hρ hw₂

/-- **`hw` for the swapped active row.**  The partner `b` of the active entry `(a, b)` is also an
outside `G` input, and on the same weight line the second response at the input `inr b` has weight
`s - (k - δ) + 2r = r + j - t`, which again exceeds `2ρ` because `v < j`. -/
theorem mixed_hw_swapped (hLine : MixedActiveOnLine) (hb : BranchCtx n F H χ ψ L)
    (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (a b : OutsideG L.μ.E L.μ.width)
    (hact : ActiveGGAt L (s : ℤ) (t : ℤ) a.val b.val)
    (ρ w₂ : ℕ) (hρ : (ρ : ℤ) = (s : ℤ) - t)
    (hw₂ : (w₂ : ℤ) = s - ((inPos L (Sum.inr b) : ℤ) - L.δ) + L.μ.period.toNat * 2) :
    2 * ρ < w₂ := by
  have hline := hLine n F H χ ψ L hb hc (s : ℤ) (t : ℤ) a.val b.val hact
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hvr : (L.μ.width : ℤ) < L.μ.period := by
    have := L.legal.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  have hj : (L.μ.width : ℤ) < a.val :=
    (Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1).1
  have hper : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  rw [active_input_pos_eq] at hw₂
  omega

/-- **`hw` from the private range alone, with no weight line.**  For an input at position `i` with
`i - δ < r`, the weight `w₂ = s - (i - δ) + 2r` of the second response exceeds `2ρ = 2(s - t)`,
because `s ≤ v < r` and `i - δ < r`. -/
theorem stationary_hw_of_private {s t v r : ℕ} {i δ : ℤ} {ρ w₂ : ℕ}
    (hs : s ≤ v) (hv : v < r) (hiδ : i - δ < r)
    (hw₂ : (w₂ : ℤ) = s - (i - δ) + r * 2) (hρ : (ρ : ℤ) = (s : ℤ) - t) : 2 * ρ < w₂ := by
  omega

/-- `mixed_hw_of_active_entry` without `MixedActiveOnLine`: only the private range of the input. -/
theorem mixed_hw_of_private_input (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (a : OutsideG L.μ.E L.μ.width)
    (hiδ : a.val - L.δ < L.μ.period)
    (ρ w₂ : ℕ) (hρ : (ρ : ℤ) = (s : ℤ) - t)
    (hw₂ : (w₂ : ℤ) = s - ((inPos L (Sum.inr a) : ℤ) - L.δ) + L.μ.period.toNat * 2) :
    2 * ρ < w₂ := by
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hvr : (L.μ.width : ℤ) < L.μ.period := by
    have := L.legal.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  have hper : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  rw [active_input_pos_eq] at hw₂
  omega

end SkewRibbonRecognition
