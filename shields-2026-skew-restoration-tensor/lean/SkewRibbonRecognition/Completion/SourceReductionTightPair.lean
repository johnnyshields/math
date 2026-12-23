-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTightPair.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTightPair.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTightPair.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionCritical
import SkewRibbonRecognition.Completion.SourceReductionMaskDirect

/-!
# One tight pair

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): among the tight pairs of vertices only one has a nonzero `∂_{t_*}` of the kernel entry,
the pair whose row is labeled `r X + v` and whose column is labeled `r Y`.  For tight labels the
entry is `h_{Q + ℓ_a - ℓ_b}`, and `∂_{h_n} h_m = [m = n]` together with `critical_labels` identifies
the pair (`dh_tight_label`).  The sum over the tight pairs then collapses to the product of the
row factor and the column factor at that pair (`sum_tight_collapse`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset SkewGluing SkewRibbonRecognition.Comparison

section pair

/-- **The derivative of a tight kernel entry.**  For labels `ℓa`, `ℓb` of potentials `2X`, `2Y`
with `X - Y = L₀ - M` and `n = r L₀ + 2v - w`, `Q = r M + v - w`: `∂_{h_n} h_{Q + ℓa - ℓb}` is `1`
exactly on the critical labels `ℓa = r X + v`, `ℓb = r Y`. -/
theorem dh_tight_label {r v w : ℤ} (hr : 0 < r) (hv : v < r) {n : ℕ+} {L0 M X Y : ℤ}
    (hn : (n : ℤ) = r * L0 + 2 * v - w) (hXY : X - Y = L0 - M) {la lb : ℤ}
    (ha : pot r v la = 2 * X) (hb : pot r v lb = 2 * Y) :
    dh n (hh (r * M + v - w + la - lb)) =
      if la = r * X + v ∧ lb = r * Y then 1 else 0 := by
  rw [dh_hh]
  by_cases h : la = r * X + v ∧ lb = r * Y
  · rw [if_pos h, if_pos]
    obtain ⟨h1, h2⟩ := h
    rw [hn, h1, h2]
    have : r * X = r * Y + r * L0 - r * M := by
      have := congrArg (fun z => r * z) hXY
      linarith
    linarith
  · rw [if_neg h, if_neg]
    intro hm
    apply h
    refine critical_labels hr hv ha hb ?_
    have : r * (X - Y) = r * L0 - r * M := by rw [hXY]; ring
    rw [hn] at hm
    linarith

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [CommRing R]

/-- **The tight-pair sum collapses.**  If the middle factor on tight pairs is the indicator of one
pair `(p₀, q₀)`, the double sum is the product of the end factors there. -/
theorem sum_tight_collapse (tr : ι → Prop) (tc : κ → Prop) [∀ a, Decidable (tr a)]
    [∀ b, Decidable (tc b)] (F : ι → R) (G : κ → R) (D : ι → κ → R) (p0 : ι) (q0 : κ)
    (hp : tr p0) (hq : tc q0)
    (hD : ∀ a b, tr a → tc b → D a b = if a = p0 ∧ b = q0 then 1 else 0) :
    (∑ a, ∑ b, if tr a ∧ tc b then F a * D a b * G b else 0) = F p0 * G q0 := by
  have h : ∀ a b, (if tr a ∧ tc b then F a * D a b * G b else 0) =
      if a = p0 ∧ b = q0 then F a * G b else 0 := by
    intro a b
    by_cases hab : a = p0 ∧ b = q0
    · obtain ⟨rfl, rfl⟩ := hab
      rw [if_pos ⟨hp, hq⟩, if_pos ⟨rfl, rfl⟩, hD _ _ hp hq, if_pos ⟨rfl, rfl⟩]; ring
    · rw [if_neg hab]
      by_cases ht : tr a ∧ tc b
      · rw [if_pos ht, hD _ _ ht.1 ht.2, if_neg hab]; ring
      · rw [if_neg ht]
  simp only [h]
  rw [Finset.sum_eq_single p0]
  · rw [Finset.sum_eq_single q0]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha; simp [ha]
  · simp

end pair

end SkewRibbonRecognition
