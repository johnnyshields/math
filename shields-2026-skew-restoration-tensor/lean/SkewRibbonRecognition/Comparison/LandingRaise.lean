-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingRaise.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingRaise.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingRaise.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.NeutralChartSupport
import SkewRibbonRecognition.Comparison.ActualFlags

/-!
# Neutral cancellation and distinct source columns on the landing chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, proof of `ph:finite-block`): "The neutral primitive
numerator contributes to a raised record only at `k = M - 1` and `0 < x < w`.  Its index is
`r + δ + x`.  The actual mate implication makes this a proper finer row ... its numerator
coefficient is zero."

* `landing_hraise`: a raised fixed row `c r + δ + b`, `c ≥ 1`, below `N_J = r + v` is a row of `J`.
  With `δ = v - w` and `w < r` it forces `c = 1` and `b < w`, and the row `r + δ + b` is the mate
  of the low row `b` (`mate_row_mem`, through `mates_of_originalMark`).  This is the hypothesis
  `hraise` of `neutral_hneutral` and `neutral_keyed_two_wave`.
* `colVal_injective`: the source columns `k r + t` and `j' r + c` are distinct when the coarse
  blocks are distinct, the native column phases are distinct and none is the coarse phase `t`
  (`hinj`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

/-- **Neutral cancellation**: the hypothesis `hraise` at a landing with its original mark. -/
theorem landing_hraise (L : LandingData) (o : OriginalMark L) (r v : ℕ)
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ : Fin k' → ℕ)
    (hB : ∀ b, B₀ b < r) (hBX : ∀ b, ((B₀ b : ℕ) : ℤ) ∈ betaX L.μ.E) :
    ∀ b (c : ℕ), 1 ≤ c → 0 ≤ (c : ℤ) * r + L.δ + B₀ b →
      (c : ℤ) * r + L.δ + B₀ b < r + v → (c : ℤ) * r + L.δ + B₀ b ∈ betaX L.μ.E := by
  intro b c hc _ hlt
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hwr := L.w_lt
  have hc1 : c = 1 := by
    by_contra hne
    have h2 : (2 : ℤ) * r ≤ (c : ℤ) * r := by
      have : (2 : ℤ) ≤ c := by omega
      nlinarith
    have := hB b
    omega
  subst hc1
  have hbw : ((B₀ b : ℕ) : ℤ) < L.w := by push_cast at hlt; omega
  have h := mate_row_mem L (mates_of_originalMark o) (hBX b) (by have := hB b; omega) hbw
  rw [← hr] at h
  simpa using h

/-- **The source columns are distinct.** -/
theorem colVal_injective {m : Type*} (M r v t : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (hC : ∀ c, C₀ c < r) (ht : t < r) (hCt : ∀ c, C₀ c ≠ t) (hCinj : Function.Injective C₀)
    (ky : m → ℕ) (hkyinj : Function.Injective ky) :
    Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)) := by
  have hdiv : ∀ (x y a b : ℕ), a < r → b < r → x * r + a = y * r + b → x = y ∧ a = b := by
    intro x y a b ha hb h
    have h1 : (x * r + a) / r = x := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
    have h2 : (y * r + b) / r = y := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]
    have hxy : x = y := by rw [← h1, ← h2, h]
    subst hxy
    exact ⟨rfl, by omega⟩
  rintro (k | q) (k' | q') h <;> simp only [colVal, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (hkyinj (hdiv _ _ _ _ ht ht h).1)
  · exact absurd (hdiv _ _ _ _ ht (hC _) h).2 (hCt _).symm
  · exact absurd (hdiv _ _ _ _ (hC _) ht h).2 (hCt _)
  · obtain ⟨h1, h2⟩ := hdiv _ _ _ _ (hC _) (hC _) h
    congr 1
    exact Subtype.ext (Prod.ext (Fin.ext h1) (hCinj h2))

end SkewRibbonRecognition.Comparison
